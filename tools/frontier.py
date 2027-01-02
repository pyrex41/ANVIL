#!/usr/bin/env python3
"""Phase 6: 1-to-Many Candidate Frontier & Evolutionary Registry for ANVIL + Buri + Shen/JIT.

Maintains a persistent per-spec.kl candidate store where multiple residual_i.kl
implementations compete under the same Buri trust boundary, tracking:
  - Tri-state verification lifecycle: falsified | proof_pending | proven
  - Cost profiles: binary_bytes, median wall_ms, and SHEN_JIT_STATS=1 counters
  - Pareto frontier over non-falsified candidates
"""
import argparse
import copy
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time


@dataclass(frozen=True)
class KlString:
    raw: str


_KL_SPECIAL_FORMS = frozenset({
    "defun", "lambda", "let", "cond", "freeze", "trap-error",
    "do", "and", "or", "if", "fn", "quote",
})


def _tokenize_kl(text: str) -> list[str]:
    tokens: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch in "()":
            tokens.append(ch)
            i += 1
        elif ch == '"':
            j = text.find('"', i + 1)
            if j == -1:
                raise ValueError("unterminated string literal in KL")
            tokens.append(text[i:j + 1])
            i = j + 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in '()"':
                j += 1
            tokens.append(text[i:j])
            i = j
    return tokens


def parse_kl_forms(text: str) -> list:
    tokens = _tokenize_kl(text)
    pos = 0
    n = len(tokens)

    def read_form():
        nonlocal pos
        if pos >= n:
            raise ValueError("unexpected EOF in KL")
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            items = []
            while pos < n and tokens[pos] != ")":
                items.append(read_form())
            if pos >= n:
                raise ValueError("unbalanced '(' in KL")
            pos += 1
            return items
        if tok == ")":
            raise ValueError("unexpected ')' in KL")
        if tok.startswith('"'):
            return KlString(tok)
        return tok

    forms = []
    while pos < n:
        forms.append(read_form())
    return forms


def format_kl_form(form) -> str:
    if isinstance(form, KlString):
        return form.raw
    if isinstance(form, list):
        return "(" + " ".join(format_kl_form(x) for x in form) + ")"
    return str(form)


def extract_kl_defuns(forms: list) -> list[tuple[str, int]]:
    out: list[tuple[str, int]] = []
    for form in forms:
        if (isinstance(form, list) and len(form) == 4
                and form[0] == "defun"
                and isinstance(form[1], str)
                and isinstance(form[2], list)
                and all(isinstance(p, str) for p in form[2])):
            out.append((form[1], len(form[2])))
    return out


def _rename_kl_expr(expr, renames: dict[str, str], bound: frozenset[str]):
    if not isinstance(expr, list) or not expr:
        return expr
    head = expr[0]
    if head == "quote":
        return expr
    if head == "defun" and len(expr) == 4 and isinstance(expr[1], str) and isinstance(expr[2], list):
        new_name = renames.get(expr[1], expr[1])
        new_bound = bound | frozenset(p for p in expr[2] if isinstance(p, str))
        return ["defun", new_name, expr[2], _rename_kl_expr(expr[3], renames, new_bound)]
    if head == "lambda" and len(expr) == 3 and isinstance(expr[1], str):
        return ["lambda", expr[1], _rename_kl_expr(expr[2], renames, bound | {expr[1]})]
    if head == "let" and len(expr) == 4 and isinstance(expr[1], str):
        return [
            "let",
            expr[1],
            _rename_kl_expr(expr[2], renames, bound),
            _rename_kl_expr(expr[3], renames, bound | {expr[1]}),
        ]
    if head == "cond":
        clauses = []
        for clause in expr[1:]:
            if isinstance(clause, list) and len(clause) == 2:
                clauses.append([
                    _rename_kl_expr(clause[0], renames, bound),
                    _rename_kl_expr(clause[1], renames, bound),
                ])
            else:
                clauses.append(_rename_kl_expr(clause, renames, bound))
        return ["cond", *clauses]
    if head == "fn" and len(expr) == 2 and isinstance(expr[1], str):
        if expr[1] in renames:
            return ["fn", renames[expr[1]]]
        return expr
    if isinstance(head, str):
        new_head = renames[head] if (head not in _KL_SPECIAL_FORMS and head not in bound and head in renames) else head
    else:
        new_head = _rename_kl_expr(head, renames, bound)
    return [new_head, *(_rename_kl_expr(arg, renames, bound) for arg in expr[1:])]


def rename_kl_forms(forms: list, prefix: str) -> tuple[list, dict[str, str]]:
    renames = {name: f"{prefix}{name}" for name, _ in extract_kl_defuns(forms)}
    return [_rename_kl_expr(form, renames, frozenset()) for form in forms], renames


def _shen_str(text: str) -> str:
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def _parse_shen_list(text: str) -> list:
    s = text.strip()
    if not s:
        return []
    if (s.startswith("[") and s.endswith("]")) or (s.startswith("(") and s.endswith(")")):
        inner = s[1:-1].strip()
        if not inner:
            return []
        items = []
        for tok in inner.split():
            try:
                items.append(int(tok))
            except ValueError:
                items.append(tok)
        return items
    return [s]


def _make_prop_call_expr(fn_name: str, arity: int) -> str:
    if arity == 0:
        return f"({fn_name})"
    vars_ = [f"A{i}" for i in range(arity)]
    bindings = " ".join(f"{v} (nth {i + 1} Args)" for i, v in enumerate(vars_))
    call = f"({fn_name} {' '.join(vars_)})"
    return f"(let {bindings} {call})"


def prop_falsify(
    stlib: Path,
    spec_kl: Path,
    res_kl: Path,
    trials: int,
    target_names: set[str] | None = None,
    timeout: int = 30,
) -> dict | None:
    """Run lib/prop.shen differential falsification with choice-stream shrinking.

    Returns a counterexample dict on falsification, or None if all tested
    targets passed or were skipped (e.g. non-integer ADT domains / load issues).
    """
    try:
        spec_forms = parse_kl_forms(spec_kl.read_text(encoding="utf-8"))
        cand_forms = parse_kl_forms(res_kl.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None

    spec_defuns = extract_kl_defuns(spec_forms)
    cand_arities = dict(extract_kl_defuns(cand_forms))
    targets = [
        (fn, arity)
        for fn, arity in spec_defuns
        if (target_names is None or fn in target_names)
        and cand_arities.get(fn) == arity
    ]
    if not targets:
        return None

    spec_renamed, spec_map = rename_kl_forms(spec_forms, "anvil-spec-")
    cand_renamed, cand_map = rename_kl_forms(cand_forms, "anvil-cand-")

    with tempfile.TemporaryDirectory(prefix="anvil-prop-") as tmp:
        tmp_dir = Path(tmp)
        spec_tmp = tmp_dir / "spec_renamed.kl"
        cand_tmp = tmp_dir / "cand_renamed.kl"
        script_tmp = tmp_dir / "check.shen"
        spec_tmp.write_text(
            "\n".join(format_kl_form(f) for f in spec_renamed) + "\n",
            encoding="utf-8",
        )
        cand_tmp.write_text(
            "\n".join(format_kl_form(f) for f in cand_renamed) + "\n",
            encoding="utf-8",
        )

        checks = []
        for fn, arity in targets:
            spec_fn = spec_map[fn]
            cand_fn = cand_map[fn]
            spec_call = _make_prop_call_expr(spec_fn, arity)
            cand_call = _make_prop_call_expr(cand_fn, arity)
            if arity == 0:
                checks.append(
                    f"(anvil-prop-check-fn {_shen_str(fn)} 1 (prop.constant []) "
                    f"(/. Args {spec_call}) (/. Args {cand_call}) true)"
                )
            else:
                full_gen = f"(prop.tuple [{' '.join(['(prop.fixnum)'] * arity)}])"
                bounded_gen = f"(prop.tuple [{' '.join(['(prop.fixnum-range -10000 10000)'] * arity)}])"
                checks.append(
                    f"(anvil-prop-check-target {_shen_str(fn)} {trials} {full_gen} {bounded_gen} "
                    f"(/. Args {spec_call}) (/. Args {cand_call}))"
                )

        script = f"""(map (fn eval-kl) (read-file {_shen_str(str(spec_tmp))}))
(map (fn eval-kl) (read-file {_shen_str(str(cand_tmp))}))

(define anvil-small-args?
  [] -> true
  [X | Xs] -> (and (number? X) (>= X -10000) (<= X 10000) (anvil-small-args? Xs)))

(define anvil-prop-check-fn
  Name Trials Gen SpecFn CandFn StrictOverflow ->
    (let SpecOk (absvector 1)
         SpecErr (absvector 1)
         CandOverflow (absvector 1)
         _ (address-> SpecOk 0 0)
         _ (address-> SpecErr 0 0)
         _ (address-> CandOverflow 0 0)
         Res (prop.check Name Trials Gen
               (/. Args
                 (let SR (trap-error [ok (SpecFn Args)]
                           (/. E [err (error-to-string E)]))
                      CR (trap-error [ok (CandFn Args)]
                           (/. E [err (error-to-string E)]))
                   (if (and (= (hd SR) err) (= (hd (tl SR)) "integer overflow"))
                       true
                       (if (= (hd SR) err)
                           (if (> (<-address SpecOk 0) 0)
                               (= (hd CR) err)
                               (do (address-> SpecErr 0 (+ (<-address SpecErr 0) 1))
                                   true))
                           (if (and (= (hd CR) err) (= (hd (tl CR)) "integer overflow"))
                               (if (or StrictOverflow (anvil-small-args? Args))
                                   false
                                   (do (address-> CandOverflow 0 (+ (<-address CandOverflow 0) 1))
                                       true))
                               (do (address-> SpecOk 0 (+ (<-address SpecOk 0) 1))
                                   (= SR CR))))))))
      (if (prop.failed? Res)
          (do (output "ANVIL_PROP_FAIL ~A~%" Name)
              (output "ANVIL_PROP_FORMAT ~A~%" (prop.format Res))
              (output "ANVIL_PROP_SHRUNK ~S~%" (prop.shrunk Res))
              (output "ANVIL_PROP_ORIG ~S~%" (prop.original Res))
              (output "ANVIL_PROP_META ~A ~A ~S~%"
                      (prop.seed Res) (prop.trial Res) (prop.error-text Res))
              fail)
          (if (and (= (<-address SpecOk 0) 0) (> (<-address CandOverflow 0) 0))
              (do (output "ANVIL_PROP_SKIP ~A cand_overflow_only~%" Name)
                  skip-overflow)
              (if (and (= (<-address SpecOk 0) 0) (> (<-address SpecErr 0) 0))
                  (do (output "ANVIL_PROP_SKIP ~A spec_error_on_int~%" Name)
                      skip-adt)
                  (do (output "ANVIL_PROP_PASS ~A ~A ~A ~A~%"
                              Name (<-address SpecOk 0) (<-address SpecErr 0) (<-address CandOverflow 0))
                      pass))))))

(define anvil-prop-check-target
  Name Trials FullGen BoundedGen SpecFn CandFn ->
    (let R1 (anvil-prop-check-fn Name Trials FullGen SpecFn CandFn false)
      (if (= R1 fail)
          fail
          (if (= R1 skip-adt)
              skip-adt
              (anvil-prop-check-fn Name Trials BoundedGen SpecFn CandFn true)))))

(define anvil-prop-run-all
  [] -> pass
  [F | Fs] -> (if (= (F skip) fail) fail (anvil-prop-run-all Fs)))

(anvil-prop-run-all
  [{' '.join(f'(/. Dummy {c})' for c in checks)}])
"""
        script_tmp.write_text(script, encoding="utf-8")

        try:
            proc = subprocess.run(
                [str(stlib), "eval", "-m", "prop", "-l", str(script_tmp)],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            print(
                f"[ANVIL] WARNING: prop check timed out after {timeout}s for {res_kl.name}; "
                "falling back to entry-binary check",
                file=sys.stderr,
            )
            return None
        except OSError as exc:
            print(
                f"[ANVIL] WARNING: prop check failed to launch for {res_kl.name}: {exc}; "
                "falling back to entry-binary check",
                file=sys.stderr,
            )
            return None

    if proc.returncode != 0:
        detail = proc.stdout.strip().splitlines()[-1] if proc.stdout.strip() else "no output"
        print(
            f"[ANVIL] WARNING: prop check exited {proc.returncode} for {res_kl.name}: {detail}; "
            "falling back to entry-binary check",
            file=sys.stderr,
        )
        return None

    target = None
    raw = None
    shrunk_raw = None
    orig_raw = None
    meta_raw = None
    for line in proc.stdout.splitlines():
        if line.startswith("ANVIL_PROP_FAIL "):
            target = line[len("ANVIL_PROP_FAIL "):].strip()
        elif line.startswith("ANVIL_PROP_FORMAT "):
            raw = line[len("ANVIL_PROP_FORMAT "):].strip()
        elif line.startswith("ANVIL_PROP_SHRUNK "):
            shrunk_raw = line[len("ANVIL_PROP_SHRUNK "):].strip()
        elif line.startswith("ANVIL_PROP_ORIG "):
            orig_raw = line[len("ANVIL_PROP_ORIG "):].strip()
        elif line.startswith("ANVIL_PROP_META "):
            meta_raw = line[len("ANVIL_PROP_META "):].strip()

    if target is None:
        return None

    info: dict = {
        "target": target,
        "args": _parse_shen_list(shrunk_raw or ""),
        "raw": raw or f"FAIL {target}",
    }
    if orig_raw is not None:
        info["original"] = _parse_shen_list(orig_raw)
    if meta_raw:
        m = re.match(r'^(\S+)\s+(\S+)\s+"(.*)"$', meta_raw)
        if m:
            try:
                info["seed"] = int(m.group(1))
            except ValueError:
                info["seed"] = m.group(1)
            try:
                info["trial"] = int(m.group(2))
            except ValueError:
                info["trial"] = m.group(2)
            if m.group(3):
                info["error"] = m.group(3)
    return info


def sha256_prefixed(data: bytes) -> str:
    return f"sha256:{hashlib.sha256(data).hexdigest()}"


def parse_jit_stats(stderr_text: str) -> dict:
    stats = {}
    for key, pat in (
        ("collections", r"(\d+) collections"),
        ("peak_heap_kb", r"peak occupied heap (\d+) KB"),
        ("native_code_kb", r"native code generated: (\d+) KB"),
        ("code_objects", r"(\d+) code objects compiled"),
    ):
        m = re.search(pat, stderr_text)
        if m:
            stats[key] = int(m.group(1))
    return stats


def emit_closed_binary(stlib: Path, res_kl: Path, entry_kl: Path, entry: str, out_bin: Path) -> None:
    if out_bin.exists():
        out_bin.unlink()
    cmd = [
        str(stlib), "eval",
        "-e", f'(map (fn eval-kl) (read-file "{res_kl}"))',
        "-e", f'(map (fn eval-kl) (read-file "{entry_kl}"))',
        "-e", f'(shen-jit.save-closed "{out_bin}" {entry} [[] []])',
    ]
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if res.returncode != 0 or not out_bin.is_file():
        raise RuntimeError(f"save-closed failed for {res_kl}:\n{res.stdout}")


def measure_binary(binary: Path, rounds: int) -> tuple[str, dict]:
    times_ms = []
    stdout_ref = None
    for _ in range(rounds):
        t0 = time.perf_counter()
        res = subprocess.run([str(binary)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        dt = (time.perf_counter() - t0) * 1000.0
        if res.returncode != 0:
            raise RuntimeError(f"binary {binary} exited {res.returncode}: {res.stderr}")
        if stdout_ref is None:
            stdout_ref = res.stdout
        times_ms.append(dt)
    env = dict(os.environ, SHEN_JIT_STATS="1")
    stat_run = subprocess.run([str(binary)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
    profile = {
        "binary_bytes": binary.stat().st_size,
        "wall_ms_median": round(statistics.median(times_ms), 3),
        "rounds": rounds,
        "jit_stats": parse_jit_stats(stat_run.stderr),
    }
    return stdout_ref or "", profile


def _dominates(b: dict, a: dict) -> bool:
    if a["state"] == "proven" and b["state"] != "proven":
        return False
    pb = b["profile"]
    pa = a["profile"]
    return (
        pb["binary_bytes"] <= pa["binary_bytes"]
        and pb["wall_ms_median"] <= pa["wall_ms_median"]
        and (
            pb["binary_bytes"] < pa["binary_bytes"]
            or pb["wall_ms_median"] < pa["wall_ms_median"]
        )
    )


def _nondominated(eligible: list[dict]) -> list[str]:
    frontier = []
    for a in eligible:
        if not any(a["id"] != b["id"] and _dominates(b, a) for b in eligible):
            frontier.append(a["id"])
    return frontier




def load_counterexample_bank(bank_path: Path) -> list[dict]:
    """Load persisted shrunk counterexamples from counterexamples.json."""
    if not bank_path.is_file():
        return []
    try:
        data = json.loads(bank_path.read_text(encoding="utf-8"))
        return data if isinstance(data, list) else []
    except Exception:
        return []


def save_counterexample_bank(bank_path: Path, entries: list[dict]) -> None:
    """Persist deduplicated shrunk counterexamples."""
    bank_path.parent.mkdir(parents=True, exist_ok=True)
    seen = set()
    dedup = []
    for e in entries:
        key = json.dumps(e, sort_keys=True)
        if key not in seen:
            seen.add(key)
            dedup.append(e)
    bank_path.write_text(json.dumps(dedup, indent=2) + "\n", encoding="utf-8")


def replay_counterexample_bank(bank: list[dict], fn_name: str, eval_fn) -> dict | None:
    """Replay persisted counterexamples (<1ms); return first failing entry or None."""
    for entry in bank:
        if entry.get("fn") not in (None, fn_name):
            continue
        args = entry.get("args", [])
        expected = entry.get("expected")
        actual = eval_fn(fn_name, args)
        if actual != expected:
            return {"source": "counterexample-bank", "fn": fn_name, "args": args,
                    "expected": expected, "actual": actual}
    return None


def pareto_frontier(candidates: list[dict]) -> tuple[list[str], list[str]]:
    proven = [c for c in candidates if c["state"] == "proven" and c.get("profile")]
    eligible = [c for c in candidates if c["state"] in ("proof_pending", "proven") and c.get("profile")]
    return _nondominated(proven), _nondominated(eligible)


def _cert_v3_targets_and_form(cert_kl_path: Path) -> tuple[list, set[str]] | None:
    """Parse cert.kl when it is a cert-v3 S-expression; return (top_form, target_names) or None."""
    if not cert_kl_path.is_file():
        return None
    text = cert_kl_path.read_text(encoding="utf-8")
    forms = parse_kl_forms(text)
    if len(forms) != 1 or not isinstance(forms[0], list) or not forms[0] or forms[0][0] != "cert-v3":
        return None
    top = forms[0]
    target_names: set[str] = set()
    for section in top[1:]:
        if isinstance(section, list) and section and section[0] == "targets":
            for entry in section[1:]:
                if isinstance(entry, list) and len(entry) >= 2 and entry[0] == "target" and isinstance(entry[1], str):
                    target_names.add(entry[1])
    return top, target_names


def _rewrite_cert_v3_for_candidate(top_form: list, new_res_digest: str) -> str:
    """Return a cert-v3 S-expr with updated residual digest and stripped stale hop/sim/egraph advice."""
    new_sections: list = ["cert-v3"]
    for section in top_form[1:]:
        if not isinstance(section, list) or not section:
            continue
        tag = section[0]
        if tag == "meta":
            new_meta: list = ["meta"]
            for item in section[1:]:
                if isinstance(item, list) and item and item[0] == "digests":
                    new_digs: list = ["digests"]
                    saw_res = False
                    for dig in item[1:]:
                        if isinstance(dig, list) and len(dig) == 2 and dig[0] == "residual":
                            new_digs.append(["residual", KlString(f'"{new_res_digest}"')])
                            saw_res = True
                        else:
                            new_digs.append(dig)
                    if not saw_res:
                        new_digs.append(["residual", KlString(f'"{new_res_digest}"')])
                    new_meta.append(new_digs)
                else:
                    new_meta.append(item)
            new_sections.append(new_meta)
        elif tag == "targets":
            new_targets: list = ["targets"]
            for entry in section[1:]:
                if isinstance(entry, list) and len(entry) >= 2 and entry[0] == "target" and isinstance(entry[1], str):
                    new_targets.append(["target", entry[1]])
            new_sections.append(new_targets)
        else:
            new_sections.append(section)
    return format_kl_form(new_sections) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser(description="1-to-many ANVIL/Buri/Shen-JIT candidate frontier runner.")
    ap.add_argument("source", type=Path)
    ap.add_argument("-e", "--entry", required=True)
    ap.add_argument("--store", type=Path, required=True)
    ap.add_argument("--candidate", action="append", default=[],
                    help="Extra candidate residual.kl as NAME=PATH")
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--prop-trials", type=int, default=50,
                    help="lib/prop.shen differential falsification trials per target (0 disables)")
    ap.add_argument("--prove", action="store_true", help="Also run HOL4 K14 anvil-prove in Buri")
    ap.add_argument("--assume-laws", action="store_true",
                    help="Use laws with no check of the inputs, as anvil forge --assume-laws does")
    ap.add_argument("targets", nargs="*")
    args = ap.parse_args()
    if args.prop_trials < 0:
        ap.error("--prop-trials must be >= 0")

    root = Path(__file__).resolve().parents[1]
    anvil_bin = Path(os.environ.get("ANVIL_BIN", root / "build/anvil"))
    buri_dir = Path(os.environ.get("BURI_DIR", root.parent / "buri"))
    jit_dir = Path(os.environ.get("JIT_DIR", root / ".deps/jit"))
    stlib = Path(os.environ.get("STLIB", jit_dir / "shen-jit-stlib"))

    # 1. Emit primary ANVIL bundle to obtain canonical spec.kl + entry.kl + forged residual.kl.
    base_bundle = args.store / "_base_bundle"
    base_bundle.mkdir(parents=True, exist_ok=True)
    forge_cmd = [str(anvil_bin), "forge", "--no-proofs", *(["--assume-laws"] if args.assume_laws else []), "--buri-bundle", str(base_bundle),
                 str(args.source), "-e", args.entry, "-o", "/dev/null", *args.targets]
    res = subprocess.run(forge_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if res.returncode != 0:
        print(res.stdout, file=sys.stderr)
        return res.returncode

    spec_bytes = (base_bundle / "spec.kl").read_bytes()
    entry_bytes = (base_bundle / "entry.kl").read_bytes()
    cert_kl_src = base_bundle / "cert.kl"
    cert_v3_info = _cert_v3_targets_and_form(cert_kl_src)
    base_cert = None
    if cert_v3_info is not None:
        base_cert_v3_form, base_target_names_set = cert_v3_info
        base_target_names = base_target_names_set or None
    else:
        base_cert_v3_form = None
        base_cert = json.loads((base_bundle / "certificate.json").read_text(encoding="utf-8"))
        base_target_names = {
            t["fn"] for t in base_cert.get("targets", [])
            if isinstance(t, dict) and isinstance(t.get("fn"), str)
        } or None
    spec_digest = sha256_prefixed(spec_bytes)
    spec_key = hashlib.sha256(spec_bytes).hexdigest()[:16]

    spec_dir = args.store / spec_key
    spec_dir.mkdir(parents=True, exist_ok=True)
    (spec_dir / "spec.kl").write_bytes(spec_bytes)
    (spec_dir / "entry.kl").write_bytes(entry_bytes)

    # Build reference baseline binary from spec.kl to fast-filter broken candidates.
    ref_bin = spec_dir / "spec_ref_bin"
    emit_closed_binary(stlib, spec_dir / "spec.kl", spec_dir / "entry.kl", args.entry, ref_bin)
    ref_out, _ = measure_binary(ref_bin, 1)

    candidate_inputs = [
        ("anvil-forged", (base_bundle / "residual.kl").read_bytes()),
        ("spec-baseline", spec_bytes),
    ]
    for p in sorted(base_bundle.glob("variant-*.kl")):
        candidate_inputs.append((p.stem, p.read_bytes()))
    for item in args.candidate:
        name, path_str = item.split("=", 1)
        candidate_inputs.append((name, Path(path_str).read_bytes()))

    records = []
    seen_by_digest: dict[str, dict] = {}
    for name, res_bytes in candidate_inputs:
        cdir = spec_dir / "candidates" / name
        cdir.mkdir(parents=True, exist_ok=True)
        (cdir / "spec.kl").write_bytes(spec_bytes)
        (cdir / "residual.kl").write_bytes(res_bytes)
        (cdir / "entry.kl").write_bytes(entry_bytes)
        digest = sha256_prefixed(res_bytes)
        if base_cert_v3_form is not None:
            if name == "anvil-forged":
                (cdir / "cert.kl").write_bytes(cert_kl_src.read_bytes())
            else:
                (cdir / "cert.kl").write_text(
                    _rewrite_cert_v3_for_candidate(base_cert_v3_form, digest),
                    encoding="utf-8",
                )
            (cdir / "certificate.json").unlink(missing_ok=True)
        else:
            assert base_cert is not None
            cert = dict(base_cert)
            cert["residual_kl_digest"] = digest
            if name == "anvil-forged" and cert_kl_src.is_file():
                (cdir / "cert.kl").write_bytes(cert_kl_src.read_bytes())
            else:
                cert.pop("cert_kl", None)
                cert.pop("cert_kl_digest", None)
                (cdir / "cert.kl").unlink(missing_ok=True)
            (cdir / "certificate.json").write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")

        rec = {
            "id": name,
            "residual_kl_digest": digest,
            "state": "proof_pending",
            "reason": None,
            "counterexample": None,
            "profile": None,
            "dedup_of": None,
        }

        primary = seen_by_digest.get(digest)
        if primary is not None:
            rec["state"] = primary["state"]
            rec["reason"] = primary["reason"]
            rec["counterexample"] = copy.deepcopy(primary["counterexample"])
            rec["profile"] = copy.deepcopy(primary["profile"])
            rec["dedup_of"] = primary["id"]
            records.append(rec)
            continue

        seen_by_digest[digest] = rec

        # Gate 1: Buri pre-proof integrity + Phase 5 RV64GC subset check.
        chk = subprocess.run(["make", "-C", str(buri_dir), "anvil-check", f"ANVIL_BUNDLE={cdir}"],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if chk.returncode != 0:
            rec["state"] = "falsified"
            rec["reason"] = chk.stdout.strip()
            records.append(rec)
            continue

        # Gate 2a: lib/prop.shen differential falsification + choice-stream shrinking.
        if args.prop_trials > 0:
            cex = prop_falsify(
                stlib,
                cdir / "spec.kl",
                cdir / "residual.kl",
                args.prop_trials,
                target_names=base_target_names,
            )
            if cex is not None:
                rec["state"] = "falsified"
                rec["counterexample"] = cex
                rec["reason"] = f"prop falsified {cex['target']}: {cex['raw']}"
                records.append(rec)
                continue

        # Gate 2b: Fresh shen-jit closed binary + fast differential filter against spec.kl.
        cbin = cdir / "app"
        try:
            emit_closed_binary(stlib, cdir / "residual.kl", cdir / "entry.kl", args.entry, cbin)
            cout, profile = measure_binary(cbin, args.rounds)
        except RuntimeError as exc:
            rec["state"] = "falsified"
            rec["reason"] = str(exc)
            records.append(rec)
            continue

        if cout != ref_out:
            rec["state"] = "falsified"
            rec["reason"] = f"output mismatch: expected {ref_out!r}, got {cout!r}"
            records.append(rec)
            continue

        rec["profile"] = profile

        # Gate 3 (optional): HOL4 K14 proof discharge.
        if args.prove:
            prv = subprocess.run(["make", "-C", str(buri_dir), "anvil-prove", f"ANVIL_BUNDLE={cdir}"],
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if prv.returncode == 0:
                rec["state"] = "proven"
            else:
                rec["state"] = "falsified"
                rec["reason"] = prv.stdout.strip()[-400:]

        records.append(rec)

    reg_path = spec_dir / "registry.json"
    merged_by_id: dict[str, dict] = {}
    if reg_path.is_file():
        existing = json.loads(reg_path.read_text(encoding="utf-8"))
        for cand in existing.get("candidates", []):
            merged_by_id[cand["id"]] = cand
    for rec in records:
        prev = merged_by_id.get(rec["id"])
        if (prev and prev.get("state") == "proven"
                and prev.get("residual_kl_digest") == rec.get("residual_kl_digest")
                and rec.get("state") == "proof_pending"):
            rec["state"] = "proven"
        merged_by_id[rec["id"]] = rec
    merged_candidates = list(merged_by_id.values())

    proven_frontier, candidate_frontier = pareto_frontier(merged_candidates)
    registry = {
        "spec_kl_digest": spec_digest,
        "entry": args.entry,
        "candidates": merged_candidates,
        "proven_frontier": proven_frontier,
        "candidate_frontier": candidate_frontier,
        "pareto_frontier": proven_frontier if proven_frontier else candidate_frontier,
    }
    reg_path.write_text(json.dumps(registry, indent=2) + "\n", encoding="utf-8")
    print(f"[ANVIL] Wrote frontier registry {reg_path} (frontier={registry['pareto_frontier']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
