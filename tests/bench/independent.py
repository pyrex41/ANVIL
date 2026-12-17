from pathlib import Path
import re

REPO = Path(__file__).resolve().parents[2]


def thorn_expected():
    """What each problem in tests/thorn.expected should print."""
    expected, lines = {}, None
    for line in (REPO / 'tests' / 'thorn.expected').read_text().splitlines():
        if line != 'finished' and re.fullmatch(r'[A-Za-z]+', line):
            lines = expected[line] = []
        else:
            lines.append(line)
    return expected


def thorn_ok(lines):
    """Whether a run prints those lines, ignoring timings."""
    def ok(out):
        got = [l for l in out.replace('\r', '').splitlines() if re.search(r' inferences,|is unproved|^finished$', l)]
        return [re.sub(r', equality.*', '', l) for l in got] == lines
    return ok
