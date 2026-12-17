(thorn.defaults)
(thorn.depth 4)

(kb-> [[reachable oak]
       [rail oak elm]
       [rail elm pine]
       [all x [all y
         [[[rail x y] & [reachable x]] => [reachable y]]]]])

(<-kb [reachable pine])
