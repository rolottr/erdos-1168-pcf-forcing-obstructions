# Blockers and charges

| Deterministic scope | Count |
|---|---:|
| Three columns, five heights, reverse injections, all cut lengths from 0 to height at each of the two target columns | <!-- const:tables -->14400<!-- /const --> |
| Edges over all such tables | <!-- const:edges -->183776<!-- /const --> |
| Four-height banned sets and pools with some permitted point, checking the shortest sufficient prefix | <!-- const:requests -->175<!-- /const --> |
| Six ranks in 0 through 2 with the two successive triples charged to three coordinates | <!-- const:charges -->729<!-- /const --> |
| Ordered four-row lists in the square of a three-vertex path, including repeats, using least-hit colour | <!-- const:lifts -->6561<!-- /const --> |
| Lists with no positive colour | <!-- const:empty -->289<!-- /const --> |

No randomization or pruning. The only omitted pool pairs have no permitted point and lie outside the response assertion. The table check examines all possible increasing-column triangles. Mutations omit blocker deletion, shorten the response by one, misplace the last charge and erase a positive edge. Each child exited 10 with its expected VIOLATION label and the restored control exited 0 with CONTROL_OK. Omitting deletion gives a triangle at (column,height) = (0,2), (1,1), (2,0), already the smallest possible three distinct columns and heights. These bounded checks cannot test forcing, cofinalities, the choice of a scale support or independence from ZFC.
