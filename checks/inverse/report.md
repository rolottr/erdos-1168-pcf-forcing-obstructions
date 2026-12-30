# Inverse-order greedy graphs

The [verifier](verify_1168_r2.py) uses six vertices in height order
$$
 W=(1,0),\quad T=(3,0),\quad Z=(2,1),\quad V=(1,2),\quad C=(0,2),\quad X=(0,3).
$$
It enumerates every bit mask on the ten inversions and every permutation of the candidate list at each vertex. It tests triangle-freeness and these sufficient conditions for $S$ to accept $Z$, for $S=X,C$.

* The target bit is one. Every preceding marked candidate has column below that of $Z$.
* For every such candidate higher than $Z$ its raw bit to $Z$ is zero.

There are <!-- const:tables -->294912<!-- /const --> tables, <!-- const:singles -->98304<!-- /const --> satisfying the $X$ condition and <!-- const:doubles -->36864<!-- /const --> satisfying both. The [replay](replay.py) evaluates the Boolean recursion in parallel by integer bit masks on the truth table, using an explicit edge list and separate eligibility formulas. The canonical bytes per table are the accepted-edge mask (little-endian two bytes) then two one-byte eligibility flags. The two implementations share the same six points, edge order and mathematical specification.

Separately, on every labelled triangle-free graph on five vertices and every set of marks, the verifier checks the $j=1$ first-marker rule. Accept a vertex when the least marked vertex at distance at most two lies within distance one. Adjacent acceptances must have the same marker and exactly one must equal it. The check counts <!-- const:anchorHits -->38473<!-- /const --> acceptances. It checks the ordered split for all relations on three labels with no transitive triple including repetitions, counting <!-- const:splits -->39<!-- /const --> such relations. These two probes have no separate replay. The three self-test faults turn on $V\to Z$ in the presence of the earlier $X\to V$, allow an earlier $C\to T$ together with $Z\to T$, and shorten the search radius on the four-point path. Each must lose the required edge or create a marker conflict, exiting 10 with VIOLATION. Restoring the inputs exits zero with CONTROL_OK. All tests are discrete and have no scaled numerical inequalities.
