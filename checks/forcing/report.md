# Decision tables and overlapping corners

| Test | Cases |
|---|---|
| Two-stage block encodings with history-dependent occupied blocks | <!-- const:words -->8192<!-- /const --> |
| Binary path decision tables | <!-- const:decisions -->256<!-- /const --> |
| Triples of nonempty sets of possible worlds | <!-- const:triples -->343<!-- /const --> |
| Pairwise compatible triples with no common world | <!-- const:pairOnly -->6<!-- /const --> |
| Labelled triangle-free graphs on six points | <!-- const:graphs -->5789<!-- /const --> |
| Earlier-neighbour inclusions at all edge cutoffs | <!-- const:intervals -->69545<!-- /const --> |
| Two-row two-column rank tables | <!-- const:pools -->4096<!-- /const --> |
| Ternary rows and corner bounds on three overlapping pairs | <!-- const:corners -->1728<!-- /const --> |
| Cases missing all three corners, with an explicit transversal | <!-- const:covers -->847<!-- /const --> |

The tests use only integers, with no scaled or approximate bounds. Case digests include canonical ordered witnesses. Both implementations share the specification, enumeration conventions, serialization and Python standard library. The replay generates graphs by extending with an independent neighbourhood, while the verifier scans masks. This is a differential check. It cannot certify forcing, stationarity, cardinal arithmetic or the infinite transfers. In particular selecting a distinguished binary tag merely tests the order of finite decisions. The ideal and name-reading hypotheses have no finite validation.

## Finite domains

* Coding. Use two stages of widths one and two, with three and four blocks respectively. At each stage two possible earlier histories touch arbitrary subsets of all but the last block. History h fills touched blocks with bit h. Use the first address strictly past the union bound. Encode all eight words and verify both histories extend unchanged and decode. Plant a history-blind address.
* Decisions. For every Boolean table on three binary tags, first fix the last (future) tag at zero. Take a strict maximum over the two preceding histories at fixed middle tag for the successor case. For the regressive case fix that middle tag at zero too, then take the strict maximum over histories. Test the bounds on every retained path. Plant an unrestricted future tag.
* Product. For each of three arcs choose an arbitrary nonempty subset of three worlds forcing it. Record the worlds common to all three arcs and check existence against the bitwise intersection. Test pairwise-only compatibility separately.
* Holes. Enumerate all graphs on six ordered points. For triangle-free ones and every edge with ordered endpoints a<b, check inclusion of all earlier neighbors of a among holes of b at every cutoff 0 through a (inclusive lower bound, exclusive upper). Plant a complete triangle in the local test.
* Pools. Two rows and two columns of arbitrary subsets of the first three ranks of a four-rank pool. Compute the least terminal rank above the two cells per column. Verify nonempty common avoidance and minimality, then test a cutoff one too low.
* Overlapping blocks. Use all three two-element subsets of three coordinates. Test each ternary row and every binary assignment of bounds to the six incidences. On missing all three strict corners select the least failed endpoint of each pair and merge bounds there by maximum. Plant an omitted endpoint. The infinite pigeonhole step is outside this test.
