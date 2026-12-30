# Scale supports and forcing obstructions for Erdős #1168

**Nicolas Fernando Martini** · <nmartini.dev@gmail.com> · v0.1.0

**Partial results.** [Erdős #1168](https://www.erdosproblems.com/1168) asks for a ZFC proof of $\aleph_{\omega+1}\nrightarrow(\aleph_{\omega+1},(3)_\omega)^2$. Equivalently, can countably many triangle-free graphs on $\aleph_{\omega+1}$ vertices meet every subset of that cardinality? This repository gives reductions and obstructions to particular approaches. It claims neither a ZFC solution nor relative independence.

[Read the report](REPORT.md) · [Prior work and search limits](PRIOR_WORK.md) · [Citation](CITATION.cff)

## Main results

- [Disjoint blocks](paper/blocks.md) give an exact criterion for one fixed family of local tests to work on every scale on a given support. [Overlapping blocks](paper/forcing.md) impose a simultaneous bounding condition on a set of coordinates meeting every bad block in any model of the positive arrow.
- In one full-support Cohen product over GCH, [Rado graph pullbacks](paper/rado.md) admit a common large independent set while other graphs witness the negative arrow. In a separate [spaced collapse construction](paper/support.md), every finite product on one sparse support is good, yet adjacent coordinates elsewhere still witness the negative arrow.
- The [three-level argument](paper/joins.md) separates a local domination hypothesis from the graph construction under explicit product and forcing assumptions. The [interleaving analysis](paper/forcing.md) requires specific name-reading and preservation hypotheses. Neither argument establishes that an arbitrary proposed forcing satisfies those hypotheses.

## Context

The 30 December 2026 [survey](PRIOR_WORK.md) found no complete ZFC resolution in the sources checked. Erdős–Hajnal–Rado give the classical GCH case. Garti–Hayut–Shelah discuss consistency with a strong limit and a power-set gap. Garti–Gitik–Shelah provide background on cardinal characteristics. Larson and Lambie-Hanson–Weinert study the local ordinal relations. DotCSV and Svyable present conditional approaches. Daniel Seijo studies smaller ordinal targets. The survey distinguishes these scopes and links to the sources.

## Finite verification

Run the following from a Git checkout with Bash, Git, GNU sha256sum and Python 3.10 or later. No third-party Python packages are needed.

~~~sh
./verify.sh
~~~

The default run works offline. It checks tracked files, home-directory paths, symlinks, untracked files, the complete checksum manifest and both [upstream snapshots](upstream). It then runs every full enumeration, binds the script digest and counts to the corresponding constants.json and marked report entries, compares the emitted JSON certificates with separate replays, and tests the planted faults. Each fault must exit 10 with its expected diagnostic. Each suite restores its inputs and checks exit 0 and CONTROL_OK.

| Gate-0 suite and finite scope | Counts | Replayed counts | Faults | Restored |
|---|---:|---:|---:|---:|
| [Rado cuts and tuple types](checks/pcf/report.md) | 5 | 2 | 2 | 1 |
| [Six-point inverse-order graphs](checks/inverse/report.md) | 5 | 3 | 3 | 1 |
| [Five-height tables and rank charges](checks/joins/report.md) | 6 | 6 | 4 | 1 |
| [Walks, intervals and cells](checks/support/report.md) | 9 | 9 | 4 | 1 |
| [Decision tables and overlapping corners](checks/forcing/report.md) | 9 | 9 | 6 | 1 |
| **Total** | **34** | **29** | **19** | **5** |

The first two replays cover cuts and order types, and the six-point greedy table, respectively. Their remaining five counters are checked by the full verifiers only. The two files named verify_1168_r2.py implement different enumerations. All replays share finite specifications and serialization conventions with the corresponding verifiers. Their agreement cannot certify forcing arguments, scales, stationary sets or conclusions about infinite cardinals.

To compare the two snapshots byte for byte with GitHub in addition to the local checks, run the following.

~~~sh
./verify.sh --online
~~~

The [problem](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/1168.lean) and [predicate](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjecturesForMathlib/SetTheory/Ordinal/PartitionRelation.lean) are pinned to the same revision. The check compares source text and hashes only. The upstream theorem bodies contain sorry. No Lean proof is supplied.

## License

[Apache License 2.0](LICENSE). The unmodified Lean snapshots retain the copyright and license notices of the Formal Conjectures Authors.
