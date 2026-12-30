# Scale supports and forcing obstructions for Erdős #1168

**Nicolas Fernando Martini** · 30 December 2026

## Abstract

A countable sequence of triangle-free graphs witnesses the negative partition relation if every large set contains an edge of at least one graph. We study constructions in which vertices are rows in a product of regular cardinals and an edge is detected on a finite set of coordinates. We give an exact criterion for fixed disjoint tests to work universally over scales, and a transversal criterion for arbitrary overlapping blocks. Two forcing arguments explain why a construction can fail on a chosen support even in a universe where the negative relation holds. We also isolate the extra assumptions needed to apply adjacent-coordinate constructions after forcing. The unrestricted ZFC question and the consistency of the opposite arrow remain unresolved here.

## 1. Statement and conventions

Let $\mu=\aleph_\omega$ and $\kappa=\mu^+$. The [catalogue](https://www.erdosproblems.com/1168) asks for a ZFC proof of

$$
N\colon\qquad \kappa\nrightarrow(\kappa,(3)_\omega)^2 .
$$

This means there is a colouring of unordered pairs of distinct vertices by natural numbers with no zero-homogeneous set of size $\kappa$ and no monochromatic triangle of any positive colour. The positive colour classes form simple triangle-free graphs $G_n$ indexed by $n<\omega$. Conversely, given such graphs meeting every $\kappa$-set, colour each pair by the least applicable index plus one, or zero when none applies. Overlaps cause no problem since positive colour classes are subgraphs. Thus $\neg N$ requires a **single common** independent $\kappa$-set for every countable family. Taking a different set for each graph is insufficient.

The [upstream declaration](upstream/1168.lean) negates [CardinalCountableColorRamsey](upstream/PartitionRelation.lean) at precisely this cardinal. The separate theorem under GCH has an additional hypothesis. The arguments below use ordinary set theory, including the cited scale theorem, standard forcing facts, and explicit extra hypotheses where indicated. No kernel verification is claimed.

Two boundary cases explain the choice of parameters. Under $2^\mu=\kappa$ the classical theorem of Erdős–Hajnal–Rado applies. When $\kappa\le 2^\omega$, inject the vertices into binary sequences and use the first differing bit index plus one. Three binary strings cannot differ pairwise at the same bit. Thus a possible countermodel would have $2^\omega<\mu$ by König’s theorem and $2^\mu>\kappa$. The [literature record](PRIOR_WORK.md) gives sources and the scope of previous results.

## 2. Which coordinates matter?

A support $D$ is a strictly increasing sequence of regular cardinals cofinal in $\mu$, identified with its range. A row is a member of $\prod D$. Write $f<^*g$ when $f(\theta)<g(\theta)$ except at finitely many coordinates. A scale is a strictly increasing cofinal sequence of length $\kappa$ for this order. A cofinal list of that length suffices. At each stage assign the next request and all earlier rows distinct slots below $\mu$. At a coordinate other than the first, strictly bound all entries in slots below the preceding cardinal. Regularity makes the bound legal, and each slot eventually contributes. Shelah’s theorem supplies a scale on some support. It does not specify the consecutive pairs occurring on it.

Call a nonempty finite $F\subseteq D$ **bad** if countably many triangle-free graphs on $\prod F$ have no common independent set meeting every strict upper corner. A corner consists of the tuples strictly exceeding a specified bound at every coordinate. Otherwise call $F$ **good**. Pullback along a coordinate projection preserves triangle-freeness since a triangle would project to three distinct vertices. The distinction between cofinality and size is essential. On $\theta\times\lambda$ for regular $\theta<\lambda$, even a single column has size $\lambda$. Cofinality requires unboundedly many full columns, since all the shorter columns together are bounded in height.

**Disjoint blocks.** For a support carrying a scale, arbitrarily late bad finite blocks are equivalent to the existence of a fixed disjoint sequence of blocks with fixed countable tests whose pullbacks witness $N$ on *every* scale on that support. For the forward direction choose successive bad blocks. A large independent family would miss one corner on each block. Glue these bounds into a single row. Every sufficiently late index eventually exceeds it and therefore hits all sufficiently late corners. Conversely, on a tail with only good blocks, round each successive row of the scale recursion upward into a cofinal independent set on each disjoint block. Freeze the finitely many exceptional blocks. At each step dominate the previously **rounded** rows. This defeats the proposed list. [Chapter B, §1](paper/blocks.md) gives the full quantifiers, ordinal translation and single-graph normal form.

**Overlapping blocks.** Assume $2^\omega<\mu$ and take $D$ to be all the infinite regular cardinals strictly between $2^\omega$ and $\mu$. For any family of finite nonempty blocks there is a dichotomy.

1. Some $\kappa$ indexed rows have the property that every $\kappa$-sized subfamily projects cofinally on some block.
2. One set $E\subseteq D$ meets every block and every family of at most $\kappa$ rows on $E$ has a common eventual strict bound.

The second alternative precludes the first by thinning to a fixed finite record of exceptions. If the second fails, combine an unbounded family on each transversal by coordinatewise suprema, possible since there are at most $2^\omega$ transversals. Use the slot recursion to make the sequence eventually increasing. Missing a corner on every block would give each row a choice of a failed coordinate in each block. Thin to $\kappa$ identical choices and combine the bounds on the selected coordinates. This bounds the sequence on a transversal, a contradiction. See [chapter E, §6](paper/forcing.md) for the details and the relation to possible cofinalities (PCF).

Apply the dichotomy to **all** bad finite blocks. Alternative 1 gives $N$. Consequently a model of $\neg N$ must admit the transversal in alternative 2. This necessary condition leaves open graphs that depend on the full pair of rows.

## 3. What the forcing arguments separate

| Setting | Consequence and limit |
|---|---|
| Full-support product of large Cohen forcings over GCH | [Chapter A](paper/rado.md) shows that each countable family of pullbacks of the Erdős–Rado triple graph admits a common independent set of size $\kappa$. [Chapter B](paper/blocks.md) constructs different triangle-free graphs witnessing $N$ in the same extension. The forcing adds no countable ordinal sequences, so a ground scale on all levels remains cofinal. |
| Spaced Lévy collapses over GCH and a sequence of measurables | [Chapter C, §§5–7](paper/support.md) gives one sparse support with all finite blocks good. One scale defeats all the indicated closed-projection tests, even when triangle-freeness is required only on that scale. Adjacent pairs elsewhere still yield $N$. The construction for each prescribed sparse pattern can use a different extension. |
| Consecutive groups of three levels | [Chapter D](paper/joins.md) gives a conditional separation. A long middle product obstructs simultaneous pointwise domination on infinitely many levels. Two short outer products and the specified fresh Cohen rows still yield $N$ across the joins. No particular preparation is asserted to meet all these hypotheses. |
| Changing the order of collapses and power-set forcing | [Chapter E, §§2–5](paper/forcing.md) codes old subsets in the precisely spaced full-support iteration. A different argument for interleavings needs direct closure, path reading and projection bounds. Local positivity at surviving points alone does not control their successors. |

In particular the first two rows concern distinct forcing constructions. The first uses a product computed in the ground universe. The second uses an iteration with stage forcings computed in intermediate universes. Moving a proof from one to the other requires a separate preservation argument.

## 4. Remaining gaps and evidence

For a construction through disjoint blocks one still needs a single scale support with sufficiently many useful blocks. Local arithmetic alone need not supply the required support. Conversely, a model of $\neg N$ would have to handle arbitrary graph names simultaneously. Counting closed codes on a chosen product leaves many graphs unrepresented. The countably distributive ideal shortcut and interval-marking restrictions in [chapter E, §§5 and 7](paper/forcing.md) apply only under their stated hypotheses.

The chapters are mathematical arguments in prose. The [finite suites](README.md#finite-verification) check selected local rules, including the removal of triangle blockers, finite decisions and the merging of failed corners. They establish neither infinite transfers nor the existence of the stated forcing presentations. In chapters A and B the letter $P$ denotes a forcing, while in D and E it denotes $\neg N$.
