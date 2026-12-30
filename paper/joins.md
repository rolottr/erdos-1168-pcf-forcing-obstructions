# D. Three levels, domination and fresh Cohen rows

## 1. Two different sufficient conditions

Throughout, $\mu=\aleph_\omega$, $\kappa=\mu^+$ and $\theta_k=\aleph_k$. Write $N$ for the existence of countably many simple triangle-free graphs on $\kappa$ whose union meets every set of size $\kappa$. A common independent set avoids edges of every graph. See the [main report](../REPORT.md) for the equivalence with the partition statement. Here $P=\neg N$. An almost-base for a uniform ultrafilter $U$ on $\mu$ is a family $\mathcal B\subseteq U$ such that every $A\in U$ admits some $B\in\mathcal B$ with $|B\setminus A|<\mu$. The size bound under discussion is $|\mathcal B|\le\kappa$. [DotCSV](https://github.com/dotcsv/ErdosProblems/tree/main/problems/1168) studies this hypothesis and criteria involving local functions. Section 2 concerns the almost-base. Sections 3–5 test pointwise domination on infinitely many levels, denoted by (D). Failure of one sufficient condition alone does not decide the partition relation.

## 2. What the almost-base test rules out

Throughout, errors have cardinality $<\mu$, even if unbounded in $\mu$. On disjoint levels of infinite regular sizes $\theta_n$ increasing to $\mu$, partition each level into two sets of size $\theta_n$. Both meet every final segment in full size. The union of the first halves therefore splits **every** union of tails over an infinite set of levels into two sets of size $\mu$. This survives deleting $<\mu$ points. Finite intersections of such generators with supports in one free ultrafilter still have that form before errors, by taking maxima on the common support. No choice or exactness of a scale turns these generators into an almost-base deciding the split.

[Wu, pp. 1–2](https://arxiv.org/pdf/2611.17643v1) uses exactly the ideal $[\mu]^{<\mu}$ and reports $\mathfrak u^*(\mu)=\mu^{++}$ in [Gitik's model](https://www.math.tau.ac.il/~gitik/str-spectrum2.pdf). The dichotomy covers all uniform ultrafilters, using a strongly uniform image or a regularizing family with a long product. No argument here depends on upgrading ordinary character to almost-character. [DotCSV](https://github.com/dotcsv/ErdosProblems/blob/efbf9a1aee8aa74fde1d88ffca8554f38b807448/problems/1168/paper.tex) already discusses the failure of the hypothesis. Its failure supplies no independent set for arbitrary graphs.

## 3. A conditional separation on three repeating levels

All assumptions of this test are explicit. In a final universe list a tail of the finite alephs in consecutive groups
$$
 a_n<b_n<c_n<a_{n+1},\qquad b_n=a_n^+,\quad c_n=b_n^+,\quad a_{n+1}=c_n^+ .
$$
Call a product short if it has a family of at most $\kappa$ rows eventually strictly dominating every row. Use these assumptions.

- **Products.** The products of the $a_n$'s and of the $c_n$'s are short. In $\prod_n b_n$ every family of at most $\kappa$ rows has a common eventual strict upper bound. A strictly eventually increasing cofinal scale of length $\kappa^+$ suffices for this last clause, by taking an index above all the individual thresholds.
- **Powers.** $2^{a_n}=b_n,\ 2^{c_n}=b_{n+1}$.
- **Local forcing.** At each pair $(\theta,\lambda)=(c_n,a_{n+1})$ the presentation in §4 is available with $M=b_{n+1}$. The ground and the presentation may vary with $n$.

**Conclusion.** In this universe $N$ holds, while DotCSV's sufficient condition (D) fails. In particular the latter failure cannot by itself establish $P$ under these hypotheses. This is a conditional implication. I do not assert that the three hypotheses follow in ZFC.

### Why domination fails

Write $\mathfrak d_\theta$ for the least size of an eventually dominating family in $\theta^\theta$, ignoring bounded argument sets. Under the powers and §4,
$\mathfrak d_{a_n}=b_n$ and $\mathfrak d_{c_n}=b_{n+1}$.
The first equality uses the diagonal bound on any $\theta$ functions at regular $\theta$, taking the supremum of successors of values of the first $t$ functions at $t$. The second uses fresh rows below.

For each $\theta=a_n,c_n$ enumerate a dominating family of length $\mathfrak d_\theta$. Assign each function $h$ the least index $r_\theta(h)$ of a member eventually dominating it. This map is monotone and has cofinal range, since a bounded range would give a smaller dominating family. There is no need for the family itself to form a chain. At $\theta=b_n$ use $r_\theta(h)=h(0)$.

Condition (D) asks for $\kappa$ rows of functions $H^\alpha_\theta:\theta\to\theta$ such that for every row $F$ one $H^\alpha$ dominates $F$ pointwise on infinitely many whole levels. Given any proposed rows, at coordinate $n$ of the long product charge to $b_n$ the ranks from $a_n,b_n,c_{n-1}$, omitting the predecessor at the first index. Take their maximum for each $\alpha$. By the long-product assumption one row $g$ eventually strictly exceeds each resulting row. At each level choose $F_\theta$ with rank at least the corresponding $g(n)$. Complete the finitely many omitted levels arbitrarily. For each fixed $\alpha$ its ranks are eventually strictly smaller on all three kinds of levels. Monotonicity precludes even eventual domination there, except that at the evaluation levels we only preclude pointwise domination. Thus (D) fails.

This also gives a direct check on any attempt to recover (D) through just the two outer short products. The rank on the last level of a group goes to the **next** middle level. The rank obstruction here only needs the dominating numbers.

## 4. A local graph that survives new large sets

Here is the fresh-coordinate test used in §3. It adapts the earlier-neighbour exclusion in [chapter C, §2](support.md), which compares [Lambie-Hanson–Weinert §4](https://arxiv.org/abs/1701.05791). The collapse can supply the height enumerations. There is no need to have $|\rho|\le\theta$ already in the original ground for every $\rho<\lambda$.

Start in $V$ with regular infinite $\theta<\lambda\le M$. In a product $R\times Q$ let $Q$ consist of partial functions $M\times\theta\to\theta$ of size $<\theta$, ordered by extension. Assume

1. the full product is $\lambda$-cc in $V$,
2. $R$ alone makes $\lambda=\theta^+$ preserving $\theta,\lambda$ as regular cardinals, and this holds also in the product extension,
3. the final universe extends the product extension without adding subsets of $\theta$, with the same regular $\theta,\lambda$, $\lambda=\theta^+$ and $M$ a regular cardinal there.

A cone of the Cohen forcing works by reserving fresh rows outside the initial domain. Binary Cohen coordinates give the same forcing on dense suborders in the ground, by coding each ordinal $t<\theta$ as $0^t1$, using strings of completed blocks, and taking unions of fewer than $\theta$ blocks. For the reverse decoding use strings ending after a completed block or a limit of such ends. This identification precedes the other forcing.

Let $u_\eta$ be the Cohen rows. Every function from $\theta$ to $\theta$ in the final universe occurs in the product extension. A name there can be read using fewer than $\lambda$ row indices by taking one maximal deciding antichain per argument and uniting the row supports. This bound holds also for any fixed tuple of subsets or functions coded on $\theta$. The name may use the whole $R$-generic. In the product omitting any one unused row it already determines the same object. Indeed the deciding antichains remain maximal in the subproduct.

Given fewer than $M$ functions in the final universe, the union of their individual supports has size $<M$ there. Choose a fresh row. Above any prescribed argument bound one can make this row exceed any particular one of the functions, by extending an arbitrary condition at one free argument. A single ordinal assignment gives a ground condition even in the extension by the remaining factors. Genericity meets these dense sets for each function individually. Thus $\mathfrak d_\theta\ge M$. The first $\lambda$ rows alone are unbounded under eventual domination, since a proposed bound has support of size $<\lambda$. This explains why assuming equal local bounding and dominating numbers would miss the case $M>\lambda$.

### Construction and hitting proof

In the $R$-extension fix injections $e_\rho:\rho\to\theta$ for $\rho<\lambda$. Recursively in lexicographic order of $(\rho,j)\in\lambda\times\theta$, put
$$
 B_{\rho j}=\bigcup_{h<j}\ \bigcup_{\xi\in C_{\rho h}} C_{\xi j},
 \qquad
 C_{\rho j}=\{\xi<\rho:e_\rho(\xi)<u_\rho(j)\}\setminus B_{\rho j}.
$$
Each $C$ has size $<\theta$ by injection, each $B$ by regularity. Put an undirected edge between $(i,\rho)$ and $(j,\xi)$ when $i<j$ and $\xi\in C_{\rho j}$. A triangle would have columns $i<h<j$ and heights $\rho>\xi>z$. But $\xi\in C_{\rho h}$ gives $C_{\xi j}\subseteq B_{\rho j}$, so $z$ cannot be in both $C_{\xi j}$ and $C_{\rho j}$.

A stronger hitting property holds. For every unbounded $J\subseteq\theta$ and each choice of sets $A_j\in[\lambda]^\theta$ for $j\in J$, every sufficiently large $\rho<\lambda$ satisfies
$$
 \{j\in J:C_{\rho j}\cap A_j\ne\varnothing\}\text{ is unbounded in }\theta. \tag{*}
$$
To see this, bound all the chosen heights below one $\delta<\lambda$, using $\theta\cdot\theta<\lambda$ and regularity. The relation coding the pools via $e_\delta$, together with $J$, is coded by a subset of $\theta$. Thus it is available in the product extension and its name uses a bounded set of row indices below $\lambda$, possibly together with rows outside $\lambda$. For any $\rho>\delta$ beyond that bound, factor off row $\rho$. The remaining extension knows the enumerations, $J$, all the pools and the full tables at earlier heights. The latter assertion follows by the recursion, which at earlier heights never consults row $\rho$.

In this remaining extension start from any condition of the omitted ground row and any argument bound. Choose $j\in J$ higher than the bound and the entire domain of the condition. Fill in zeros at every missing argument below $j$. This determines the earlier cells of this row and hence $B_{\rho j}$. Choose $z\in A_j\setminus B_{\rho j}$ and assign $e_\rho(z)+1$ at $j$. The zero-filled condition is in $V$ since it is defined by the old condition and the ordinal $j$. The last extension also uses just one ordinal value. This proves density and (*). It avoids assuming that an arbitrary sequence of new choices of length $<\theta$ forms a ground condition.

A coordinatewise cofinal subset of $\theta\times\lambda$ has unboundedly many full columns, meaning columns of size $\lambda$. Otherwise the union of the remaining short columns would be bounded in height. Take those full columns as $J$, choose $\theta$ heights per column as the pools and fix any full source column $i$. Take a sufficiently high $\rho$ there and apply (*) with $j>i$. This gives an internal edge. In particular **the full source column itself can be new**. Only its unboundedness and the coded small pools were used. This is stronger than preserving the graph by assuming no new subsets of $\lambda$.

### Lifting through the joins

Apply this graph on $c_n\times a_{n+1}$ and pull it back along $\kappa$ rows in the product of these pairs. The rows can be chosen to eventually exceed every fixed bound in both coordinates, with every sufficiently late row having that property. For detail, combine the two short families by taking all pairs of indices. Recursively at $\alpha<\kappa$ dominate the next combined row and all earlier chosen rows eventually. Give those at most $\mu$ requests distinct slots below $\mu$. At $n$ take the supremum of successors of the requested entries in slots below $a_n$, separately in each factor. Both suprema are legal and every slot is eventually used.

If a set of $\kappa$ indices avoids all edges, its projection on each pair misses an upper corner by the local result. Glue the corner bounds into one row. A sufficiently late member of the set eventually exceeds that row, which is impossible. Pullback permits repetitions since the graphs have no loops. This proves $N$ under §3's assumptions.

## 5. Testing the proposed positive model

[Gitik §2, p. 2](https://www.math.tau.ac.il/~gitik/str-spectrum2.pdf#page=2) describes surviving levels $\kappa_n,\kappa_n^{++},\kappa_n^{+3}$ in **ground** notation. The old first successor is collapsed. These correspond to $a_n,b_n,c_n$. The middle product is assigned true cofinality $\mu^{++}$ modulo bounded sets, and the text describes the other relevant products as short. The high power at $c_n$ is obtained by Cohen subsets. The precise hypotheses needed above are shortness at **both** $c_n$ and $a_{n+1}$ and the actual fresh-row presentation. Cardinal arithmetic or a statement about splitting numbers in isolation does not supply that presentation.

There is a specific sufficient forcing test. In the notation of [Gitik–Merimovich, Definitions 4.10, 4.18, Note 4.19, Lemma 4.20 and Claim 4.24](https://www.carmimerimovich.net/publications/1997-Possible_values_for_2_power_Alephn_and_2_power_alephw.pdf), cut a cone whose finite stem already contains the next point $\lambda$ at the forcing coordinates **below** $\lambda$. Suppose in that presentation

- $\lambda$ is inaccessible before the cut, the high factor has the Prikry decision property and admits direct lower bounds for chains of length $<\lambda$,
- the lower factors include $\operatorname{Col}(\theta,{<}\lambda)$ and the indicated $Q$ with $\theta=c_n$ and $M=b_{n+1}$. Other lower factors are finite products of partial-function collapses or Cohen forcings with supports of size $<\theta$ and fewer than $\lambda$ values available at each address, with compatibility by union. Include any final small collapse here if it is an independent ground factor,
- the claimed final cardinal pattern and regularities hold.

First force with the high factor. It adds no subsets of any ordinal below $\lambda$ by successively deciding membership by direct extensions and taking a lower bound. It also adds no sequences of length $<\lambda$ of ordinals below $\lambda$ **if** $\lambda$ stays regular. For this application regularity follows from final regularity, since an intermediate short cofinal sequence cannot be removed later. Thus $\lambda$ is still inaccessible. Bounded subsets alone would not have justified the regularity step.

In that intermediate universe the old lower product has the $\lambda$-cc. For $\lambda$ supports of size $<\theta$ take a $\Delta$-system of size $\lambda$ by inaccessibility, tagging the factors. One direct proof codes the union of supports into $\lambda$. On indices of cofinality $\theta$ the part of the corresponding support below its index is bounded there. Press down this bound and thin to a common part by strong limit and regularity. Recursively space indices beyond all previous supports. On the common root there are fewer than $\lambda$ assignments by inaccessibility. Two conditions with equal assignments are compatible by ground union. In particular this argument handles a Cohen factor with an address set larger than $\lambda$. One need not assume the chain condition at the exceptional cut from a formula for the other cuts.

The collapse already supplies the injections in the remaining factors without $Q$, and the final pattern ensures that $\theta,\lambda$ survive there. The Cohen poset may still consist of the original ground conditions. For the proof of §4 only zero filling, single assignments, fresh rows and factorization are required. If the high factor can add short sequences of addresses above $\lambda$, one uses those original conditions throughout, without identifying them with all partial functions in the intermediate universe. The support and density proofs go through verbatim. This establishes the conditional transfer from such a cut. I have not independently derived the guiding generics, the pure decision theorem, every cone identification for the specific preparation, or the two short scales. I use the displayed profile only to test the suggested countermodel.

### What a positive extension would have to change

Even a further extension retaining the cardinals and the small power sets at the joins cannot simply use new $\lambda$-sized columns to escape. Suppose it satisfies $P$. Apply that assertion to the old pulled-back graphs. For every join the projection of the resulting independent set misses a corner, by (*). For each index of that set choose one failed side at each join. If $2^\omega<\kappa$, thin to $\kappa$ indices with one common choice of sides. This gives a transversal of the pairs and a function on those chosen coordinates eventually dominating **all old rows** restricted there. Indeed for any old row, a sufficiently late chosen scale index exceeds it eventually, and that index is below the missed-corner bounds on the selected sides. The transversal may be new.

In particular this is impossible if every new countable set of ordinals is contained in an old set of size $<\mu$. Apply the cover property to the range of the proposed bound. In the old universe, above the size of the cover, take at each regular coordinate the supremum of successors of its intersection with the cover. The resulting old row beats the proposed bound on every sufficiently late selected coordinate. See also [chapter E, §6](forcing.md). The argument concerns these particular tests. Without preserved small sets or a small cover it does not construct $P$.

Extrapolating the smaller targets in [Seijo’s argument](https://github.com/palmentropyc/erdos-1168/blob/main/PROOF.md) by taking countable limits would also require a preservation lemma. For example partition $\kappa$ into countably many sets of size $\kappa$ and take successive tail unions. Each has size $\kappa$, while their intersection is empty. This only rules out inferring a limit reservoir from size and descent. A $\kappa$-complete uniform ideal with a countably distributive quotient cannot supply a general repair here either. Inject $\kappa$ into $\mu^\omega$ by König. At each argument the positive conditions deciding the value modulo the ideal are dense by completeness. A common refinement would be constant on every argument after deleting countably many null sets, leaving at most one point.
