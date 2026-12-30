# E. Forcing order, overlapping blocks and stationary sets

Running the double-spaced full-support Lévy iteration after increasing the power set restores power equality at the limit (§2). The same coding argument need not apply to interleaved forcings. In a class of interleavings with the decision property in §3, however, the normal points and their successors supply adjacent scale coordinates. With local power equality this gives the **negative** relation, even if all finite products of just the normal points are positive (§4).

On the ZFC side, §6 gives a simultaneous test for all overlapping blocks. A positive model must have one set of levels meeting every bad block on a tail, on which **every** family of $\kappa$ rows is eventually bounded. I cannot exclude such a set. The other barriers concern a fixed pool of targets (§6) and marking almost whole club intervals (§7).

## 1. Target and inputs

In the final universe write $\mu=\aleph_\omega$, $\kappa=\mu^+$. The [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/1168.lean) asks for $N$, the existence of a sequence of simple triangle-free graphs $G_n$ on $\kappa$ such that every $\kappa$-subset contains an edge of some $G_n$. Colour a pair by the least applicable index plus one, or zero if none. Conversely take the nonzero colour classes. Its negation $P$ requires a common independent $\kappa$-set for **every** such sequence. The reference check compares text and digests only.

* [Erdős–Hajnal–Rado, Theorem 10](https://doi.org/10.1007/BF01886396) gives $N$ when $2^\mu=\kappa$. [EPAD](https://erdosproblemaday.com/report/1168) notes the first-difference argument when $\kappa\le 2^\omega$. Assign distinct binary reals and use the least differing bit plus one. Three binary digits cannot be pairwise distinct.
* [Garti–Hayut–Shelah (GHS), §2](https://arxiv.org/pdf/2502.16625v2) give a consistency result for $N$ with strong limit $\mu$ and failure of SCH. [DotCSV, forcing paper, Theorem 2 and §§7–9](https://github.com/dotcsv/ErdosProblems/blob/e55e35675b7fb6daad933ed3481658705c70502a/problems/1168/forcing/paper.tex) describes adjacent scales with **right-inclusive** collapses and discusses antecedents in [Garti–Gitik–Shelah](https://doi.org/10.1007/s10474-019-00971-0). See also the [two-product argument](https://github.com/Svyable/erdos-1168/blob/main/research/RADO-TWO-PRODUCTS.md). No priority or independent verification of those forcing constructions is claimed. Here we test the case where the normal points themselves survive.

A support is an increasing sequence of regular cardinals cofinal in $\mu$. A scale here is a strictly eventually increasing, eventually cofinal sequence of length $\kappa$ in the product. A cofinal family of size $\kappa$ suffices. Recursively dominate the next family member and all earlier rows. Give the at most $\mu$ functions distinct indices below $\mu$ and at coordinate $n>0$ bound the values whose indices are below the preceding regular, strictly. Each index counts eventually. This also combines two cofinal families on disjoint supports by taking all pairs of rows.

A finite block is bad if a countable triangle-free family on its product has no common independent set meeting every strict upper corner. Arbitrarily late bad blocks on one scale support give $N$. Choose disjoint successive blocks and pull their graphs back along the scale. An independent $\kappa$-set of indices would miss a corner on each block. Glue these bounds into a single function, exceeded eventually by all sufficiently late rows, a contradiction. For $\theta<\lambda$ regular, cofinality in $\theta\times\lambda$ means that unboundedly many columns have $\lambda$ heights, since all short columns together are bounded in height. Thus badness includes the single-graph ordinal relation $\lambda\cdot\theta\nrightarrow(\lambda\cdot\theta,3)^2$. [Larson](https://doi.org/10.1007/978-94-015-8988-8_8) gives this for $\lambda=\theta^+=\mathfrak d_\theta$ (see also the direct [chapter C](support.md) table). [Lambie-Hanson–Weinert, Theorem 4.2](https://arxiv.org/pdf/1701.05791) use $\lambda=\theta^+=\mathfrak b_\theta=\bullet(\theta)$. Here $\mathfrak b,\mathfrak d$ use eventual order, and stick $\bullet(\theta)$ asks for a family of $\theta$-subsets of $\theta^+$ guessing every full-sized set by inclusion.

## 2. A full-support collapse after increasing the power set

**Claim.** In any ground with increasing measurable $\lambda_n$ of supremum $\mu$, let $\tau_0=\aleph_2$, $\tau_n=\lambda_{n-1}^+$ for $n>0$. Iterate $\operatorname{Coll}(\tau_n,{<}\lambda_n)$ with full support for $\omega$ stages as in [chapter C](support.md). Then $\mu=\aleph_\omega$, $\kappa=(\mu^+)^V=\mu^+$ and $2^\mu=\kappa$ in the extension. No ground GCH assumption is needed. If the old power set had cardinal greater than $\kappa$, its old cardinal has been collapsed.

This adapts the scale coding in [Honzík, Observation 4.3](https://doi.org/10.1016/j.apal.2009.11.002) for a full product of Cohen forcings. A relevant [MathOverflow discussion](https://mathoverflow.net/questions/466283/naive-way-to-violate-mathsfsch-at-aleph-omega) asks about a wider gap. The following address choice uses the exact spacing.

Use collapse conditions of size $<\tau_n$ at addresses $(\xi,\eta)$, $\tau_n\le\xi<\lambda_n$, $\eta<\tau_n$, with values below $\xi$. The prefix before stage $n>0$ has a dense presentation of size at most $\lambda_{n-1}$. Indeed at each inaccessible $\lambda_i$ the smaller prefix preserves inaccessibility, the collapse is $\lambda_i$-cc by the generalized Δ-system lemma and has size $\lambda_i$. Names for indices below $\lambda_i$ can be specified by antichains of the smaller prefix, giving at most $\lambda_i$ choices by inaccessibility. The two-step chain condition preserves $\lambda_i$, and the collapse makes it $\tau_i^+$. The tail after stage $i$ is $<\lambda_i^+$-closed by coordinatewise recursion on names. Thus all these cardinals and their successors survive. The whole iteration adds no countable ordinal sequences. The singular $\mu$ stays a cardinal as a limit of preserved cardinals. If the cofinality of the old $\kappa$ fell, it would be regular below $\mu$, hence at most some $\lambda_i$. The tail adds no such sequence and the prefix of size $\le\lambda_i$ cannot add one cofinal in $\kappa$. Also $\mu$ stays strong limit. All subsets of $\lambda_i$ occur by the end of stage $i$, and the ground bound $2^{\lambda_i}$ on their names is smaller than $\lambda_{i+1}$.

Use [Shelah's scale theorem, as stated in Rinot, Fact 2.2](https://grigorsarg.github.io/assets/pdf/AssafP.pdf) **before** the iteration, when $\mu$ can have many more regulars below it. The intervals
$$
 [\lambda_{n-1}^+,\lambda_n]\qquad(n>0)
$$
cover every sufficiently large ground regular below $\mu$. Thin the theorem's cofinal set to one $\theta_n$ in each of infinitely many of these intervals, indexed by $n\in D$. Restrict the ground cofinal family of size $\kappa$ there. Extend a requested bound by zero off the selected coordinates to see that restriction works. We never require $\theta_n$ to survive.

At each selected stage reserve $\theta_n$ disjoint blocks of $\lambda_{n-1}$ addresses each, using ground injections into the address set of size $\lambda_n$. Both bits are legal values. For a full condition $p$, its stage name touches fewer than $\tau_n$ blocks. There is a **ground** bound $b_n<\theta_n$ on their indices forced by the prefix of $p$. In the prefix extension $\theta_n$ is still regular, so a strict bound exists there. A deciding antichain has size at most $\lambda_{n-1}<\theta_n$, so take a ground bound on the possible bounds.

Fix any ground $X\subseteq\mu$. Choose a ground family row exceeding the $b_n$ eventually. Strengthen $p$ on all sufficiently late selected coordinates by putting the characteristic function of $X\cap\lambda_{n-1}$ on that row's block. Each new name is the union with this fixed assignment below the current prefix. The block is fresh under every history allowed by that prefix, and $\lambda_{n-1}<\tau_n$. Full support allows all the changes at once. This proves density for each $X$ separately. For any row decode by taking the set of ordinals whose bits are eventually one along the selected blocks, reading values other than one as zero. Each old $X$ is decoded by some row.

Finally all functions $\omega\to\mu$ are old, and each has a ground code in $\mathcal P(\mu)^V$. Thus $\mu^\omega\le\kappa$ in the extension. By strong limit and countable cofinality, coding each new subset by its restrictions gives $2^\mu\le\mu^\omega$. Cantor gives equality with $\kappa$. This proves the claim and hence $N$.

**Boundary.** The proof still works if a ground cofinal family of size $\kappa$ is available on regulars in infinitely many of the actual collapse intervals with prefixes smaller than their lower ends. For wider spacing some regulars may fall outside the intervals. For interleaving, independently filling infinitely many blocks can violate the upper-part restrictions. Neither variant is automatically covered.

## 3. Interleaving and adjacent coordinates

Here is a **conditional obstruction** to an interleaved positive model. A decision property for individual ordinal names already gives two short products, even if $2^\mu$ and $\operatorname{pp}(\mu)$ in the extension are large.

### Precise assumptions

In the ground $V$ let $\mu$ be strongly inaccessible with $2^\mu=\kappa=\mu^+$. In the extension let $\mu=\aleph_\omega$ with successor still $\kappa$. Let the increasing sequence $\rho_n$ tending to $\mu$ consist of ground inaccessibles surviving as regular cardinals, with $(\rho_n^+)^V=\rho_n^+<\rho_{n+1}$.

Suppose conditions have finite stems fixing the first $l$ heights. Direct extensions leave those heights and length unchanged, and the direct order has lower bounds for descending countable sequences. Below any condition and for any name for one ordinal $<\mu$, assume one can directly strengthen to read the name as a ground function of a finite path of objects $x_0,\dots,x_{m-1}$, with strictly increasing projected heights $r(x_i)=\rho_{l+i}$. The length can be increased by ignoring extra objects. Require these features at the reading condition.

1. The objects belong to a ground set $X$ carrying a $\mu$-complete ultrafilter $W$. Their projected heights are inaccessible below $\mu$ and unbounded modulo $W$. Every function $h(x)<r(x)$ on a large set is constant modulo $W$. There is an injection $c:X\to\mu$ such that $r(x)<r(y)$ implies $c(x)<r(y)$ on a common large set. Restrict $X$ to it. In particular there are fewer than $\mu$ objects up to any fixed height.
2. Legal paths have measure one under the iterated Fubini product $W^m$, with the last quantifier innermost. The reading respects the forced ordinal bounds on every legal path, including bounds expressed in terms of its heights. For every $A\in W$ one can directly strengthen so the actual path is legal and lies in $A^m$. Later changes of support must project back to such a path.
3. For $h(x)<r(x)^+$ there is a ground $u$ on inaccessible heights with $u(t)<t^+$ and $h(x)<u(r(x))$ on a large set.

The length, domain, measure and function may all depend on the condition and the single name. A path-dependent upper bound suffices in place of exact reading if it is still strictly below the required coordinate cardinal.

### From finite paths to two scales

Every $W^m$-large set contains all **increasing-height** tuples of length $m$ from a single large set. Induct on $m$, the case $m=1$ being immediate. Thin the first $m-1$ objects to give large last sections. Index those sections by finite tuples of their $c$-codes. Fix a coding of finite tuples into $\mu$ and restrict last heights to the club of closure points of the coding. The projection concentrates on every club by regressiveness (on nonmembers above the first club point take the supremum of the club below the height). Take the diagonal intersection of the large sections, imposing each at every last object of height above its index. This is large by regressiveness of the least failing index. Intersect with the thinning from induction. The code at any earlier tuple is below the last height, as required.

Given a name $z\in\prod_n\rho_n$, fix $n>l$ and read $z(n)$ including the object at $n$. Remove any later variables one at a time, keeping equality on a product-large set. For fixed good prefixes through at least $n$, there are fewer than $\mu$ possible values, so completeness selects a single value at each elimination. At the object of index $n$ itself the resulting function is below its projected height. By regressiveness it too can be replaced by a value depending only on the preceding tuple. At all steps discard exceptional prefixes of product measure zero and use zero where a function needs totalization. The diagonal observation and direct thinning enforce the equality for the actual path.

For $t<\mu$ let $f_n(t)$ be the supremum of the successors of these last values over tuples with all heights at most $t$. This is below $\mu$ by the small fibres and regularity in $V$. Thin the object set further to heights closed under $f_n$. We have forced
$$
 z(n)< f_n(\rho_{n-1}) < \rho_n .
$$
When evaluating an arbitrary such table as a row, replace out-of-range values by zero. The last thinning prevents truncation on the path used here.

For a name $w\in\prod_n\rho_n^+$ remove future variables the same way, **retaining** the object at $n$. For each fixed last object $x$, take the supremum of successors of the remaining function values over the earlier tuples. There are at most $r(x)$ such tuples by the coding, hence this yields $h(x)<r(x)^+$. Set unusable values to zero. By item 3 and direct thinning we force
$$
 w(n)<u_n(\rho_n),\qquad u_n(t)<t^+ .
$$
Counting all objects of height $t$ together could give $t^{++}$ options, which is too many at $t^+$.

Perform the two readings for all $n>l$ by countably many direct extensions and take a lower bound. The chosen functions form a sequence **in the ground** by carrying out the recursion on names there. There are at most $(\mu^\mu)^V=\kappa$ possible ground tables, even allowing an extra natural-number argument. Evaluate all such tables on the generic sequence, truncating if necessary and padding omitted coordinates arbitrarily. Density from every starting condition proves cofinality in both products. By §1 we get a scale on $\{\rho_n,\rho_n^+:n<\omega\}$. In particular
$$
 \bigl(\exists^\infty n\ \mathfrak d_{\rho_n}=\rho_n^+\bigr)\quad\Longrightarrow\quad N.
$$
The other local hypotheses of §1 work as well. This argument uses neither square nor a good scale. Their failure cannot reverse the conclusion under these hypotheses.

### Relevance to an extender with interleaved collapses

Compare [GHS, pp. 15–18, especially Claim 2.7](https://arxiv.org/pdf/2502.16625v2#page=15). Use an extender ultrapower $j:V\to M$ with critical point $\mu$, correct $\mu^+$ and $\mu^{++}$, and a support $d\subseteq[\mu,\mu^{++})$ of size $\mu$ containing $\mu$. Suppose the seed $s=(j\upharpoonright d)^{-1}$ is in $M$, as required to form $W=E(d)$, and $r(x)=x(\mu)$. Then $j(r)(s)=\mu$, giving regressiveness. For a bijection $e:\mu\to d$, the seed gives
$$
 \operatorname{dom}(x)=e[r(x)],\qquad \operatorname{ran}(x)\subseteq r(x)^{++}
$$
on a large set, since $j(e)[\mu]=j[d]$ (pointwise image on the right). Encode each object by its height $t$ and its values in enumeration order, a function on $t$ into $t^{++}$. This code has rank below the next inaccessible. An injection of $V_\mu$ into $\mu$ sends $V_\gamma$ into $\gamma$ at club many closure points $\gamma$, by closing under the bounds on the images of the $V_\xi$ for $\xi<\mu$. This gives item 1 after thinning.

For item 3 take $j(h)(s)<\alpha<\mu^+$ and a ground surjection $e_\alpha:\mu\to\alpha$. The function $u(t)=\operatorname{otp}(e_\alpha[t])$ is below $t^+$ and $j(u)(\mu)=\alpha$, since $j(e_\alpha)[\mu]=j[\alpha]$. The seed gives the required comparison. If $M$ sees $\mu$ measurable, the projected points may also be taken measurable in $V$ by the seed test.

The forcing input needed for item 2 is the strong Prikry property in the **specific form** used in the proof of GHS Claim 2.7. Apply it to the dense open set deciding the ordinal. After a direct extension all legal pure paths of one fixed length decide. In the indicated one-point presentation, at each step the old large set is cut above a bound below $\mu$ fixed by the preceding path, so legal paths have full Fubini measure. Shrinking the large set and restricting its upper function preserves the guiding seed value. The projection requirement means that extensions with enlarged supports still strengthen the decisions on the projected paths. Together with countable direct closure these are the inputs used above.

The theorem is conditional on those forcing facts. I have not independently derived the strong property for a specific extender poset or constructed a guiding generic. A property allowing a further unrestricted direct strengthening **after** each path would require an extra bound on the possible decisions. It cannot simply replace pure reading. Collapsing the normal points themselves, changing the successor calculation, or dropping the small-fibre or diagonal features can escape this proof. In the prepared example GHS already conclude $N$ by their filter method.

## 4. Local positivity can survive the same analysis

Here is a separate finite-product transfer to handle the order of the collapses. It explains why proving local positivity on the normal points would still leave §3 in force.

Suppose that for every finite initial segment of the increasing $\rho_i$ the points are measurable in $V$, and in the final model the subsets of $\rho_n$ are exactly those in a generic extension by the finite **ground product**
$$
 \prod_{i\le n}\operatorname{Coll}^V(\tau_i,{<}\rho_i),
 \qquad 2^\omega<\tau_0<\rho_0,\quad
 \rho_{i-1}<\tau_i<\rho_i\ (i>0)
$$
for regular $\tau_i$. Assume the finite products preserve the listed $\rho_i$ and their successors, as follows also by factoring from the top down. These are additional capture hypotheses. In any application one must prove them, for example by factoring the lower collapses and showing the remaining forcing adds no relevant subsets. Local genericity of the collapses alone does not give capture.

**Sufficient criterion for capture.** Suppose stems of arbitrarily large length are dense. Below every condition of length $m+1$ assume a product decomposition into a cone in the finite collapse product $L$ through $m$ and an upper factor. Assume direct extension strengthens the lower vector arbitrarily and the upper part in an order closed under chains of length at most $\rho_m$. The binary case of §3 gives a direct decision of any sentence, since one of its two values occurs on a product-large set and we can thin diagonally.

Fix a name for a subset of $\rho_n$ and start below an arbitrary condition. Reach length $m+1$ with $m\ge n$. Enumerate the at most $\rho_m$ pairs $(\xi,b)$ with $\xi<\rho_n$ and $b$ in the lower cone. Starting with that $b$ and the current upper part, get a direct decision for membership of $\xi$ by some stronger lower vector $b'$ and stronger upper part. Record $b'$ and the answer, and carry only the upper refinement to the next step. Take upper lower bounds at limits including the end. With this final upper condition, for each $\xi$ the recorded deciding vectors are dense in the lower cone. Their answers give an $L$-name for the set. This works below every starting condition. To discard factors strictly after $n$, force with those finite factors first. Their product is closed under chains of length $\le\rho_n$, so adds no names coded as subsets of the product through $n$ times $\rho_n$. Nice names for subsets of $\rho_n$ over the shorter product have just this form. This proves capture under the stated factor and closure hypotheses, including for stems already longer than $n+1$.

**Claim.** Every finite product of the $\rho_i$ is good for a countable palette. If also $2^{\rho_n}=\rho_n^+$ in the ground, this equality persists by counting names in the size-$\rho_n$ prefix and using capture. Thus under §3's assumptions and this local arithmetic the same points give a good scale support, while adjoining their successors gives $N$.

**Proof.** Induct on the largest index $n$, treating the lower product of selected cardinals as a singleton if empty. Work in the finite forcing extension, which suffices by coding graphs and countable sequences of graphs by subsets of $\rho_n$. Force with the last collapse first. In that intermediate model one has the normal ideal from [chapter C, §5](support.md) $I$ on $\rho_n$ with positive sets carried by conditions closed under descending chains of length $<\tau_n$, refining any positive subset by actual inclusion.

To recall why, lift the normal ultrapower through this collapse by forcing with the tail $Q$ of its image. The tail is $<\tau_n$-closed by ultrapower closure and absence of new shorter sequences. For $A\subseteq\rho_n$ let $b_A$ be the Boolean value of $\rho_n\in j^*(A)$ over $Q$. Zero values give a normal uniform $\rho_n$-complete ideal by the critical point calculation, including for diagonal unions. Each tail condition $q$ is represented at $\rho_n$ by a sequence of original collapse conditions $p_\xi$. For the original generic $H$, the set $X_q=\{\xi:p_\xi\in H\}$ has Boolean value $[q]$, since the lifted test is membership of $q$ in the tail generic. Use pairs $(A,q)$ with $b_A=[q]$. To refine inside a positive subset $B$ take $q'\le q$ with $[q']\le b_B$ and use $B\cap X_{q'}$. At short limits intersect the sets with $X_r$ for a common lower bound $r$. This recalls the ideal argument before any of the smaller factors are forced.

Let $R$ be the remaining product of earlier collapses. It has size $<\tau_n$. Use an $R$-name for the given family, working below a condition forcing it triangle-free. For **each** stronger $p\in R$ and each colour separately process the relation of edges forced by $p$. There are $<\tau_n$ relations, and fewer than $\tau_n$ lower prefixes. Keep a positive height cell per prefix.

* Shrink cells pairwise disjointly. A positive intersection can be split since an atom would yield a uniform $\rho_n$-complete ultrafilter on a successor cardinal (decide the bits of distinct subsets of its predecessor). For each vertical graph take a positive independent subset. A positive neighbourhood works, and otherwise remove the diagonal union of the null neighbourhoods.
* For every relation and ordered pair of distinct prefixes remove all edges with the first height smaller than the second whenever possible by positive refinements of the cells. Refine to conditions and take lower bounds at limits. All requirements together number $<\tau_n$. Every surviving arc now meets every positive subrectangle in the indicated order, since an empty one was already available at its step.

Such an arc meets any positive target subset in positive later neighbourhoods for almost all sources modulo $I$. Otherwise remove from that target the diagonal union of the null later neighbourhoods of a positive set of exceptions. Thus **any three** surviving arcs in transitive order lift to a triple of heights, by choosing the first good for both later sets, then realizing the last arc in the two restricted sets.

After forcing with $R$ keep a prefix arc for a colour if a condition in its generic had that surviving arc. Three arcs in transitive order would lift by the preceding ground statement, applied to the three particular relations. Their three conditions have a common extension in the generic, forcing a triangle. This is why taking the union over all possible conditions regardless of compatibility would be invalid. Split arcs according to agreement or disagreement with a fixed well-order of the prefixes and symmetrize. Both graphs are triangle-free by sorting a proposed triangle.

These countably many lower graphs are already in the smaller product extension. Names for them in the last-collapse extension use subsets of a ground set of size $<\tau_n$ (conditions of $R$, pairs of lower prefixes and natural numbers), and the last collapse added none. Apply induction and take all retained heights over the resulting cofinal independent prefixes. Vertical edges are absent, all other edges would give a surviving arc by the forcing theorem, and the result is cofinal. This proves the claim without assuming that small forcing preserves closure of the old ideal.

This transfer concerns finite blocks. It makes no assertion about every graph on $\kappa$ being a projection of a closed test, or about running the enumeration from [chapter C, §7](support.md) with more than $\kappa$ codes. Even a master scale defeating those codes would need a further argument for arbitrary graphs.

## 5. Further barriers to transferring positivity

**Further forcing.** Start in the GCH extension constructed in [chapter C](support.md). A postforcing preserving the relevant cardinals cannot yield $P$ under either of the following sufficient conditions for preservation of $N$.

* It is $\kappa$-Knaster. A condition forcing a large independent set gives $\kappa$ conditions placing distinct vertices in it. A pairwise compatible subfamily of size $\kappa$ yields a ground contradiction. This is the [Svyable preservation argument](https://github.com/Svyable/erdos-1168/blob/main/research/RESIDUAL-CASE-MAP.md).
* Every new countable set of ordinals is covered by a ground set of size $<\mu$, and for infinitely many regular cardinals of finite aleph index $\theta$ the old functions $\theta\to\theta$ still eventually dominate all new ones. Indeed a row in the full product is dominated eventually by an old row, taking a strict bound on the covering set intersected with each sufficiently large regular. The ground scale remains cofinal. The local hypothesis gives $\mathfrak d_\theta=\theta^+$ at the specified levels by ground GCH and diagonalization. Apply §1. For example, an antichain size bound by one fixed cardinal $<\mu$ suffices for both conditions in this bullet, using maximal antichains deciding each coordinate.

The second argument uses a uniform small cover of the countable range. Being countably closed alone would keep the scale but might add new local functions. A further forcing preserving strong limit and adding no countable ordinal sequences already keeps $2^\mu=\kappa$ by coding.

**Closed local ideals in any proposed final model.** Suppose at a regular $\lambda$ we have [chapter C’s](support.md) positive-set conditions for a uniform $\lambda$-complete ideal, with actual shrinking, density inside every positive subset, and closure for descending chains of length $<\tau$. Then $2^\nu<\lambda$ for every $\nu<\tau$. Otherwise code points by distinct $\nu$-bit strings. Decide each bit by positive refinement, taking lower bounds through the end. The final positive set has size at most one. Thus $\tau=\lambda_{\rm prev}^+$ and $\lambda=\lambda_{\rm prev}^{++}$ force GCH at the previous level. The exact local hypothesis of [chapter C](support.md) at these spacings rules out large $\mathfrak d$ at all late levels, even without any assumption about how the model was made.

**A global ideal.** A countably distributive quotient by a uniform $\kappa$-complete ideal on $\kappa$ cannot exist. For any uniform $\kappa$-complete ideal on $\kappa$, inject $\kappa$ into $\mu^\omega$ by König. At each coordinate the requirement to be constant modulo the ideal is open dense in the quotient, by partition into $\mu$ cells. Simultaneous decisions give a positive set constant in every coordinate after removing countably many null sets, an impossibility. This uses distributivity for countably many arbitrary dense open sets.

More generally if a forcing extension admits $j:V\to M$ with transitive target and critical point $\kappa$, then in $M$ the old $\kappa$ lies below the successor of $\mu$, so in the extension it has size at most that of $\mu$. For any ground scale $\vec f$ on a support $D$, the row $j(\vec f)(\kappa)$ eventually exceeds **every** ground row on $D$, by elementarity and cofinality. The coordinates and old rows are fixed. Its range therefore cannot have a ground cover of size $<\mu$ by the preceding bounding argument. This excludes a transfer requiring that covering property at critical point $\kappa$. It does not exclude embeddings moving smaller cardinals or quotients adding such sequences. A proof via those embeddings would still have to pull back a single common independent $\kappa$-set for arbitrary graph names. A reflected independent set of smaller cardinality, or a separate set for each colour, does not do this.

## 6. The case split and the adjacent table

After the first-difference case we have $2^\omega<\mu$ by König. Power equality at $\mu$ already gives $N$. Put
$$
 L=\{n\ge1:\mathfrak d_{\aleph_n}=\aleph_{n+1}\}.
$$
Inside the remaining arithmetic region the exhaustive split for the Larson argument is as follows.

| Case | What follows |
|---|---|
| Some scale support contains both levels of infinitely many pairs starting in $L$ | $N$ by §1 |
| $L$ is infinite and no single scale support contains infinitely many such pairs | The support selection step is missing |
| $L$ is finite | Large $\mathfrak d$ holds eventually. The $\mathfrak b$ plus stick hypothesis or the [Cohen construction](blocks.md) can still supply local graphs where applicable |

A statement about infinitely many separately chosen supports has no force here, since finite modifications do not change scalehood. In particular large $\mathfrak d$ alone does not negate the hypotheses of Lambie-Hanson–Weinert. I have not established the consistency of every residual case.

**Why one cannot select a support inside every infinite set by quoting Shelah.** Suppose every infinite set of finite indices contained an infinite scale support. Take one scale per scale-bearing set. At each index $\alpha<\kappa$ take a coordinatewise supremum over all these scale rows wherever defined, ignoring finitely many levels at most $2^\omega$. Regularity above $2^\omega$ keeps the suprema legal. For any full row $g$, choose $\alpha$ above the at most $2^\omega$ thresholds for eventual strict domination on the individual supports. An infinite set of failures would contain a scale support, impossible. These suprema therefore give a full cofinal family of size $\kappa$.

In particular this hypothesis excludes $\operatorname{pp}(\mu)>\kappa$. For clarity, even in a definition using products of a countable sequence of regulars tending to $\mu$ only modulo an ultrafilter, first take the supremum of any requested values at repeated copies of each uncountable regular (adding one if needed). The full cofinal family then dominates modulo the ultrafilter, since boundedly many finite levels are negligible.

### A simultaneous dichotomy for overlapping blocks

Let $D$ be the tail of regular cardinals of finite aleph index above the continuum and let $\mathcal F$ be **any** family of nonempty finite subsets of $D$. A transversal $E\subseteq D$ meets every member of $\mathcal F$. Exactly one of the following holds, allowing an indexed family to have repetitions.

1. There are $\kappa$ rows of $\prod D$ such that every $\kappa$-sized set of indices projects cofinally on at least one $F\in\mathcal F$.
2. There is one transversal $E$ such that every family of at most $\kappa$ rows in $\prod E$ has a common eventual strict upper bound.

For incompatibility, take a proposed family in (1) and bound its restrictions to $E$ using (2). Choose $\kappa$ indices with the same finite set of exceptional coordinates and the same values there. This uses only $\mu$ possible finite records. All these rows are now pointwise bounded on $E$, so they miss a corner on every block.

Conversely, if (2) fails choose an unbounded family of length $\kappa$ on each transversal. At each index take the coordinatewise supremum of all those rows padded by zeros. There are at most $2^\omega$ transversals, less than every coordinate. As in §1 recursively build a strictly eventually increasing sequence of length $\kappa$ eventually above these suprema at their respective indices. This sequence is unbounded on every transversal.

If some $\kappa$-subfamily missed a strict corner on every block, fix the corresponding bounds. For each of its rows choose one failed coordinate on each block. There are only $2^\omega$ possible choices since the family of blocks is countable. Thin to $\kappa$ rows with the same choices. Their range of chosen coordinates is a transversal. At each such coordinate take the supremum of the countably many applicable bounds plus one, still below that regular. The thinned rows are bounded there, hence so is the entire sequence by eventual increase. This contradiction proves (1).

For the family of **all bad blocks**, (1) implies $N$ by pulling back one witnessing palette per block. Thus $P$ requires (2). In particular all finite blocks of $D\setminus E$ are good and every scale support meets $E$ only finitely, by restriction of its scale. This is a joint conclusion for all supports. It gives no sufficiency for $P$. On any infinite $E$, failure of the boundedness clause of (2) is equivalent to containing a scale support. Indeed if an unbounded family had no cofinal restriction to any infinite subset, choose on each such subset a row not eventually strictly exceeded by any member. Their padded coordinatewise supremum would bound every member eventually (otherwise use the infinite set of strict excesses), and adding one gives a strict bound. A cofinal restriction yields a scale as in §1. The reverse implication is immediate by padding.

There is a useful version after further forcing over the model in [chapter C](support.md). If a family of ground local tests still witnesses badness on its respective blocks, and $P$ holds, a common independent set for their pullbacks along the old full scale gives missed corners on all those blocks. The same choice argument provides **one** transversal and a row eventually dominating every old full-product row there. This extends the disjoint-pair test in [chapter D, §5](joins.md). The transversal may itself be new. It is a necessary cost of keeping the local tests while destroying their conclusion.

### A sharp restriction when the bounding number is large

Fix regular infinite $\theta$, $\lambda=\theta^+$. For a pool $U$ of size $\theta$ and a matrix of arbitrary sets $C_{\rho,j}$, $\rho<\lambda$, $j<\theta$, of size $<\theta$, consider
$$
 \exists (A_j\in[U]^\theta:j<\theta)\quad
 \forall\rho<\lambda\quad
 \forall^\infty j<\theta\quad C_{\rho,j}\cap A_j=\varnothing ,
$$
where the last quantifier means **all sufficiently large** $j$. This holds for every matrix and pool iff $\mathfrak b_\theta>\lambda$.

Indeed rank $U$ by a bijection from $\theta$ and take for each cell the supremum of successors of its ranks in $U$. Bound the $\lambda$ row functions eventually by one $g$. Take for $A_j$ the tail starting at $g(j)$. Conversely use initial rank segments of lengths $f_\rho(j)$ from an unbounded family of size at most $\lambda$, padding by repeats. The least ranks in the $A_j$ would eventually bound every row. This proves both directions. The positive avoidance argument also covers any fixed collection of at most $\theta$ pools of size $\theta$ at once by working in their union, since a terminal segment there omits fewer than $\theta$ points.

In the high-$\mathfrak b$ case a single cutoff works on a stationary set of $\rho$ by $\lambda$-completeness of the nonstationary ideal. Thus even a matrix chosen by unrestricted operations on the pair of indices cannot guarantee hitting a preassigned pool for all cofinal column sets and all sufficiently late source rows. Take just the columns beyond the cutoff. The same applies to the union of countably many matrices for uncountable $\theta$. It blocks the specific [chapter C](support.md) §2 uniform test using $\theta$ heights per column below one $\delta$. To see the limitation, extend each avoiding $A_j$ to a full column by adding heights above $\delta$. The proof fails on the chosen initial parts, but those added points could still receive edges, or a different $\delta$ could work.

With $\mathfrak b_\theta=\lambda$ the converse provides unbounded **initial segments** only. The triangle exclusion in [chapter C](support.md) instead removes the earlier blockers and asks to reach the next permitted rank $F(j,t_{\rho,j,\delta})$ at a row-dependent lower cutoff. My attempt to allocate disjoint ladder intervals to the different source columns at each target column prevents collisions on a single ladder. Two different ladders can use intersecting intervals. For instance the ordered column edges $0\to1,0\to2$ may target heights $2,1$ on one ladder, and $1\to2$ can target height $1$ on a second ladder, giving a triangle from height $3$. Tail separation for each fixed pair of ladders gives no simultaneous bound when new intermediate vertices enter at every stage. I found no coherent schedule that both separates them and hits arbitrary full columns.

At a gap with regular $\lambda\ge\theta^{++}$ the whole sparse version fails more directly. If for each vertex the number of earlier target heights per target column and test is at most $\theta$, then the earlier target heights over **all** columns, sources of a given height and tests together number at most $\theta$. Greedily colour heights with $\theta^+$ colours. A size-$\lambda$ colour class gives an independent rectangle for these strictly height-decreasing tests. Nonadjacent witnesses of this kind would need larger neighbourhoods.

## 7. A ZFC obstruction to marking club intervals

The following tests permit arbitrary pair data, with no unary-label or walk-rank restriction. Let $2^\omega<\kappa$ and let $S\subseteq\kappa$ be stationary, consisting of points of uncountable cofinality. It may be a stationary set of approachable points if available. Write $B_n(\beta)$ for the earlier neighbours of $\beta$ in graph $n$.

**Claim.** Fix an infinite $\chi<\mu$. Suppose every edge $\alpha<\beta$ with endpoints in $S$ in graph $n$ has
$$
 |(S\cap(b,\alpha))\setminus B_n(\beta)|\le\chi
 \quad\text{for some }b<\alpha ,
$$
apart from exceptions whose union over $n$ uses fewer than $\mu$ earlier endpoints at each $\beta$. Then the family cannot witness $N$. The hypothesis includes marking whole intervals from the left on $S$, with arbitrary choices of intervals by the source. It allows a bounded number of holes of any fixed infinite cardinal below $\mu$.

**Proof.** For $\alpha\in S$ record the profile
$$
 m_n(\alpha)=\min_{b<\alpha}|B_n(\alpha)\cap S\cap(b,\alpha)|.
$$
Only countably many cardinals are possible at each coordinate, since $|\alpha|\le\aleph_\omega$. Thus one profile $(m_n)$ occurs stationarily. The supremum of countably many witnessing cutoffs is regressive there. By Fodor, take a stationary $T$ with a common cutoff, discarding the initial segment through it. Thin further so exception counts are bounded by one $\chi'<\mu$, using the countable cofinal sequence in $\mu$.

For an edge $\alpha<\beta$ in $T$, triangle-freeness makes $B_n(\alpha)$ disjoint from $B_n(\beta)$. Every tail below $\alpha$ in $S$ therefore has at least $m_n$ holes in $B_n(\beta)$. Consequently every nonexceptional edge on $T$ must use a colour with $m_n\le\chi$. The union of these colours has at most $\chi$ earlier neighbours per vertex in $T$, by the common cutoff. Including exceptions the bound is $\max(\chi,\chi')<\mu$. Greedily colouring with its successor gives a common independent $\kappa$-set by regularity of $\kappa$.

In fact for arbitrary tests we may remove the low-profile colours and the specified exceptions by this same greedy step. On the remaining $\kappa$-set, **each** edge has more than $\chi$ holes in every such tail of $S$. This holds separately for each fixed $\chi$. Taking one set simultaneously for a cofinal sequence of $\chi$ would be unjustified. The statement restricts a club or approachability construction even if the club guessing succeeds perfectly. It leaves open markings with large, scale-dependent gaps. Approachability on a stationary set supplies no blanket assertion that arbitrary full sets contain a prescribed ladder.
