# C. Restricted tests and sparse scale supports

Throughout, $\mu=\aleph_\omega$, $\kappa=\mu^+$ and $\theta_k=\aleph_k$. Write $N$ for the existence of countably many simple triangle-free graphs on $\kappa$ whose union meets every set of size $\kappa$. A common independent set avoids edges of every graph. See the [main report](../REPORT.md) for the equivalence with the partition statement.

**Sparse supports (§§5–7).** Relative to GCH and an increasing $\omega$-sequence of measurables, one can have a scale support $D=\{\aleph_{2n+3}:n<\omega\}$ on which **every finite product** has a common cofinal independent subset for **every** countable triangle-free family. There is even one scale on $D$ defeating every countable family of triangle-free tests given on its rows by projections of closed sets with witnesses in $\mu^\omega$. The tests may overlap and may inspect all coordinates. In the very same extension $N$ holds, witnessed using adjacent pairs on a different support.

For a prescribed infinite set of finite indices, infinitely many adjacent pairs guarantee arbitrarily late bad blocks under GCH. For **each** pattern with only finitely many adjacent pairs, §5 gives a GCH extension in which the corresponding support has no bad block on a tail. This allows different extensions for different patterns.

**ZFC results.** Section 2 gives one recursive table for the short dominating family and Cohen cases. Section 3 rules out inversion graphs based on the five comparisons of a walk rank with the two column indices, allowing arbitrary column-pair gates. Section 4 handles all finite dimensions for countably many ordinal labels together with strong selectors, on finite alephs above the continuum.

These conclusions leave both the ZFC proof of $N$ and the consistency of its negation unresolved. In particular there is no model here with simultaneous independence on *all* late regulars below $\mu$. If one literally includes all regulars, the singleton $\aleph_1$ already fails by coding ordinals with distinct reals and using the first differing bit. The interesting quantifier is over tails.

## 1. The scale interface

For a finite nonempty set $F$ of infinite regulars, put $P_F=\prod_{\theta\in F}\theta$. Cofinality means meeting every strict upper corner, with one simultaneous lower bound per coordinate. Call $F$ bad if some countable triangle-free family has no common cofinal independent subset. A scale on $D$ is a strictly eventually increasing and eventually cofinal sequence of length $\kappa$ in $\prod D$, modulo finite. Shelah's scale theorem supplies some cofinal support below $\mu$ ([Rinot, Fact 2.2](https://grigorsarg.github.io/assets/pdf/AssafP.pdf)). No assumption about adjacent entries in this support will be made.

Recall [chapter B, §1](blocks.md). If there are arbitrarily late bad blocks in $D$, take successive disjoint ones and pull back all their tests to the scale indices. If a set of $\kappa$ indices avoids all edges, its projection on each block misses some upper corner. Glue those bounds and pad unused coordinates by zero. Every sufficiently late scale row eventually exceeds the resulting function, so it meets the corners of all sufficiently late blocks. This contradicts membership in the independent set.

Conversely, if every finite block of a tail is good, fix any disjoint list with its tests. Pick a cofinal common independent subset in each block on that tail. At most finitely many blocks touch the discarded coordinates, and there one may fix a single tuple per block. Build a scale by rounding each proposed row upwards into the prescribed subsets and using the fixed tuples on the exceptions. To produce the proposed row, dominate the next term of an existing scale and all actual earlier rounded rows. At a stage below $\kappa$ assign these at most $\mu$ functions distinct slots below $\mu$. At $\aleph_m$ for $m>0$ strictly exceed every value in slots below $\aleph_{m-1}$, using regularity. Each fixed slot eventually counts. This constructs a counter-scale for that fixed list. The argument does not assert necessity for a specially chosen single scale.

For $\theta<\lambda$ regular, cofinality in $\theta\times\lambda$ means that unboundedly many columns have $\lambda$ heights. Otherwise the remaining short fibres together have a bound in $\lambda$. Equivalently the lexicographic order type is $\lambda\cdot\theta$. **Testing only rectangles loses information.** Partition $\lambda$ into $\theta$ disjoint sets $B_i$ of size $\lambda$. In any bad family isolate every point of $S=\bigcup_i\{i\}\times B_i$. The new family has the cofinal independent set $S$. Yet it still hits every rectangle $I\times B$ of full sizes, since $|B\setminus B_i|=\lambda$ except for at most one $i$, and the complement of $S$ in the rectangle is therefore cofinal. Section 2 supplies starting examples under GCH. Thus even a rectangle-hitting theorem with a fixed set of graphs needs an additional argument.

## 2. A common table for two conditional constructions

Let $\theta$ be infinite regular and $\lambda=\theta^+$. The result from $\mathfrak d_\theta=\lambda$ is due to [Larson](https://doi.org/10.1007/978-94-015-8988-8_8). Compare [Lambie-Hanson and Weinert, §4, especially (3)](https://arxiv.org/pdf/1701.05791#page=12), who use $\mathfrak b_\theta=\bullet(\theta)=\lambda$. I use their earlier-neighbour exclusion, replacing the operation on a stick set by an interval in a local enumeration. The Cohen case gives another derivation of the local conclusion of [chapter B, §2](blocks.md). No priority claim is intended.

Fix bijections $g_\delta:\theta\to\delta$ for $\theta\le\delta<\lambda$. Supply response functions $f_\rho:\theta^2\to\theta$. Build sets $C_{\rho,j}\subseteq\rho$ of cardinality $<\theta$ in lexicographic order $(\rho,j)$. Start with empty sets for $\rho<\theta$. At later stages let
$$
 B_{\rho,j}=\bigcup\{C_{\xi,j}:\xi\in\bigcup_{h<j}C_{\rho,h}\}.
$$
For each $\delta\ge\theta$ in $g_\rho[j]$ let
$$
 t_{\rho,j,\delta}=\sup\{s+1:g_\delta(s)\in B_{\rho,j}\}.
$$
Put in $C_{\rho,j}$ the union, over those $\delta$, of
$$
 \{g_\delta(s):t_{\rho,j,\delta}\le s\le f_\rho(j,t_{\rho,j,\delta})\}.
$$
All bounds are legal by regularity. Join $(i,\rho)$ to $(j,\xi)$ if $i<j$ and $\xi\in C_{\rho,j}$. A triangle with columns $i<h<j$ would require an intermediate height $\xi\in C_{\rho,h}$ and a bottom height in $C_{\xi,j}\cap C_{\rho,j}$, impossible by construction.

Suppose $A$ is cofinal, with full columns $J$ and $i=\min J$. Take one $\delta\in[\theta,\lambda)$ containing $\theta$ heights from each $A_j$ for $j\in J$, by bounding $\theta$ chosen points per column. Form
$$
 F(j,t)=\min\{s\ge t:g_\delta(s)\in A_j\}
$$
on $J\times\theta$ and set it to zero elsewhere. The minimum exists as the relevant rank set has size $\theta$. It suffices that for some $\rho\in A_i$ above $\delta$ and $j\in J$ above $i,g_\rho^{-1}(\delta)$, the response at $t=t_{\rho,j,\delta}$ be at least $F(j,t)$.

* **Short dominating family.** If $\mathfrak d_\theta=\lambda$, take a $\le^*$-increasing dominating sequence on $\theta^2$, with exceptional sets of size $<\theta$. Use a bijection with $\theta$ and the ordinary diagonal bound on any $\le\theta$ predecessors, bounding the first $\eta$ functions at argument $\eta$. For all sufficiently large $\rho$, the exception set for $F$ projects onto a bounded set of columns. Take any higher $j\in J$. In particular $2^\theta=\lambda$ suffices.
* **Cohen responses.** In a ground with $\theta^{<\theta}=\theta$, use $\lambda$ independent rows $u_\rho:\theta\to\theta$ of Cohen forcing with conditions of size $<\theta$. Put $f_\rho(j,t)=u_\rho(j)$. This forcing is equivalent to adding binary Cohen subsets. For one row use the dense binary strings ending at a completed code, concatenating blocks $0^\eta 1$ for each entry $\eta<\theta$, allowing limit concatenations. Both sides have dense domains of initial strings, and one can always complete a last unfinished block. Use $<\theta$ support across rows.

  By the $\lambda$-cc from the generalized Δ-system lemma, names for $J,F$ use at most $\theta$ rows in total (take maximal deciding antichains at each argument). In the extension the set of these reserved row indices is bounded. For **every** $\rho>\delta$ outside that support, factor off its one row. All earlier $C_{\xi,j}$, $\xi<\rho$, are in the other-factor extension, as are $J,F$. Below any condition on the free row choose $j\in J$ above its domain and the two required bounds. Fill the missing earlier entries with zeros. This determines all $C_{\rho,h}$ for $h<j$, hence $t$. Extend at $j$ by $F(j,t)$. This extension is a ground condition even in the factorization, since zero-filling depends only on the old condition and $j$, followed by one ordinal assignment. Density gives the desired response simultaneously for all such $\rho$. Now choose one in $A_i$. No independence between $A_i$ and its own row has been assumed. The argument also permits other factors if the combined forcing has the indicated chain condition, preserves the cardinals and factors as above.

In [chapter B’s](blocks.md) full-support model the stick hypothesis in the second cited theorem actually **fails** at these levels. For $\theta=\aleph_m$ and $\lambda=\theta^+$, any proposed $\lambda$-family of $\theta$-subsets of $\lambda$ is named using at most $\kappa$ addresses in the $\theta$ factor by the full product's $\kappa^+$-cc (chapter B, §3, from GCH and supports of size $\le\mu$). Reserve $\lambda$ fresh binary addresses there and factor them off. Their generic one-set is unbounded in $\lambda$ by density. Each listed set is already in the other-factor extension and contains an address outside any condition's domain, so a zero can be forced in it. Thus the family fails stick. For the response construction itself, as in chapter B one works after forcing with the tail above $\theta$, leaving a finite initial product with the $\lambda$-cc. The conclusion about stick used the full product chain condition only to locate fresh addresses.

The missing ZFC step is a response to $F$ at an argument $t$ which depends on the earlier choices in the same row. Ordinary unboundedness against a single fixed function of the column does not by itself justify that inference. The table also uses $|\rho|\le\theta$ essentially.

## 3. Five comparisons with the walk rank

**Claim in ZFC.** Let $\theta$ be a finite aleph above $2^\omega$, $\lambda=\theta^+$. For each of countably many graphs choose its own $C$-sequence on $\lambda$, with clubs of order type at most $\theta$ and $C_{\xi+1}=\{\xi\}$. At a pair $(i,\gamma),(j,\beta)$ require $i<j$ and $\beta<\gamma$. For each $(i,j)$ independently allow any subset of the five cases
$$
 d<i,\quad d=i,\quad i<d<j,\quad d=j,\quad d>j,\qquad d=\rho_1(\beta,\gamma).
$$
Assume the edge rule is exactly this test, symmetrized. If each graph is triangle-free, they have a common cofinal independent set.

**Two elementary facts.** First, any countable triangle-free family on $\theta=\nu^+>2^\omega$ as above has a common independent set of size $\theta$. Here $\nu^\omega=\nu$, by induction through the finite alephs starting at the continuum, since countable sequences into a larger regular cardinal are bounded. For completeness use the countable-anchor argument (compare [Svyable PR 57](https://github.com/Svyable/erdos-1168/pull/57)). Assume failure. Close a set for $\omega_1$ stages under adjoining a maximal common independent set in each region specified by countably many constraints of adjacency to existing vertices in specified graphs. Include the empty list. Size remains $\le\nu$. An outside vertex chooses one anchor inside per graph where it has a neighbour inside. This list was processed. Maximality supplies an edge from the outside vertex to a member of that independent set. Both share the anchor of that colour, a contradiction.

Second, walk from $\gamma$ to $\beta$ by repeatedly replacing $v>\beta$ by $\min(C_v\setminus\beta)$, the least entry at least $\beta$. The finite sequence of indices $\operatorname{otp}(C_v\cap\beta)$ determines the walk and its endpoint given $\gamma$. Its maximum is $d(\beta,\gamma)<\theta$. Thus for fixed $\gamma$ and $i<\theta$ fewer than $\theta$ targets have $d\le i$, by counting finite words. If $\beta$ has cofinality $\theta$, each $C_v\cap\beta$ on the walk is bounded in $\beta$ (its order type is $<\theta$). Pick a cutoff $b<\beta$ strictly above all those entries. For $b\le\alpha<\beta$ the walk to $\alpha$ factors at $\beta$ with the same initial indices. Consequently
$$
 d(\alpha,\gamma)=\max(d(\beta,\gamma),d(\alpha,\beta)).
$$
In particular for **all sufficiently large** $k<\theta$, taking $\alpha=C_\beta[k]$ gives $d(\alpha,\gamma)=d(\alpha,\beta)=k$. Here $C_\beta$ has order type $\theta$.

**Proof of the claim.** Split each graph into five subgraphs. Work with $E=\{\beta<\lambda:\operatorname{cf}\beta=\theta\}$. For a fixed walk let $R$ be the set of ranks attained at pairs from $E$. This is unbounded, by choosing $\gamma\in E$ with $\theta$ members of $E$ below it and using the finite-word bound. For each rank $r\in R$ fix such a witnessing pair in $E$ and a threshold $K(r)$ beyond which the equal-rank construction in the last paragraph works. For each $i<\theta$ choose $r(i)\in R$ above $i$.

Choose $\theta$ increasing columns so that every later $j$ exceeds $r(i),K(r(i))$ and, if defined, $K(i)$ for every earlier $i$, simultaneously for all the walks. Each stage has $<\theta$ requirements. On these columns form separate graphs of allowed column pairs for each of the last three cases. For the equality case $d=j$, retain only pairs with $j\in R$. This retains every possible edge on heights in $E$.

Each of the three column graphs is triangle-free. Indeed if $i<j<k$ formed a triangle, use the fixed pair $\beta<\gamma$ witnessing the following rank and then the indicated lower point.

| Case | Rank at $(\beta,\gamma)$ | Lower height $\alpha$ |
|---|---|---|
| $i<d<j$ | $r(i)$ | $C_\beta[r(j)]$ |
| $d=j$ | $j$ | $C_\beta[k]$ |
| $d>j$ | any $r\in R$ above $j$ | $C_\beta[l]$ for $l>k,K(r),r$ |

In each case this gives a triangle at $(i,\gamma),(j,\beta),(k,\alpha)$ in the original graph. The last height need not lie in $E$ because triangle-freeness holds on the original domain. The first row uses $j<r(j)<k$ and $r(j)>K(r(i))$. The second uses $k>K(j)$.

Apply the first elementary fact to these countably many column graphs and keep $\theta$ columns. On each retained column $i$, for each $\gamma\in E$ the union of possible earlier target heights in the first two cases has size $<\theta$, even over every $j$ and every walk. Its strict bound below $\gamma$ presses down to a constant on a stationary subset of $E$. Bound all the column constants together below $\lambda$ and discard heights up to that bound. The remaining sets in each column still have size $\lambda$ and their union is common independent. This proves the claim.

**Two variants.**

* Suppose every edge from $(i,\gamma)$ to $(j,\beta)$ on $E$ requires that for every $\delta\in[b_{i,j,n}(\beta),\beta)$ one of fewer than $\theta$ finite walks from the source to $\delta$ contains $\beta$. Here $n$ indexes tests, $b_{i,j,n}(\beta)<\beta$, $i<j$, and the list of walks for a fixed source and $\delta$ is shared across target columns. Take the supremum of cutoffs over $i<j$ and $n$ at each $(j,\beta)$, press down per $j$, and bound the resulting constants by a common $\delta<\lambda$. Restrict to those stationary sets above $\delta$. Now each source has fewer than $\theta$ target heights on these walks. Press down again at the sources as above. This handles a uniform way of enforcing length additivity. It permits arbitrary deletions.
* If the earlier target heights at $\gamma$, pooled over all columns and graphs, are covered by countably many sets each of order type at most $\theta$, work on heights of cofinality $\omega_1<\theta$. The sets of type exactly $\theta$ are bounded there, so their joint bound presses down. Above that bound on the stationary set each height has $<\theta$ earlier target heights. Greedily colour heights with $\theta$ colours, giving an independent rectangle from a colour of size $\lambda$. This includes direct edges using countably many $C$-sequences. Both variants assume edges between unequal heights only.

The five-comparison theorem requires all pairs passing the stated test to be edges. It need not survive further pair-dependent pruning of a triangle-containing test. A general oscillation function, exact length test or recursive selection of neighbours remains outside this result.

## 4. Countable ordinal labels and strong selectors in every finite dimension

**ZFC claim.** Let $F$ consist of distinct finite alephs above the continuum. Give each vertex $x\in P_F$ any countable list of ordinals $L(x)$. Allow a countable family of graphs whose edges are determined by the joint order type (including equality, with positions named) of $L(x),L(y)$. If triangle-free, they have a common cofinal independent subset. Thus arbitrary unary re-encodings before a shift, interleaving, Specker-type or parity comparison cannot suffice. Arbitrary joint-type predicates are allowed, with no definability requirement. Pool all lists and include the actual coordinates.

There is a simultaneous selector extension. At each coordinate $\lambda$ allow additionally a pair colour $d_\lambda$ on unequal heights, with a special fixed symbol at equality. Allow either of the following uses.

1. Every fibre meets every ordered rectangle, meaning for unbounded $A,B\subseteq\lambda$ there are $a\in A,b\in B$, $a<b$, of that colour. The rule may use this selector arbitrarily.
2. Every strict upper tail of the ordinal colours meets every ordered rectangle. Require the rule to be upward closed in this selector when all other inputs are fixed. Use a limit ordinal as palette.

These hypotheses follow respectively from the corresponding constant-colour or large-colour rectangle principles on disjoint **two-element** blocks. Build $\lambda$ separated blocks each with one point from each set and use two blocks. For the second case $U(\lambda,2,\theta,3)$ suffices ([Lambie-Hanson and Rinot, Definition 1.1](https://arxiv.org/pdf/2106.10730#page=1)). The tail condition also follows directly for $\rho_1$ at $\theta^+$ by the small-fibre argument. No exact-fibre assertion for a general $U$ witness is needed.

**Proof.** Induct on the number of coordinates, starting with the empty product, a singleton. Let $\lambda=\nu^+$ be the top cardinal, $p$ a lower prefix. There are $<\lambda$ prefixes. We first select a cofinal set of heights for each prefix so that the joint label type for two selected rows of different heights depends only on countable ordinal data on their prefixes and on which height came first.

Take an elementary submodel $M$ of a sufficiently large $H(\chi)$ containing the label map, the cardinals and all prefixes, with $|M|=\nu$, $\nu\subseteq M$, closed under countable sequences. This follows by an $\omega_1$-long hull construction using $\nu^\omega=\nu$. Then $M\cap\lambda$ is an initial segment (each member ordinal below $\lambda$ can be enumerated in $M$ by $\nu$). Use $\gamma^*=\sup(M\cap\lambda)<\lambda$ as a sample height. For the sample row at $p$ mark each label in $M$ as constant with that value. Mark each other label $x$ as moving with cut $t=\min\{y\in M\cap\mathrm{Ord}:x<y\}$. A common ordinal bound in $M$ exists from the label map. The cut is a limit, with no member of $M$ between $x$ and $t$. Record these ordinal keys, flags and the internal order type. These countable data belong to $M$ by closure, coding comparison bits by naturals.

For any height threshold below $\lambda$ and any countable list of lower bounds strictly below the respective moving cuts, one can realize the recorded internal type at a higher height with constant labels unchanged and moving labels above their bounds and strictly below their cuts. Indeed for parameters in $M$ the sample itself witnesses this in $H(\chi)$, hence $M$ satisfies the universal assertion. Elementarity gives the assertion for arbitrary bounds. This is important because later bounds need not belong to $M$.

In $\lambda$ rounds visit every prefix once per round and take globally increasing heights. Fewer than $\lambda$ choices precede each visit. For a moving cut $t$, each of those choices must be surpassed at the same cut, and so must every recorded key strictly below $t$ across all prefixes. To see the required supremum is below $t$, observe that $\operatorname{cf}(t)\ge\lambda$. Otherwise a cofinal sequence in $M$ of length $<\lambda$ would have all its entries in $M$ and would pass $x$. Thus these are legitimate bounds. Different keys now compare in key order. At a common key the moving values precede constants, and across rows the moving values are strictly ordered by time of visit. This proves the selection claim. Flags and comparison bits can themselves be read from a joint ordinal type by including fixed $0,1$ markers.

For a fixed graph give an arc $p\to q$ when an edge from an earlier selected height at $p$ to a later one at $q$ is allowed for **some** top selector value, using the fixed lower selectors. Without a selector use the determined type alone. For any required arc its admissible top pairs meet every ordered rectangle in the two height sets. This permits realizing any finite ordered pattern of required arcs, even on repeated prefixes. Indeed for any target cofinal set all but boundedly many first heights have cofinally many admissible successors in it. Otherwise interleave bad first heights with target heights, each new target beyond the bounds from all earlier bad heights, contradicting the rectangle property. Pick the next height good for the finitely many remaining requirements and shrink their target sets.

A loop or a transitive triple of arcs would therefore realize an actual triangle. Split the arcs according to increasing or decreasing prefix order in a fixed well-order, and symmetrize each part. Each resulting graph is triangle-free by sorting a proposed triangle. The well-order rank is another unary label. The resulting predicates depend only on the countable prefix data and lower selectors, retaining upward closure where required because the top value has been existentially eliminated. Apply induction, then take all the selected heights over the resulting cofinal prefix set. These are globally distinct heights and each chosen column is full, proving the claim.

This argument allows neither an arbitrary lookup with the other vertex as index nor a selector-dependent family of uncountably many label maps. For example, the formula in [Lambie-Hanson and Weinert (3)](https://arxiv.org/pdf/1701.05791#page=12) uses the entry indexed by the **other** column in a table of length $\theta$. Section 2 has the same feature.

## 5. A model with positive finite products on a cofinal support

For background on elementary embeddings and forcing see [Cummings, *Iterated forcing and elementary embeddings*](https://doi.org/10.1007/978-1-4020-5764-9_13). The mechanism comes from [Shelah–Stanley, Sh:258, §§5.1–5.6](https://shelah.logic.at/files/95472/258.pdf#page=28). In particular their Theorems 2 and 4 distinguish opposite consistency results at $\omega_3\cdot\omega_1$ under GCH for a single graph. A gap or even $\lambda>2^\theta$ alone cannot guarantee either sign. I use simultaneous normal ideals to handle all finite subproducts of one sequence and then projections of closed sets. For the collapse background compare [Jakob–Poveda, Definition 3.1, Remark 3.3 and Lemma 3.4](https://alejandropovedaruzafa.com/wp-content/uploads/2025/08/ShelahsApproachabilitywebsite.pdf#page=10). Here are the details needed in this application.

### The local hypothesis

Let $\lambda_n$ be regular successors increasing to $\mu$ and $\tau_n$ regular with
$$
 2^\omega<\tau_0<\lambda_0,\qquad
 \max(2^\omega,\lambda_{n-1})<\tau_n<\lambda_n\quad(n>0).
$$
At $\lambda_n$ require a normal $\lambda_n$-complete proper ideal $I_n$ containing the bounded sets. Positive means outside the ideal. Use a collection of conditions, each carrying a positive set, with the following properties.

* There is a starting condition with set $\lambda_n$. Extension shrinks the set by actual inclusion.
* Any positive subset of the current set contains the set of an extending condition.
* Descending chains of length $<\tau_n$ have lower bounds.

We allow different conditions with the same set. All arguments below use only these properties. In particular intersections at intermediate stages can be refined further.

### Realizing the hypothesis

Start with GCH and increasing measurable cardinals $\lambda_n$, and put $\mu=\sup_n\lambda_n$. Use a full-support **iteration** of length $\omega$. At stage $0$ set $\tau_0=\aleph_2$, and at stage $n>0$ put $\tau_n=\lambda_{n-1}^+$ in the current universe. Force there with $\operatorname{Coll}(\tau_n,{<}\lambda_n)$, the Lévy collapse with conditions of size $<\tau_n$. Use the presentation with entries $(\xi,\eta)$ for $\tau_n\le\xi<\lambda_n$, $\eta<\tau_n$, and values below $\xi$.

At each stage the earlier finite iteration has a dense presentation of size $<\lambda_n$ by inaccessibility. It preserves measurability by the usual small-forcing lift of the ground ultrapower (code the earlier forcing below the critical point, so the same generic works). The collapse is $<\tau_n$-closed by unions, $\lambda_n$-cc by the generalized Δ-system lemma at the inaccessible, and makes $\lambda_n=\tau_n^+$. In particular the finite iteration through this stage has a dense presentation of size at most $\lambda_n$ and is $\lambda_n$-cc. For the size bound use names for ordinals below $\lambda_n$ specified by antichains of the earlier forcing, of size $<\lambda_n$, after enumerating collapse conditions by $\lambda_n$. The $\lambda_n$-cc follows by the two-step chain condition. The remaining iteration is $<\lambda_n^+$-closed by choosing lower bounds by recursion on the coordinates, so it adds no subsets of $\lambda_n$. Hence $\lambda_n=\aleph_{2n+3}$ in the final model. CH holds.

Here is a direct proof of the local hypothesis just after the collapse. In the pre-stage universe take the normal ultrapower $j:V\to M$ at $\lambda=\lambda_n$ and write $P=\operatorname{Coll}(\tau,{<}\lambda)$ for $\tau=\tau_n$. For $H$ generic over $P$, factor $j(P)=P\times Q$ at $\lambda$. The tail $Q$ is computed in $M$. The factorization uses closure of $M$ under sequences of length below $\lambda$. The poset $Q$ is still $<\tau$-closed in $V[H]$, since the initial forcing adds no such sequences. A $Q$-generic $K$ over $V[H]$ lifts $j$ to $j^*:V[H]\to M[H,K]$ because $j$ fixes each condition in $H$. For $A\subseteq\lambda$ write
$$
 b_A=\|\lambda\in j^*(A)\|_{\mathrm{RO}(Q)} .
$$
This construction on subsets is a set in $V[H]$, using ground names for subsets and their ultrapower images. The zero sets form the required ideal. The critical point gives completeness, and for a diagonal union, membership at $\lambda$ in its image is witnessed by some index $<\lambda$, giving normality. Bounded sets have value zero.

Each $q\in Q$ has a representative $q=j(\langle p_\alpha:\alpha<\lambda\rangle)(\lambda)$ with $p_\alpha\in P$, by normality, viewing $q$ as a condition with trivial initial component. Then $X_q=\{\alpha:p_\alpha\in H\}$ has Boolean value $b_{X_q}=[q]$ since the lifted membership test is exactly $q\in K$. Use conditions $(A,q)$ with $b_A=[q]$, ordered by actual inclusion and extension of $q$. Given positive $B\subseteq A$, choose $q'\le q$ with $[q']\le b_B$ and replace $B$ by $B\cap X_{q'}$. At a short limit choose a common lower bound $r$ in $Q$ and intersect all the sets with $X_r$. This has value $[r]$ by completeness of the membership calculation for sequences shorter than $\lambda$. The top pair is $(\lambda,1_Q)$. Subsequent forcing adds neither subsets of $\lambda$ nor short sequences of old conditions, so the same hypothesis holds at every level together.

For clarity about cardinal arithmetic, $\mu$ remains a cardinal as a limit of the preserved $\lambda_n$. Its ground successor remains regular. A putative smaller cofinality would be below the singular $\mu$, hence bounded by some $\lambda_n$. The tail adds no such sequences and the finite initial iteration has size at most $\lambda_n$, which is too small to change that cofinality. Each $2^{\lambda_n}=\lambda_n^+$ by counting names through the finite initial stage ($2^{\lambda_n}$ names suffice by ground GCH and the size bound), with no new subsets later. The whole iteration adds no countable ordinal sequences. Ground GCH and König's theorem give $\mu^\omega=\mu^+$ in the ground, hence also in the extension. Coding subsets of $\mu$ by their restrictions to the $\lambda_n$ now gives $2^\mu=\mu^+$. In particular a $\kappa$-scale exists on $D=\{\lambda_n:n<\omega\}$ by listing all rows and using §1. The full sequence of finite alephs above $\omega$ also carries a scale, and at each adjacent pair $\lambda_n,\lambda_n^+$, §2 gives a bad pair. Pulling back gives $N$ here.

### Prescribing the support

Fix in the ground model an infinite $E\subseteq\omega$. If infinitely many $e,e+1$ belong to $E$, then under GCH the corresponding support carries a scale and has arbitrarily late bad pairs by §2. Otherwise delete finitely many entries and enumerate the rest as $e_0<e_1<\cdots$ with $e_0\ge3$ and $e_{n+1}\ge e_n+2$. Use $\tau_n=\aleph_{e_n-1}$ in the intermediate universe at each collapse instead. These are regular, strictly above the preceding $\lambda_{n-1}$ when present and above the continuum. All the preceding arguments work, and $\lambda_n=\aleph_{e_n}$ in the final model. Adding back finitely many omitted coordinates does not affect scale existence or the assertion about a tail.

In fact GCH persists throughout the final cardinal sequence. The iteration through each finite stage has a dense presentation of size $\lambda_n$ and the $\lambda_n$-cc. There are at most $\lambda_n$ nice names for subsets of $\tau_n$ since $\lambda_n^{<\lambda_n}=\lambda_n$ in the ground. This gives GCH at $\tau_n$ after the collapse. GCH at $\lambda_n$ was checked above, and in any gap below $\tau_n$ and above the previous $\lambda_{n-1}$ the earlier forcing has size at most $\lambda_{n-1}$ and the new collapse is $<\tau_n$-closed. At $\mu$ use the preceding countable coding argument. Finally the full iteration has a presentation of size at most $\mu^\omega=\kappa$ in the ground. Use fixed names enumerating the stage forcings and replace each coordinate name by a name for an index given by a maximal antichain of the finite prefix, filling outside the current prefix condition arbitrarily. This replacement can be done recursively without strengthening any earlier coordinate, since the replacement is forced equivalent there. There are at most $\lambda_n$ choices of index name at stage $n$ using a fixed dense presentation of the prefix. Thus above $\mu$, cardinal preservation follows from preservation of $\kappa$ and the $\kappa^+$-cc, and the same size bound gives GCH by counting names.

### Two uses of normality

For a fixed level abbreviate $I_n$ to $I$, $\lambda_n$ to $\lambda$.

1. Any triangle-free graph on a positive set has a positive independent subset. A positive neighbourhood works. Otherwise remove the diagonal union of the null neighbourhoods, leaving a positive independent set since any later endpoint of an edge lies in that union. Refining to a condition after each step and taking lower bounds gives simultaneous independence for any family of size $<\tau_n$.
2. Suppose a directed relation from positive $A$ to positive $B$ meets every ordered rectangle of positive subsets, in the order $a<b$. For any positive $B'\subseteq B$, all but an $I$-null set of $a\in A$ have a positive set of later neighbours in $B'$. Otherwise take a positive set of exceptions and delete from $B'$ the diagonal union of their null later-neighbour sets. This gives a forbidden empty ordered rectangle. Thus a transitive triple of such requirements on three positive sets has a simultaneous realization. Choose the first point good for both later sets, restrict both to its later neighbours, then realize the last requirement there. The same proof works in any prescribed order of the three sets.

Two positive sets can always be shrunk to disjoint positive subsets. If their intersection is positive split it into two positive pieces. A positive atom would give a uniform $\lambda$-complete ultrafilter on a successor cardinal $\lambda=\tau^+$. Coding $\lambda$ by distinct subsets of $\tau$ and deciding the $\tau$ membership bits in that ultrafilter would concentrate it on at most one element, impossible.

### The finite product argument on its own

Induct on $|F|$ for finite nonempty $F\subseteq D$. The singleton case is item 1. At the top level $\lambda_n$ there are $<\tau_n$ lower prefixes. Keep a positive set of heights carried by a condition per prefix. Make these sets pairwise disjoint by processing all pairs, then remove all vertical edges by item 1. For each graph and ordered pair of distinct prefixes $p,q$, if positive subsets of the current two cells can avoid all edges with the $p$ height earlier than the $q$ height, shrink to conditions inside those subsets. In total there are $<\tau_n$ steps, including all countable colours, so lower bounds exist. In the final cells each surviving directed relation meets every corresponding positive rectangle. Otherwise the earlier step would have removed it.

Item 2 forbids a transitive triple of surviving arcs in any graph. Split into two triangle-free graphs by the order of the prefixes just as in §4. Apply induction to this countable family and take all final heights over the resulting cofinal set of prefixes. This proves common cofinal independence in every finite dimension, including two, three and four. At an adjacent pair this proof would require processing $\theta$ conditions below the top $\theta^+$, whereas the corresponding collapse provides closure only for lengths $<\theta$.

## 6. Projection tests on the infinite product

Let $X=\prod_{n<\omega}\lambda_n$, with each factor discrete, and use §5's local hypothesis. Let a test be a symmetric irreflexive relation
$$
  x\,G\,y\quad\Longleftrightarrow\quad
  (\exists w\in\mu^\omega)\ (x,y,w)\in H
$$
for a closed set $H\subseteq X^2\times\mu^\omega$, again using discrete factors.

**Claim.** For countably many triangle-free tests there is a tree of finite prefixes with a positive successor set at every node, all of whose branches are common independent. The tree can be required to lie in any prescribed pointwise upper corner.

A tree in the proof is rooted, includes every initial segment up to its root, and has as successors above and at the root exactly the sets carried by chosen conditions at the respective levels. A refinement can delete nodes and must strengthen the conditions at retained nodes. For a subtree rooted at a prefix $s$ of length $n$, any decreasing chain of length $<\tau_n$ of such refinements keeping $s$ has a common refinement. At each node present throughout take a lower bound of its successor conditions and keep just the successors in that bound, working from $s$ down the levels. Each retained successor was present throughout. The same holds for a forest of such subtrees with roots fixed. This is the only closure used below.

Start with positive successor sets above the prescribed bounds. First make the successor sets of distinct nodes at the same depth disjoint. At depth $n$ there are at most $\lambda_{n-1}$ nodes for $n>0$, so §5's disjoint refinement works pair by pair. Process depths in increasing order. Branches after their first difference now have strict comparisons forever. Subsequent refinements preserve this.

**Deciding whether a pair can be avoided.** At depth $n\ge1$ process all choices of

* a graph with closed code $H$ and two ordered distinct prefixes $s,t$ of length $n$ in the tree,
* a sign sequence $\sigma\in\{<,>\}^\omega$ prescribing comparisons of the first branch to the second at coordinates $l\ge n$,
* a bound $b\in\omega^\omega$ requiring $w(k)<\lambda_{b(k)}$ for every $k$, and a witness prefix $p$ of length at most $n$ satisfying those bounds and $b(k)<n$ on its domain.

The requirement is that there be two branches extending $s,t$ and a witness extending $p$, satisfying the comparisons, bound and closed code. If refinements of the two rooted subtrees can destroy this requirement, make such refinements. Otherwise leave them. The number of choices is at most $\max(\lambda_{n-1},2^\omega)<\tau_n$ because the witness prefix uses only smaller levels. Keep all nodes through depth $n$ fixed at this stage and refine the forest above them, using the closure just proved. Process all depths in increasing order. Every node's successors eventually stabilize (stage $n$ is the last that can change successors at a surviving node of depth $n$). Thus the final tree $T$ carries conditions. Any requirement realized in $T$ is realized in **every further refinement of the two rooted subtrees in $T$**. A refinement killing it would have been possible at its own step, by transitivity.

**Lifting triangles.** Fix $H,b,\sigma,n$ and three distinct nodes of length $n$ in an ordered list. Suppose that for each of the three ordered pairs the requirement is realized in $T$, possibly with three different admissible witness prefixes. For a pair of parents consider the relation on their successor sets saying that the children admit such realizing branches through them. This includes the prescribed comparison at coordinate $n$. It meets every ordered rectangle of positive subsets in the specified direction. Indeed any two such subsets support refinements by §5's hypothesis, and the requirement survives them. When the sign is $>$ reverse the order of the three parents for this one step, retaining the original order of arguments in $H$. Item 2 of §5 gives three children realizing all three pair requirements at once, with separate branch pairs and witnesses allowed.

For each pair keep the witness through the longest admissible next length
$$
 m(n+1)=\max\{r\le n+1:\forall k<r,\ b(k)<n+1\}.
$$
It extends the old prefix. Thus the same hypothesis holds on the three children with the same $H,b,\sigma$ and extended witness prefixes, since the sign requirements at the next stage concern the remaining tail. Repeat. Each $m(l)$ tends to infinity as $l$ increases. We obtain three branches and three witnesses. Every finite neighbourhood of each resulting triple of two branches and its witness meets $H$, so by closedness all three edges hold. This contradicts triangle-freeness.

**Deleting the remaining pairs.** At each parent of depth $l$ in $T$ and for each $H,b,\sigma$, put a graph on its successors. For two increasing children use the requirement at depth $l+1$ with empty witness prefix, first branch through the smaller child. It is triangle-free by the lifting argument with the children in increasing order. There are at most $2^\omega<\tau_l$ graphs per parent, so item 1 of §5 gives a common positive independent successor set. Do this at all retained nodes. Any actual edge between remaining branches, oriented by increasing first difference, would have a witness bounded by some $b$ since $\sup D=\mu$. Its strict comparisons after splitting supply $\sigma$. It would therefore be a deleted sibling edge in $T$. This proves the claim.

The delayed witness prefixes matter. Enumerating all of $\mu^\omega$ at an early stage would exceed the available closure. Countability of the palette alone would not fix that problem.

## 7. A single scale defeating all such relative tests

Assume in addition $2^\mu=\kappa$, as in §5. There are at most $\kappa$ countable sequences of closed codes, since the space of triples has a basis of size $\mu$. Enumerate all sequences, each $\kappa$ times, and list all functions in $X$. I construct one scale $S$ such that whenever a coded family restricts to triangle-free graphs on $S$, some $\kappa$-sized subset of $S$ is common independent.

For each code first symmetrize by union with its transpose and restrict to pairs comparable by strict eventual domination in one direction. This keeps a projection of a closed set. A discrete initial tag on the witness records the transpose choice, direction and cutoff, and all the inequalities from that cutoff onward are closed conditions. On a strictly increasing scale the operation preserves any simple undirected test.

At a stage below $\kappa$ use the slot construction of §1 to obtain a function $g$ eventually strictly above all earlier rows and the next function on the list. On the first visit to a sequence of codes inspect the corner $x(n)>g(n)$ for every $n$.

* If any modified graph has a triangle there, append its three vertices in strict eventual order. They are pairwise comparable and distinct, so the order exists. Mark this sequence disqualified and use arbitrary rows above the current bound on later visits.
* Otherwise apply §6 in that corner and save the resulting tree. On this visit and each subsequent visit to that sequence choose a branch of the saved tree pointwise above the **current** bound. This is possible by unbounded branching.

There are $\kappa$ rows after concatenating the finite nonempty stages. They are strictly eventually increasing and cofinal. A family that is triangle-free on this scale could never have been disqualified. Its saved tree supplied $\kappa$ common independent scale rows. This proves the assertion even with triangle-freeness required only on the final scale.

For example, take any countable list of finite blocks with arbitrary overlaps and arbitrary graphs on each product. The associated cylinder tests are clopen. Even countable Boolean combinations of these are covered, since countable unions and intersections of closed projections can be coded by tagging or interleaving witnesses, and one can induct on formulas coding both them and their complements. For open subsets of the product one may also code a witnessing basic cylinder by a single ordinal below $\mu$.

This construction does not represent every graph on the scale. In the model of §5 there are $2^\kappa$ graphs on $S$ and at most $\kappa$ codes. Indeed the adjacent-pair argument there explicitly implies that some triangle-free family on the indices cannot have these representations on $S$. Positivity for this support and the global negative relation coexist.
