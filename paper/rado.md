# A. Rado graphs and bounds on scale indices

Throughout, $\mu=\aleph_\omega$, $\kappa=\mu^+$ and $\theta_k=\aleph_k$. Write $N$ for the existence of countably many simple triangle-free graphs on $\kappa$ whose union meets every set of size $\kappa$. A common independent set avoids edges of every graph. See the [main report](../REPORT.md) for the equivalence with the partition statement.

**Main claim.** In the full-support product of large Cohen forcings described below, *every* countable family of pullbacks of the Erdős–Rado triple graph on $\kappa$ has a common independent $\kappa$-set. Rows may be new in the extension and repeated. There is no cofinality hypothesis on their projections. This includes arbitrary selective deletions and countably many full triangle-free order types on finite tuples. [Chapter B](blocks.md) treats the unrestricted graphs in this model.

**Other direction.** Section 5 gives an ordinal bounding condition on the indices of a single scale that implies $N$. With local GCH it puts an explicit constraint on the cofinalities of adjacent products in any putative positive model. Sections 2–4 show why the scale condition itself cannot be automatic in ZFC.

## 1. Scope and prior steps

For increasing triples $x=(a_x,b_x,c_x)$ of ordinals, write
$$
 x\longrightarrow y\quad\text{if}\quad b_x<a_y<c_x<b_y.
$$
Let $R$ be its symmetrization. An arrow strictly increases the first entry, and two successive arrows give $c_x<b_y<a_z$, precluding a shortcut. This is the [Erdős–Rado graph](https://users.renyi.hu/~p_erdos/1960-01.pdf), restricted to increasing triples.

A box is a product of independent sets of the local graphs. Rows indexed by $\kappa$ miss the desired conclusion $N$ by least adjacency exactly when some such box contains $\kappa$ rows. Take projections of a common independent set for one implication and use the defining property of a box for the other. Any deletion of edges also misses that same set.

The forcing target and cofinal case come from Svyable's [Cohen product](https://github.com/Svyable/erdos-1168/blob/43b7da0a56570ae92765f30bf6a604394c465c62/research/IN-EXTENSION-WITNESSES.md) and [third-projection argument §3](https://github.com/Svyable/erdos-1168/blob/43b7da0a56570ae92765f30bf6a604394c465c62/research/THIRD-COORDINATE-DESTRUCTION.md). I use the ordinal tree of [convex role compression](https://github.com/Svyable/erdos-1168/blob/43b7da0a56570ae92765f30bf6a604394c465c62/research/CONVEX-ROLE-COMPRESSION.md). The step below assigns the relevant cardinal to each interval simultaneously, even when the remaining bounded alphabets have unbounded cardinalities. [PR 55](https://github.com/Svyable/erdos-1168/pull/55) handles arbitrary graphs with a chromatic tail-avoidance hypothesis. The two results have different scopes.

## 2. Simultaneous ranks of intervals

Work over $V\models\mathrm{GCH}$. Suppose $M$ is an extension preserving the cardinals in use, adding no countable sequences of ordinals. The proof uses $\mathfrak c=\aleph_1$ in $M$ and regularity of $\kappa$. Consider in $M$ a sequence of rows
$$
 ((a_{\delta n},b_{\delta n},c_{\delta n}):n<\omega),\qquad \delta<\kappa
$$
of strictly increasing triples below $\kappa$. Write $J_{\delta n}=(a_{\delta n},c_{\delta n}]$.

**Preliminary thinning.** On the stationary set of $\delta$ of cofinality $\aleph_2$, all entries below $\delta$ in row $\delta$ have a common bound below $\delta$. Press down to a fixed strict bound $\zeta<\kappa$, discard $\delta\le\zeta$, and fix which entries are below $\delta$ at each $n$. There are at most $\mathfrak c$ such patterns, so retain a stationary set by completeness of the nonstationary ideal. Intersect with the club of $\delta$ above all entries of earlier rows. On each coordinate with entries on both sides, the same gap $a<b$ or $b<c$ straddles $\zeta$ for all retained rows. The first case prevents $b_x<a_y$, the second prevents $c_x<b_y$. Entirely high triples of different rows are separated. Hence we need only the coordinates $L$ whose triples are entirely below $\zeta$. This also explains why no assumption of small alphabets is needed at the outset.

**Ground matrix.** In $V$ build increasing-in-$k$ sets $M_{\beta,k}\subseteq\kappa$, $\beta<\kappa,\ k\ge0$, of size at most $\theta_k$, with the following properties.

1. Their union over $k$ covers $\zeta$ at every stage $\beta$.
2. If $\beta<\gamma$, then $M_{\beta,k}\subseteq M_{\gamma,k}$ for all sufficiently large $k$.
3. For each ground sequence $(B_k:k\ge1)$ of subsets of $\kappa$ with $|B_k|<\theta_k$, some $\gamma<\kappa$ satisfies $B_k\subseteq M_{\gamma,k-1}$ for every $k\ge1$.

Indeed, list the sequences in 3 in $\kappa$ slots since $\kappa^\mu=\kappa$ in $V$. At slot $\gamma$ fix an injection $\gamma\to\mu$. Include in $M_{\gamma,k}$ a fixed increasing size-$\le\theta_k$ approximation to $\zeta$, the sets $B_1,\ldots,B_{k+1}$ of that slot, and $M_{\beta,k}$ for each predecessor mapped below $\theta_k$. The union has size at most $\theta_k$. The construction is monotone by induction. All choices of ground matrices and later codings can be made from ground ordinals and sets. In particular $\zeta$ is a ground ordinal.

**Stabilization lemma.** There are $\beta_*<\kappa$, a set $H$ of $\kappa$ retained indices, and one function $k:L\to\omega$ such that

- $J_{\delta n}$ meets $S_n=M_{\beta_*,k(n)}$ for every $\delta\in H$ and $n\in L$.
- For each ground sequence $B$ as in 3, for all sufficiently late $\delta\in H$ there exists $K=K(B,\delta)\ge1$ such that
$$
 n\in L,\quad k(n)\ge K \quad\Longrightarrow\quad
 J_{\delta n}\cap B_{k(n)}=\varnothing. \tag{2.1}
$$

Here $k(n)$ need not tend to infinity. The cutoff is on the **value of the rank**, including when there are infinitely many coordinates of small rank.

For each retained $\delta$ and $\beta<\delta$ let $r_{\delta,\beta}(n)$ be the least $j$ such that $J_{\delta n}$ meets $M_{\beta,j}$. This is defined by 1. On $\omega^L$ use the preorder
$$
 r\preceq s\quad\Longleftrightarrow\quad
 (\exists m<\omega)(\forall n\in L)\ r(n)\le\max(s(n),m).
$$
Property 2 gives $r_{\delta,\gamma}\preceq r_{\delta,\beta}$ whenever $\beta<\gamma<\delta$. Indeed above the inclusion threshold use the very same hit, and below it use monotonicity up to that threshold. There are at most $\mathfrak c$ functions and $\operatorname{cf}(\delta)>\mathfrak c$. One recurs cofinally, so the sequence stabilizes modulo mutual $\preceq$ from a stage $\beta_\delta<\delta$. Press down this stage, and thin again to fix the function $k=r_{\delta,\beta_*}$ itself. This gives the first assertion. For $B$ take a witnessing stage $\gamma>\beta_*$, using 2 to move up if necessary. After moving up, containment is required only for sufficiently large $k$. For $\delta>\gamma$ in $H$, stabilization gives
$$
 k(n)\le\max(r_{\delta,\gamma}(n),m_\delta).
$$
A hit on $B_{k(n)}$ would give $r_{\delta,\gamma}(n)\le k(n)-1$ whenever the containment holds. This is impossible for $k(n)>m_\delta$. This proves (2.1). No countable intersection of thinned $\kappa$-sets was used.

## 3. From ranks to compatible independent boxes

For each $n\in L$ consider the monotone projection
$$
 \pi_n(t)=\operatorname{otp}(S_n\cap(t+1))\in \sigma_n+1,\qquad
 \sigma_n=\operatorname{otp}(S_n).
$$
For every retained triple $\pi_n(a)<\pi_n(c)$ by the first assertion. A weak inequality in the middle is intentional. The range has size at most $\theta_{k(n)}$ but its order type may be larger than that initial ordinal.

Use a ground convex tree on $\sigma_n+1$. Split a successor interval of type $\xi+1>1$ into the segment of type $\xi$ and its last point. For a limit type $\xi$, split by consecutive half-open intervals of a continuous increasing cofinal sequence starting at zero, of length $\operatorname{cf}\xi$. Child order types are strictly smaller and child indices are below $\theta_{k(n)}$. Every branch terminates at finite depth by ordinal well-foundedness. There are at most $\theta_{k(n)}$ nodes by counting each depth separately.

Stop each projected triple at its first split, recording node $v$, depth $d$ and the three child indices $i\le m\le j$ with $i<j$. Thin once to a common countable sequence of depths and cases $i=m$ versus $i<m$. There are at most $\mathfrak c$ choices. At a fixed coordinate, distinct nodes at the same depth are disjoint convex intervals. An arrow requires both triples at the same node, since their outer intervals overlap even after projection.

**Local bit rule.** Use bits addressed by $(n,v,r)$ in the column of rank $k(n)$. For rank zero we just retain the record. For all other ranks the requests are

| case | one | zeros |
|---|---|---|
| $i=m$ | $j$ | $i$ |
| $i<m$ | $i$ | every $r\in[m,j]$ |

Each request has size $<\theta_{k(n)}$. An arrow implies $m_x\le i_y\le j_x\le m_y$. In the first case $j_x=i_y$, and in the second $i_y\in[m_x,j_x]$. Thus an arrow forces conflicting requests, including all boundary equalities. This is why a request for the entire open interval alone would be insufficient.

**Avoiding old bits.** A bit at child $r$ can be charged to at most two ground ordinals. Use the lower boundaries of child $r$ and of child $r+1$ if present. For each such boundary $\eta$ take the least $t<\kappa$ such that $\pi_n(t)\ge\eta$, if it exists. These ordinals need not themselves belong to $S_n$. If the bit is requested, then $i\le r\le j$. For $r>i$ the first boundary separates $\pi_n(a)$ from $\pi_n(c)$, and for $r=i$ the second does. The corresponding least $t$ exists and satisfies $a<t\le c$. This works at limit boundaries as well.

**Fresh forcing.** Let $Q=\prod_{k\ge1}\operatorname{Add}(\theta_k,1)^V$ with full support as computed in $V$, used over $M$. Use one ground injection per column coding all bit addresses of that rank into $\theta_k$. The countably many ranks and coordinates, matrix, trees and codes are available in $V$ because $M$ adds no countable sequences of ordinals and the trees and injections are chosen there from the ground parameters.

Fix $q\in Q$ and a desired lower bound on the row index. At column $k$ collect both charges of each coded bit in $\operatorname{dom}q_k$ in $B_k$. This is a ground sequence as in property 3 of the matrix. Choose a late row above the desired bound satisfying (2.1). Its requests at ranks $k\ge K$ touch no bit of $q$. Extend $q$ by **all** those requests. Within each column there are at most countably many coordinates, disjointly addressed, so regular uncountability bounds the union size strictly below $\theta_k$. The extension belongs to $V$ because the individual row is a countable sequence of ordinals, and its requests are a ground construction from it, the fixed codes and $K$. No closure of the ground poset under new uncountable sequences is assumed.

Consequently, if $\kappa$ stays regular in $M[Q]$, unboundedly many retained rows have their requests satisfied at all sufficiently high ranks. Fix a common $K\ge1$ on $\kappa$ many. At all $n$ of rank below $K$, simultaneously thin to identical records $(v,i,m,j)$, since the total number of signatures is at most $(\theta_{K-1})^\omega<\kappa$ when there are no new countable ordinal sequences over $V$. We use this last hypothesis on the final extension too. Identical records cannot realize an arrow, which would require $m\le i\le j\le m$ with $i<j$. At higher ranks the common generic forbids conflicts. The preliminary coordinates outside $L$ already had no edges. The projections of these rows are the desired independent box.

### Realizing the hypotheses

In $V$ take the full-support product
$$
 P=\prod_{k\ge1}\operatorname{Add}(\theta_k,\Theta_k),\qquad
 \Theta_k\ge\kappa^+.
$$
Here conditions at level $k$ are partial binary maps on $\Theta_k\times\theta_k$ of size $<\theta_k$. Both the constant $\Theta_k=\kappa^+$ and $\Theta_k=\aleph_{\omega+1+k}$ work. The following bookkeeping applies also to the complementary subproduct.

- Countable closure gives no new countable ordinal sequences. At each finite $k$ the tail above $k$ is $<\theta_{k+1}$-closed. Over that tail the initial finite product remains $\theta_{k+1}$-cc. In the ground model this follows by the generalized Δ-system lemma under $\theta_k^{<\theta_k}=\theta_k$, thinning the root bits. Preservation also follows directly by recursively deciding a proposed antichain of length $\theta_{k+1}$ with a descending tail condition sequence, taking lower bounds at all proper limit stages. This preserves the finite alephs by first preserving $\theta_{k+1}$ for each $k$ and using countable closure for $\theta_1$. For each $k$ the tail leaves $\operatorname{cf}(\kappa)>\theta_k$ and the initial product preserves this inequality by the chain condition. Thus the final cofinality of $\kappa$ exceeds each $\theta_k$ and cannot be singular $\mu$, so $\kappa$ stays regular.
- $P$ is $\kappa^+$-cc by the generalized Δ-system lemma on supports of size $\le\mu$ using $\kappa^\mu=\kappa$ in $V$. There are at most $2^\mu=\kappa$ root assignments. This also preserves all higher cardinals. Distinct Cohen columns at the first level yield $2^\mu\ge\kappa^+$ while CH persists.
- Any proposed row array in $V[G]$ can be named by $\kappa$ many antichains deciding entries. Each uses $\le\kappa$ conditions, each touching $\le\mu$ columns. In $V$ pick one unused column at every $k$ and factor $P$ as the complement times $Q$. The array belongs to the complementary extension $M$. Apply the proof above to that $M$ and the remaining generic. Thus the proof applies to arrays chosen in the final model.

It follows that in this extension no countable family of Rado tests, with arbitrary coordinate maps, yields $N$. If a coordinate may be inactive, code it by an isolated triple in a disjoint initial block and shift active triples above it. Graphs on finite products of ordinals used only through such maps are included.

### Arbitrary ordinal alphabets

One can also allow triples drawn from arbitrary ordinals. Work in the final model. There are at most $\kappa$ entries in the array, so first restrict each order to its used entries. Apply the convex tree construction directly to these orders, using their order types. Thin to a fixed depth and split type at each coordinate, distinguishing $i=m$, $m=j$ and $i<m<j$. At each occupied child record its role, the position among the distinct occupied children. These are countable partial assignments of three symbols on a set of addresses of size $\le\kappa$.

For clarity, the following is the signed compression of [Svyable §1](https://github.com/Svyable/erdos-1168/blob/43b7da0a56570ae92765f30bf6a604394c465c62/research/CONVEX-ROLE-COMPRESSION.md) with the address bound increased to $\kappa$. Inject the addresses into $2^{\omega_1}$ using the first Cohen block. The countably many addresses on each row are distinguished by a countable initial segment of the codes. Record its length and the countable assignment on those initial segments. CH gives only $\aleph_1$ possible records, since each segment space has size at most $\aleph_1$ and $(\aleph_1)^\omega=\aleph_1$. Thin to $\kappa$ equal records. At a shared address the two roles must now agree.

On an arrow the weak inequalities $m_x\le i_y\le j_x\le m_y$ hold at a common node. In either two-child case they force a shared child of different roles. In the three-child case all three comparisons are strict by role agreement. So replacing the latter triples by their child indices below $\kappa$, and the former by dummy triples, retains every edge. Apply the already proved theorem for $\kappa$. This order of steps allows the thinning and role codes to be new in the final model.

## 4. A finite order-type consequence

Suppose a graph is defined on **all** strictly increasing $d$-tuples of an infinite ordinal, for positive finite $d$. Adjacency depends only on the joint order type, allowing equalities. If the graph is triangle-free, finitely many Rado pullbacks cover its edges. For tuples on $\kappa$ these maps take values below $\kappa$.

For an edge represented by $x,y$, if $x_j=y_i$ with $i<j$, project a tuple $t$ to
$$
 ((t_i,1),(t_j,0),(t_j,2))
$$
in lexicographic order. This gives an arrow from $x$ to $y$. Interchange $x,y$ for the other orientation. The finite tags can be coded by $3\cdot t_i+1$ etc. in ordinal arithmetic. Henceforth exclude all cross-index equalities.

At position $i$ form the closed interval with endpoints $x_i,y_i$. Two such intervals at $i<j$ intersect precisely when $x_j<y_i$ or $y_j<x_i$. Both positions have the same strict orientation when this happens. If $x_j<y_i$ and $x_l<y_j$ for $i<j<l$, either $x_l<y_i$, or
$$
 x_j<y_i<x_l<y_j,
$$
giving the Rado arrow on the three positions. The reversed orientation works as well.

Suppose no such triple works. Connected components of the intervals are consecutive blocks because both endpoint sequences are increasing. Within a nonsingleton block every consecutive pair overlaps, and the preceding three-index argument propagates overlap to every pair. In particular every entry of the first tuple in that block lies before every entry of the second, or conversely. A same-position equality forms a singleton. Realize three copies block by block in increasing block order, putting the three runs in forward or reverse order as prescribed, and using one shared value in an equality block. Every ordered pair of copies has the original joint order type. The copies are distinct since the original edge had distinct endpoints. This is a triangle on the full domain. Thus the pair and triple projections suffice.

The conclusion applies to countably many such graphs, arbitrary row labels, and any subgraph of their pullbacks. It does **not** justify discarding the full-domain hypothesis when deciding whether a pattern is triangle-free. For example $x_0<y_0<x_1<y_1$ alone admits a triangle, even though restricting to just the two tuples $(0,2),(1,3)$ gives a single edge.

### What the rank argument still eliminates for arbitrary small graphs

Consider countably many triangle-free $G_n$ on subsets of $\mu$ and arbitrary rows $x_\delta(n)$ in their domains. Factor out fresh columns as above, including the graphs in the supported name. In $M$ use the ground matrix with $\zeta=\mu$ and apply the stabilization proof simultaneously to two families in place of $J_{\delta n}$,
$$
 \{x_\delta(n)\},\qquad \{x_\delta(n)\}\cup N_{G_n}(x_\delta(n)).
$$
The stabilization proof used only the incidence of sets with the matrix. Index the two families by two copies of $\omega$. Obtain fixed singleton ranks $s(n)$ and closed-neighbourhood ranks $r(n)\le s(n)$, on the same $H$ and at the same $\beta_*$. In the final model there is a further $\kappa$-set independent at **every** $n$ with $r(n)=s(n)$.

To see this, for an equal-rank coordinate $n$ of positive rank $k$ use a ground enumeration without repetition of $M_{\beta_*,k}\cap\mu$ of length at most $\theta_k$. In column $k$ reserve disjoint bit streams for all such $n$. Select vertices of the graph in enumeration order when their bit is one and no earlier selected vertex is adjacent, skipping entries outside the domain. This is the greedy device in [Svyable PR 55, §4](https://github.com/Svyable/erdos-1168/blob/dc72f42ba22b22d94fc076ea5f5337493f044961/research/GENERAL-GREEDY-COHEN.md).

Given $q$, let $B_k$ be **all** vertices at bits touched in these streams by $q_k$, irrespective of bit value. It is a ground set sequence satisfying 3 because the enumeration includes all of $M_{\beta_*,k}\cap\mu$ independently of the possible new graph. By (2.1) for the closed neighbourhoods, choose a late row avoiding every such $B_k$ at large ranks. Its vertex has a free bit, and no old one-bit vertex can block it. Put one there and zero on every unassigned preceding bit in the stream. This is a ground extension even for new graphs, since the instruction needs only $q$ and the ordinal positions of the chosen row. The same density and low-rank thinning as in §3 finish the argument.

Among the remaining coordinates with $r(n)<s(n)$, any subcollection with bounded $r(n)$ can also be eliminated simultaneously. Choose an anchor in $M_{\beta_*,r(n)}$ adjacent to each row value, possible since the singleton first appears later. Thin to one sequence of anchors, using the bounded-rank signature count. Each neighbourhood is independent. Thus a surviving small-graph witness would still have to work on a subfamily with strictly earlier anchors of unbounded rank, even after any fixed bounded ranks are dropped. This conclusion is for each fixed bound separately. The proof does not intersect the resulting full-sized sets over all bounds.

## 5. A scale-index sufficient condition in the other direction

Choose increasing infinite regulars $\lambda_n$ cofinal in $\mu$ and a strictly eventually increasing cofinal scale $(f_i:i<\kappa)$ in their product. [Shelah's scale theorem as stated by Eisworth–Shelah, §1](https://arxiv.org/pdf/0806.0031#page=2) supplies some such sequence. The theorem does not assign all finite alephs to the product. Fix a free ultrafilter $U$ on $\omega$. In fact it suffices to have a strictly increasing cofinal scale modulo $U$. Write $<_U$ for strict comparison on a member of $U$. For any row of nondecreasing maps $F_n:\lambda_n\to\lambda_n$ set
$$
 T_F(i)=\min\{j<\kappa:(F_n(f_i(n)))_n<_U f_j\}.
$$
Cofinality gives existence. Eventual domination on $\kappa$ means domination outside a bounded set of indices.

**Proposition.** If the family of maps $T_F$ is eventually bounded by a single $g:\kappa\to\kappa$, then $N$ holds via Rado pullbacks. In particular $2^\mu<\mathfrak b_\kappa$ suffices, by counting the $F$'s. Here $\mathfrak b_\kappa$ is the least size of an eventually unbounded family in $\kappa^\kappa$.

Increase $g$ so $g(i)>i$ throughout. At row $i$ use the triples
$$
 (f_i(n),\,f_{g(i)}(n),\,f_{g(g(i))}(n)).
$$
Ignore any coordinate where they are not strictly increasing, or use the isolated dummy convention of §3. The tests use the actual values. We choose $g$ **before** the independent box is known.

Here is the local envelope argument of [DotCSV, Lemma 3](https://github.com/dotcsv/ErdosProblems/blob/e55e35675b7fb6daad933ed3481658705c70502a/problems/1168/paper.tex). On regular $\lambda$, every independent collection $D$ of increasing triples has a nondecreasing self-map $F$ for which no triple passes
$$
 F(0)<a,\qquad F(a)<b,\qquad F(b)<c. \tag{5.1}
$$
Put $W(t)=\{c_x:x\in D,\ b_x<t\}$. If every $W(t)$ is bounded, use $F(v)=\sup W(v+1)$, including $\sup\varnothing=0$. Otherwise choose $t$ with $W(t)$ unbounded and set $F(v)=\max(t,\min(W(t)\setminus(v+1)))$. The first two inequalities for $y$ give $b_x<t<a_y<c_x<b_y$ for a supplier $x$ of that minimum. Both formulas are nondecreasing.

If $\kappa$ rows are independent, take the componentwise envelopes $F_n$ of their active projections. On all sufficiently late indices $i$, we have $(F_n(0))_n<_U f_i$, $T_F(i)\le g(i)$, and $T_F(g(i))\le g(g(i))$. Here the last comparison follows from $g(i)>i$. Intersect the three $U$-large sets, together with the two sets of strict scale comparisons ensuring activity. At any coordinate in the intersection the triple passes (5.1). This contradicts independence as soon as $i$ is a late index of the purported box.

**Constraint on adjacent products.** Assume additionally $2^{\lambda_n}=\lambda_n^+$ at these coordinates and put
$$
 \tau=\operatorname{cf}\bigl(\prod_n\lambda_n^+/U\bigr).
$$
If even the restricted positive result for all Rado pullbacks holds, there is an eventually nondecreasing, unbounded chain of functions in $\kappa^\kappa$ indexed by $\tau$. Consequently
$$
                 \mathfrak b_\kappa\le\tau\le\mathfrak d_\kappa ,
$$
where $\mathfrak d_\kappa$ is the minimum size of an eventually dominating family. This applies to every such $U$.

For each $n$ build an eventually increasing cofinal list of nondecreasing self-maps of $\lambda_n$ of length $\lambda_n^+$. Enumerate the maps by local GCH. At each step dominate the next map and all predecessors modulo bounded sets by enumerating them in $\lambda_n$ slots, taking at $t$ the supremum of values plus one for slots below $t$, and taking running maxima by suprema through $t$. Regularity justifies each bound. If $F_n\le^* G_n$ on a member of $U$, collect the exception cutoffs into a product function. All sufficiently late $f_i$ exceed that function modulo $U$, so $T_F\le^* T_G$. An increasing cofinal sequence of length $\tau$ in the linearly ordered ultraproduct of the list indices therefore gives an eventually ordered cofinal family of $T$'s. It must be unbounded by the proposition. This gives the lower inequality. If a dominating family of size $<\tau$ existed, regularity of $\tau$ would give one of its members bounding cofinally many elements of the chain, hence all of them. This proves the upper inequality.

The condition on $T$ replaces full pointwise domination of local functions by domination of their effects on scale indices. No separation from the previous criteria is assumed in the local-GCH region. The full-support product above refutes automatic boundedness for every such scale and $U$, since boundedness itself produces the forbidden Rado family. In that model even ground scales on all the finite levels survive by absence of new countable sequences. The obstruction is genuinely stronger than exhibiting a badly recoded scale for a fixed choice of graphs.

## 6. Forcing alternatives and remaining problem

[Garti–Hayut–Shelah v2, Question 1.4 and §2](https://arxiv.org/pdf/2502.16625v2#page=8) treat the strong-limit problem. Their prepared extender-Prikry model **has** $N$ despite the power gap. A change of powers alone does not produce a positive arrow. The [DotCSV forcing manuscript, Theorem 2](https://github.com/dotcsv/ErdosProblems/blob/e55e35675b7fb6daad933ed3481658705c70502a/problems/1168/forcing/paper.tex) claims local GCH and a small product on a set containing every pair $s_n,s_n+1$ of boundary positions. Conditional on those calculations, restrict to these two subsequences. Then $\tau\le\kappa<\mathfrak b_\kappa$ by ordinary diagonal domination of $\kappa$ maps, so §5 rules out positivity there too. No verification of that forcing manuscript, and no assertion about every Gitik or Magidor model, is intended.

A separate ideal shortcut fails without any saturation hypothesis. Consider a proper $\kappa$-complete ideal $J$ on $\kappa$ containing singletons. For each $n$ the requirements to decide a value of $f_\alpha(n)$ modulo $J$ are dense open in the positive quotient, since there are $<\kappa$ fibres. If the quotient were countably distributive, a positive set would satisfy all the requirements. Removing the countable union of the exceptions would give a positive set of identical scale rows, contradicting strict increase. This removes the saturation proviso in the obstruction discussed in [Svyable's quotient note §4](https://github.com/Svyable/erdos-1168/blob/43b7da0a56570ae92765f30bf6a604394c465c62/research/RIGHT-OVERLAP-QUOTIENT.md).

**Exact gap.** The argument for Rado graphs uses a separator in each row interval and a bit request whose every address can be charged to one of two separators. For arbitrary triangle-free graphs the tempting replacement of an interval by a neighbourhood fails at the projection step. Distinct vertices sharing a neighbour are independent, but two disjoint neighbourhood traces may hide an edge. On the four-vertex path $s-x-y-t$ the traces of $x,y$ on $\{s,t\}$ are disjoint singletons and $x,y$ are adjacent. Contracting independent stars can even give a triangle from three disjoint edges by identifying their endpoints in three independent pairs. Thus a least-neighbour rank alone supplies no conflict rule. In fact [chapter B](blocks.md) constructs other triangle-free graphs witnessing $N$ in this very extension. Neither direction of #1168 is settled here.
