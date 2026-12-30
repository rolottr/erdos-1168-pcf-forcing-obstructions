# B. Disjoint blocks and inverse-order Cohen graphs

Throughout, $\mu=\aleph_\omega$, $\kappa=\mu^+$ and $\theta_k=\aleph_k$. Write $N$ for the existence of countably many simple triangle-free graphs on $\kappa$ whose union meets every set of size $\kappa$. A common independent set avoids edges of every graph. See the [main report](../REPORT.md) for the equivalence with the partition statement.

**Result.** Over GCH force with the full-support product
$$
 P=\prod_{k\ge1}\operatorname{Add}(\theta_k,\Theta_k),\qquad \Theta_k\ge\kappa^+ .
$$
Then $N$ holds, with CH and $2^\mu>\kappa$. Here $P$ denotes the forcing. The product uses full support and the bound on condition size applies separately at each coordinate. Compare [Svyable’s residual cases](https://github.com/Svyable/erdos-1168/blob/43b7da0a56570ae92765f30bf6a604394c465c62/research/RESIDUAL-CASE-MAP.md). The local conclusion is related to [Larson](https://doi.org/10.1007/978-94-015-8988-8_8) and [Lambie-Hanson–Weinert](https://arxiv.org/abs/1701.05791), with different hypotheses. Chapter C, §2 discusses those hypotheses.

## 1. What a finite block of a scale must accomplish

For a nonempty finite set $F$ of regular cardinals write $P_F=\prod_{\theta\in F}\theta$. Call a subset **cofinal** if it meets every upper corner $\{x:\forall\theta\in F,\ x(\theta)>g(\theta)\}$ for $g\in P_F$. Call $F$ **bad** if countably many triangle-free graphs on $P_F$ have no common cofinal independent subset.

**Block criterion (ZFC).** Let $D$ be a cofinal set of infinite regulars below $\mu$ carrying a strictly eventually increasing, eventually cofinal $\kappa$-scale. The following are equivalent.

1. Every tail of $D$ contains a bad finite block.
2. There is a disjoint sequence of nonempty finite blocks of $D$ with countably many triangle-free tests per block whose pullbacks meet every $\kappa$-set of indices of **every** such scale on $D$.

Either implies $N$. Conversely, the positive arrow at $\kappa$ would imply that for **every** such $D$ some tail has simultaneous cofinal independence on **all** its finite products. [Rinot, Fact 2.2](https://grigorsarg.github.io/assets/pdf/AssafP.pdf) records Shelah's existence of a $D$ with eventual cofinality $\kappa$. To get a scale from a cofinal list, at step $\delta<\kappa$ dominate the next function and the $\le\mu$ predecessors by assigning them distinct slots below $\mu$. At $\theta_k$ take a strict upper bound of the values for slots below $\theta_{k-1}$, using regularity. Each fixed slot eventually counts. Drop any initial coordinate $\omega$ in this argument.

For (1) choose successive disjoint bad blocks $F_n$. If a $\kappa$-set of scale indices avoids every test, its projection to each $P_{F_n}$ misses some upper corner. Combine those bounds into one product function, padding unused coordinates by zero. Every sufficiently late index strictly dominates this function eventually, hence hits all but finitely many of the corners. This also proves that dropping any finite initial collection of blocks preserves the witness.

For the converse suppose all finite blocks of a tail are good. In any proposed disjoint list take a common cofinal independent subset in each block contained in that tail. At most finitely many blocks remain. On each of them choose one fixed point. Repeat the scale recursion above, rounding each proposed function upwards on every good block into the chosen cofinal subset and replacing the finitely many exceptional coordinates by their fixed values. The recursion dominates the **actual previously rounded rows**. This builds a scale all of whose rows avoid all tests. The disjointness and the universal quantifier over scales are essential to this converse. It gives no necessity for a specially engineered single scale.

### The corresponding ordinal products

For $F=\{\lambda_0<\cdots<\lambda_{m-1}\}$, lexicographically order the tuples with the smallest cardinal as outermost index. Cofinality in our product sense is equivalent to having the entire order type
$$
                \lambda_{m-1}\cdot\lambda_{m-2}\cdots\lambda_0 .
$$
For $m=1$ use regularity. At the induction step put $\lambda=\lambda_{m-1}$ and keep the prefixes with $\lambda$ heights in the subset. All other fibres together have $<\lambda$ points by regularity since there are $<\lambda$ prefixes. Thus the original subset is cofinal exactly when the kept prefixes are cofinal in their product. If their lexicographic type is $\xi$, the full subset has type $\lambda\cdot\xi+\eta$ with $\eta<\lambda$. Indeed any intervening short fibres are absorbed by the next full fibre, leaving only a possible short tail. This proves the equivalence by induction. Consequently positivity at $\kappa$ implies the corresponding countable-palette **ordinal** arrows on every finite decreasing product of distinct cardinals from a tail of each scale support.

### Two coordinates and an exact normal form

For infinite regular $\theta<\lambda$, use vertices $(i,\beta)\in\theta\times\lambda$, with column $i$ and height $\beta$. A set is cofinal precisely when unboundedly many columns have $\lambda$ heights in the set. Indeed, if the full columns are bounded, the other columns' height bounds have supremum below $\lambda$ by regularity. In lexicographic order the cofinal sets are exactly those of type $\lambda\cdot\theta$. For the reverse implication here, the columns after a bound on the full columns contribute a total of $<\lambda$ points. Thus a single graph suffices for badness exactly when $\lambda\cdot\theta\nrightarrow(\lambda\cdot\theta,3)^2$.

There is no loss for this single-graph problem in requiring edges of the form
$$
         (i,\beta)\longrightarrow(j,\alpha),\qquad i<j,\quad\alpha<\beta . \tag{1}
$$
To see this take a triangle-free graph with no cofinal independent set. Each vertex has $\lambda$ neighbours in only boundedly many columns, since its neighbourhood is independent. In each column $i$ retain $\lambda$ independent vertices with a common strict bound $b_i<\theta$ on those column indices. Use regularity to fix the bound and then the elementary triangle-free case of Erdős–Dushnik–Miller within the column. A vertex of full degree supplies its neighbourhood, and otherwise one chooses recursively avoiding fewer than $\lambda$ earlier neighbourhoods of size below $\lambda$.

Thin to $\theta$ columns, each above all the preceding bounds. Select in $\lambda$ rounds, visiting the retained columns in increasing order each round. At each visit choose a retained vertex higher than every earlier choice, avoiding neighbours of all earlier choices in strictly smaller columns. Each forbids $<\lambda$ choices, and fewer than $\lambda$ choices have been made at any proper stage since $\theta<\lambda$. Reindex by column rank and round. Equal rounds create no edges, and any remaining edge satisfies (1). A cofinal independent set would map to one in the original problem by the increasing heights per column.

For countably many graphs this thinning works if $\operatorname{cf}\theta>\omega$, $\lambda\to(\lambda,(3)_\omega)^2$ and **every individual neighbourhood is noncofinal**. Bound all the column bounds of a vertex together and use that arrow within each column. The third hypothesis needs separate justification in any application. A neighbourhood is independent only in its own graph. The countable block criterion above uses no such thinning.

Every graph of form (1) which is triangle-free can be generated by the greedy procedure of §2, by marking precisely the actual edges. Induction on height shows all marks are then accepted. Here the greedy scan may use an arbitrary well-order per list. The special bound on list lengths in §2 is needed for forcing only. The task for this route is to choose marks hitting all cofinal sets.

## 2. Cohen bits give the required local graph

Work first in a model with $\theta$ infinite regular, $\theta^{<\theta}=\theta$, $\lambda=\theta^+$. Use $\operatorname{Add}(\theta,\Theta)$ with partial binary conditions of size $<\theta$ on $\Theta\times\theta$, where $\Theta\ge\lambda$. We may take the product with finitely many smaller Cohen factors, each using its own smaller regular size bound, provided they and the combined forcing preserve $\theta,\lambda$ and the smaller conditions have size $<\theta$. All applications below meet these hypotheses. Reserve distinct bit addresses for all candidates (1). This takes $\lambda$ addresses. Other bits, including the other factors, are unrestricted.

In the extension, recurse on height $\beta$. For $x=(i,\beta)$ enumerate its candidates in a fixed ground order of type at most $\theta$ since $|\beta|\le\theta$. Scan in that order. Accept $x\to u$ iff the bit for $(x,u)$ is one and $u$ is nonadjacent to all previously accepted candidates of $x$. All candidate-to-candidate adjacencies have been settled at smaller heights. Symmetrize the accepted edges to get $G$. No triangle can have two vertices at the same height. Its unique highest vertex would have accepted two adjacent candidates, which is impossible.

**Local forcing lemma.** $G$ meets every cofinal subset, including those named using the other factors.

Suppose $p$ forces a cofinal independent set $\dot A$. Strengthen $p$ to fix a column $i$ with unboundedly many heights in $\dot A$. For $\lambda$ distinct $\beta$ choose $p_\beta\le p$ forcing $x_\beta=(i,\beta)\in\dot A$. Include the following in a tagged support of $p_\beta$.

* All actual addresses in all factors with separate tags per factor.
* The height $\beta$ and both endpoint heights of every assigned graph bit, with a common height tag.

Each support has size $<\theta$. Thin to $\lambda$ supports forming a Δ-system by $\theta^{<\theta}=\theta$, and fix the root bit values since $2^{<\theta}\le\theta$. Also thin so that one $b<\theta$ strictly bounds $i$ and every endpoint column of every assigned graph bit across the thinned family. Each condition has such a bound and $\lambda$ is regular above $\theta$. Let $r$ be the restriction to actual root addresses. Then $r\le p$. Discard the $<\theta$ indices whose distinguished height is in the root. The remaining height petals are pairwise disjoint and include their respective $\beta$.

Since $r$ forces cofinality, take $q\le r$ forcing $z=(j,\alpha)\in\dot A$ with $j>b$ and $\alpha$ above all root heights. Take $\beta$ whose entire height petal is above $\alpha$ and every height mentioned by $q$. The forbidden initial segment of $\lambda$ meets at most $\theta$ petals. Then $q$ and $p_\beta$ agree on their intersection after discarding also the $<\theta$ petals meeting nonroot actual addresses of $q$. These two discards can be made together. The union is a condition. Write $x=x_\beta$.

The bit $x\to z$ is free since $\alpha$ is absent from the $p_\beta$ heights and $\beta$ is absent from the $q$ heights. Put one there. Set every unassigned preceding candidate bit at $x$ to zero. This uses $<\theta$ bits, even when the candidate order has type $\theta$. The only possible preceding accepted candidates $u$ are old one-bits of $p_\beta$ at $x$. Each has column $<j$.

* If the height of $u$ is in the root it is below $\alpha$, so (1) forbids adjacency to $z$.
* Otherwise its height is above every height of $q$, in particular above $\alpha$. Set the bit $u\to z$ to zero. It is free since its upper height is absent from $q$ and $\alpha$ is absent from $p_\beta$.

These last changes are at distinct source vertices below $x$ and do not touch the target bit or its prefix. They use $<\theta$ addresses. Irrespective of how the old one-bits are resolved by the greedy algorithm, the extended condition forces acceptance of $x\to z$, contradicting independence. This explains both the reverse order in (1) and the need to tag **endpoint heights**, beyond a Δ-system on addresses.

**Distance-two lemma.** For $c=(0,\theta)$, every $x=(i,\beta)$ with $\beta>\theta$ has distance exactly two from $c$. They cannot be adjacent by (1). Given any condition choose $\alpha<\theta$ above all its mentioned heights below $\theta$, and $j<\theta$ above $i$ and all its mentioned columns. Require $z=(j,\alpha)$ at both $c$ and $x$, zero-filling unassigned preceding bits in both lists. Old candidates of height $<\theta$ are harmless by (1). For old candidates $u$ of height $\ge\theta$ at $x$, set $u\to z$ to zero. These bits are free by the choice of $\alpha$. None of these candidates is $c$, since their columns exceed $i$. Thus the two requirements are compatible. This proves density for each ground vertex and hence the assertion simultaneously. No dummy spokes have been attached to the graph.

## 3. Simultaneous application in the full product

Compute $P$ over a ground model $V$ of GCH, with the size bound $<\theta_k$ **at each factor separately**. For fixed $k\ge1$ force first with the tail strictly above $k$. It is $<\theta_{k+1}$-closed and adds no sequences of ordinals of length $\le\theta_k$. In this intermediate universe $\theta=\theta_k$, $\lambda=\theta_{k+1}$ and $\theta^{<\theta}=\theta$ are unchanged. The remaining finite product through $k$ has exactly the conditions computed there by the same definition. It is $\lambda$-cc by the Δ-system argument on actual addresses. In particular it preserves $\lambda$. Applying this for every $k$, and using countable closure of $P$ to preserve $\theta_1$, preserves all finite alephs. For each $k$ the tail leaves $\operatorname{cf}(\kappa)>\theta_k$ and the $\theta_{k+1}$-cc initial product preserves this inequality. Explicitly, $\theta_k$ antichains of size $\le\theta_k$ supply at most $\theta_k$ possible ordinals. The final cofinality of $\kappa$ cannot be the singular cardinal $\mu$, hence $\kappa$ stays regular. The ground bijections from subsets of $\mu$ onto ordinals below $\kappa$ of course still witness their cardinal bounds.

For higher cardinals $P$ is $\kappa^+$-cc by the generalized Δ-system lemma applied to supports of size at most $\mu$ using $\kappa^\mu=\kappa$ in $V$, with at most $2^\mu=\kappa$ root assignments. Distinct Cohen columns at the first level give $2^{\theta_1}\ge\kappa^+$, while countable closure preserves CH. The proof of the local graphs only needs $\Theta_k\ge\theta_{k+1}$. The larger sizes also allow the fresh columns used in [chapter A](rado.md).

Apply §2 **in each tail extension**, with the entire finite initial product as the remaining forcing. This handles independent-set names mentioning all levels, without a preservation assertion for an individual graph under arbitrary forcing. The actual vertex and address orders can all be fixed in $V$.

In $V$ enumerate the product $\prod_{k\ge1}\theta_k$ in $\kappa$ slots since its cardinality is at most $2^\mu=\kappa$. The recursion in §1 gives a strict cofinal scale $(f_\xi:\xi<\kappa)$ on **all** these coordinates. No new countable ordinal sequences are added by $P$, so the scale remains cofinal. Use blocks $(k,k+1)$ for odd $k\ge1$, with the local graph $G_k$ of §2 on the projection
$$
                   x_{\xi,k}=(f_\xi(k),f_\xi(k+1)).
$$
The block criterion gives $N$. This step uses ground GCH to obtain a scale on all levels. Each column by itself is independent and has cardinality $\theta_{k+1}$, so full-size local independence is consistent with the required failure of cofinal independence.

**Restricted graphs.** By [chapter A, §§2–4](rado.md), at most finitely many of the $G_k$ can even be covered by countably many Rado pullbacks on arbitrary ordinals. Otherwise choose infinitely many disjoint pairs among those levels. Composing all their covers with the scale would contradict chapter A by §1. The same separation holds for the full-domain finite tuple types covered there. Thus the relevant distinction here is between classes of small graphs, already before passing to arbitrary graphs on $\kappa$.

### The earlier anchors occur at exactly the required ranks

Use a ground increasing covering matrix $M_{\gamma,t}$ as in [chapter A, §2](rado.md) on the disjoint union of the local alphabets, coded into $\mu$. It has $|M_{\gamma,t}|\le\theta_t$. At every stage include all $c_k=(0,\theta_k)$ at rank zero and the whole strip $\theta_k\times\theta_k$ at rank $k$, with the whole $k$-th alphabet at rank $k+1$. These additions respect every size bound, monotonicity and the ground covering requirement. For a fixed stage $\gamma$, define $s,r_1,r_2$ as the first levels hit by the singleton and by the closed balls of radii one and two in the $k$-th graph.

The projections of $M_{\gamma,k-1}$ in this alphabet have cardinality $\le\theta_{k-1}$. Both are strictly bounded in their respective regular cardinals. Also the heights of $M_{\gamma,k}$ are bounded below $\theta_{k+1}$. On the disjoint pairs, combine all these bounds, including the height $\theta_k$, into one product function. For each sufficiently late row, at every sufficiently large odd $k$, both entries exceed the corresponding bounds. Then the singleton is outside $M_{\gamma,k}$. No point of $M_{\gamma,k-1}$ in this alphabet can be adjacent, because it is smaller in **both** entries. But §2 gives a neighbour in the rank-$k$ strip shared with the rank-zero centre $c_k$. Thus
$$
                        (s,r_1,r_2)=(k+1,k,0).
$$
For each fixed stage, thin to $\kappa$ rows with a single cutoff and drop all earlier blocks. The remaining tests still witness $N$ on those rows. This works also after selecting a stabilization stage. There is no uniform cutoff claimed over all $\gamma$.

The layer $\theta_k\times(\theta_k,\theta_{k+1})$ lies in one distance-two sphere. Its chromatic number is exactly $\theta_k$. Columns give the upper bound. With fewer colours, in each column some colour occurs $\theta_{k+1}$ times, and by regularity of $\theta_k$ one such colour recurs on unboundedly many columns. This contradicts §2. Thus even the colouring cost of this one sphere is unbounded across the levels.
