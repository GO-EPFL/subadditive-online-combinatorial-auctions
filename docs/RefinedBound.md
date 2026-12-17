# The refined upper bound

For independent, monotone, subadditive buyers in a fixed, known arrival order, a sequence of finite instances has
$$
\limsup_{k\to\infty}
\frac{\max_{\mathrm{online\ rules}}\mathbb E[\mathrm{ALG}_k]}
     {\mathbb E[\mathrm{OPT}_k]}
<0.443766804040883
<\frac49-\frac1{1500}.
$$
An instance in the sequence has $k$ early buyers and one final buyer, with rational valuations and finitely many types. The offline benchmark is the expected welfare of an optimal disjoint allocation.

The four-buyer instance lets the prophet choose a common partition and uses a final buyer to penalize certain leftover bundles. The larger construction again gives the prophet a common partition. It prices the leftover set of each admissible early allocation record at the opening price minus the welfare credited to the record. The final buyer's expected valuation is the minimum cost of covering a bundle with those sets. An online rule's own record is admissible with probability tending to one, so its leftover set gives the online welfare bound. The prophet can allocate the whole item set to the final buyer in the high-valuation state, which makes the minimum cost of covering all items decisive.

## Complementary bundles

For an early buyer, fix a part $A$ of an eligible partition and let $v$ be the local valuation on $A$. For $S\subseteq A$, the refined valuation is
$$
w(S)=v(A)\frac{v(S)}{v(S)+v(A\setminus S)},
$$
with $w=0$ when $v(A)=0$. The buyer maximizes over eligible parts as before. Subadditivity of $v$ implies $w(S)\le v(S)$, and $w(A)=v(A)$. For any partition of $A$ into three bundles, each denominator is at most the sum of the three $v$-values. Together with $w(S)+w(A\setminus S)=w(A)$, this proves subadditivity of $w$ on disjoint bundles. Monotonicity extends it to arbitrary bundles.

The refined rebate schedule and covering sets give an opening price $U$ and a lower bound $G$ on the normalized cost of a full cover. The two-record estimate with the complementary valuation gives at least $G+\delta-o(1)$ at price $U$, where $\delta=31/100000$. When the two records have little overlap, inspect items that can be allocated at exactly one arrival in each record, with at least one of those arrivals after the early window. On the events used in the proof, an item left out of both records contributes an extra missed allocation. An item allocated in either record contributes to a loss measured using the complementary bundle. The two-record estimate bounds the contributions from these events and from overlaps.

Increasing the opening price to $U+\delta$ adds $\delta$ per record. With the complementary valuation's additional contribution for two records, the cost of any full cover is at least $G+3\delta-o(1)$ per item. A one-record cover must allocate nothing and costs more than this. The common partition keeps its welfare, and the final buyer's full-set value gives the remaining contribution to the prophet benchmark. The ratio of the limiting bounds is
$$
\frac{U+\delta}{1-\int_0^1 D(s)\,ds+G+3\delta}
<0.443766804040883,
$$
where $D(s)$ is the full-part rebate bound at rescaled arrival $s$.
