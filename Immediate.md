# Immediate returns and the order of reciprocal edges

Partial results on [A399492](https://lefttosolve.com/p/oeis-a399492). The upper growth bound is open. [Immediate.lean](Immediate.lean) is standalone in the pinned Mathlib project. It extends [Cut](Cut.md) (board #3369887), building on @Mikurox #3332451 and #3333100, Yu Masumoto's pair uniqueness and @gblacher2's sequence definition. See also [OEIS](https://oeis.org/A399492). The statements about limits below are paper consequences.

Use gaps starting at zero. At center $i$ write $(x,p,y)=(g_{i-1},g_i,g_{i+1})$, with dummy predecessor zero. Take $A=a(n+1)$, $M$ the sum of nonsingleton hit counts at centers $i<n$, and
$$
C(n,u)=4A+(u^2+u)(4+8n+4M).
$$
For a fixed row $p$ each incoming label $x$ and each outgoing label $y$ occurs at most once, by adjacent pair uniqueness. An incoming $x$ at $i$ is paired to an outgoing $x$ at $j$ in this row if both exist. Weight this pair by $x$. Call it backward if $j<i$, and immediate if $j=i$.

## A lower bound using only backward pairs

For any partition of $[0,n)$ into $k$ consecutive windows, let $B$ be the total weight of backward pairs with both centers in the same window. For each window $W$ let $S_W$ be the sum of its **distinct** incoming labels, counting each just once across all rows. For every natural $u$, oriented gives
$$
u\sum_W S_W \le uB+k[C(n,u)+2u(n+2)].
$$
In particular, if $m_W$ is the maximum number of visits to any one row in $W$, peak_stock implies
$$
u\sum_W m_W^2 \le 2uB+2k[C(n,u)+2u(n+2)]+un.
$$

For the proof take the last incoming occurrence $i$ of each $x$ in the window. If the reverse $j$ in its row is missing, charge the one-sided difference in [Cut](Cut.md). If $j\ge i$, the same label is incoming again at $j+2$. This forces $j$ to be among the last two centers of the window, costing at most $2(n+2)$ altogether. Every other label pays into $B$. This is last_back. The inequality follows by summing the window loss estimates. The row with $m_W$ visits supplies that many distinct nonnegative incoming labels, of total weight at least $m_W(m_W-1)/2$.

Consequently if $H=A/n^{3/2}\to\infty$ and $M=O(n^{3/2})$, choosing $u=\lceil\sqrt H\rceil$ gives
$$
B\ge\sum_W S_W-o(A)\ge \tfrac12\sum_W m_W^2-o(A)
$$
uniformly for $k=o(\sqrt H)$. In particular a row with frequency comparable to $\sqrt A$ forces backward mass of order $A$ on the full prefix. This says nothing comparable when the row energies are diffuse and the distinct-label sums are small.

## Two orientations of a short return

**skip_step** proves that the word $x,p,x$ forces the next gap to be exactly $p+1$. Indeed $p=x$ would repeat an adjacent pair. Between the queries at the two copies of $x$, no new hit of width $x$ can end at the intervening $p$. Its singleton is different and any longer sum exceeds $x$. At the last $x$ only its singleton is added.

Let $I$ count the weight of immediate centers with $i+2<n$ and $D=\sum_{i<n}g_{i-1}-I$ using the dummy convention. For any set $P$ of row labels let $w(P)$ sum incoming labels over rows in $P$. Then shift_weight gives
$$
w(P)\le w(P+1)+D.
$$
Move every eligible immediate center two places forward. Its incoming label is unchanged and its row increases by one. Thus the sum of all positive drops $[w(\{p\})-w(\{p+1\})]_+$ is at most $D$, by choosing the set of dropping rows. A tail set gives $f_n(p)^2\le2D+n$ (peak_rest). Theorem peak_displaced also gives $u f_n(p)^2\le 2u(R_*-I)+2kC(n,u)+un$, where $R_*$ is total within-window reciprocal weight. This difference includes any immediate contributions at the two excluded end positions.

## Separating backward pairs with a longer delay

For an outgoing center $j$ paired to incoming $i$, write $p=g_j$, $x=g_{j+1}$, $q=g_{j+2}$. Then
$$
q<p\quad\Longleftrightarrow\quad j+2<i
$$
by strict increase of the responses to $x$ (order_test). The equality $q=p$ means $j+2=i$ by pair uniqueness. In that case skip_step applied to $p,x,p$ forces $g_{j+3}=x+1$.

Let $F$ sum $x$ over $j<n$ with $q<p$ or $j+2\ge n$. Write $L$ for the full prefix cut, the weight of the rowwise symmetric differences. For **each** row $p$, nonloop gives
$$
\sum_{j<n,\ g_j=p,\ g_{j+2}\ne p}g_{j+1}\le 2F+L.
$$
Indeed, the outgoing mass from above $p$ plus the mass rising from $p$ fits into the incoming mass above $p$, apart from drops or end effects counted by $F$. Map $j$ to $j+2$ for this comparison. The incoming and outgoing totals above $p$ differ by at most $L$ (label_cut). Add at most $F$ for drops from $p$ itself.

If $B_{>2}$ counts backward pairs with $i-j>2$ in the whole prefix by weight, then $F\le B_{>2}+L+2(n+2)$ by order_test and the unmatched outgoing budget. Hence under the preceding growth and $M$ hypotheses, if $B_{>2}=o(A)$, every row with $f_n(p)^2\gg A$ has all but $o(A)$ of its outgoing weight in $p,x,p,x+1$ patterns. Here $L=o(A)$ follows from prefix_cut, and the outgoing weight of such a row is at least $f_n(p)(f_n(p)+1)/2$. The error is per row and cannot simply be summed over growing numbers of rows. Neither the long-delay hypothesis nor the required bound on $M$ has been established.

## A test using the difference counts at a single time

Write $r_m(d)$ for the number of pairs of vertices with difference $d$ through vertex $m$, inclusive. Fix $g_i=p$, $g_{i+1}=x>p$ and $0\le h<p$. Theorem flat_iff gives the equivalence
$$
(g_i,\ldots,g_{i+2h+2})=(p,x,p,x+1,p,\ldots,p,x+h,p)
\quad\Longleftrightarrow\quad
r_{i+1}(x+t)+2=p\quad(0\le t\le h).
$$
For $h=0$ the word is just $p,x,p$. All the counts on the right are taken **before** the first high gap $x$ is appended. This tests a whole run without generating its later gaps.

Indeed, appending $x$ adds exactly its singleton at width $x$. The response is $2+r_{i+1}(x)$. If it is $p$, the next gap is $x+1$ by skip_step. Appending $x,p$ changes no count at widths $x+1,\ldots,x+h$, since singletons are too small and the final two gaps at either endpoint sum to $x+p$. Induct starting two places later. At $h=p$ the doubletons begin to matter.

For a fixed $p$ consider starts $i<n$ with $i+2h<n$, $g_i=p$, $x=g_{i+1}>p$. Theorem flat_bound gives
$$
\sum_{\text{starts failing the count test}} x\le (h+1)(2F+L).
$$
A failure either breaks the first return to $p$, covered by nonloop, or gives a failure of length parameter $h-1$ two places later with larger weight $x+1$. The latter shift is injective. This estimate needs no sum over candidate widths.

For example, on a hypothetical subsequence with $A\gg n^2$, $M=O(n^{3/2})$ and $B_{>2}=o(A)$, a most frequent row has $f_n(p)\gg n$ by the energy identity. Its label tends to infinity by [Crowd](Crowd.md), and $p=O(\sqrt n)$ by the adjacent minimum bound in [Chains](Chains.lean) since at least half its distinct outputs are at least $f_n(p)/2$. Thus for some $h\to\infty$ with $h<p$ and $(h+1)(2F+L)=o(n^2)$, all but $o(n)$ visits in this row pass the test. Indeed at most $p$ outputs are too small and at most $2h$ starts too late. Any linear number of other failures would have quadratic weight by distinctness. This conditional paper deduction leaves open how to exclude so many constant intervals of the difference counts.

### The first discontinuity

At $h=p$, boundary_iff gives an exact replacement for the count test. The run through $x+p$ and its following $p$ occurs if and only if
$$
r_{i+1}(x+t)+2=p\quad(0\le t<p),\qquad
r_{i+1}(x+p)+4=p.
$$
Indeed the two doubletons $p,x$ and $x,p$ each contribute once at the endpoint. No other interval ending at those two new vertices has this width, by strict increase of the vertex sequence. Apply flat_iff with parameter $p-1$ two centers later. In particular the initial histogram must drop by exactly two, and this run requires $p\ge4$.

Theorem boundary_bound gives the same failure estimate $(p+1)(2F+L)$ for this corrected test, with $i+2p<n$, $g_i=p$, $g_{i+1}>p$. It uses one application of nonloop and the shifted flat_bound. To infer negligible exceptional weight from this estimate in a growing row requires $(p+1)(2F+L)=o(A)$, stronger than $F+L=o(A)$.
