# Localizing reciprocal transitions in arbitrary intervals

Partial results for [OEIS A399492](https://oeis.org/A399492) on [Left to Solve](https://lefttosolve.com/p/oeis-a399492). This develops the reciprocal-edge approach in @Mikurox's notes #3332451 and #3333100. The new estimate bounds how much reciprocal mass can cross **any specified cut**. It applies to arbitrary partitions chosen after seeing the gaps. The conjectured exponent remains open.

[Cut.lean](Cut.lean) verifies the finite inequalities through the margin test, directly on the original sequence definition credited to @gblacher2. The lag interpretation and asymptotic consequences below are paper deductions. No numerical tests are used.

## Setup

Let $g_i=a(i+1)-a(i)$, $A=a(n+1)$ and $M=\sum_{i<n}W_i$, where $W_i$ counts representations of $g_i$ by at least two consecutive gaps ending by vertex $i+1$. For each center $0\le i<n$ take the triple
$$
(x_i,p_i,y_i)=(g_{i-1},g_i,g_{i+1}),
$$
with $x_0=0$. Over a center interval $J=[t,n)$ and a label $p$, let $S_p$ and $T_p$ be the sets of left and right labels at centers with $p_i=p$. Each side has distinct labels by adjacent pair uniqueness. Write $w(S)=\sum_{x\in S}x$ and define
$$
D(t,n)=\sum_p w(S_p\triangle T_p),\qquad
R(t,n)=\sum_p w(S_p\cap T_p).
$$
Thus a contribution $x$ to $R$ requires both $x\to p$ and $p\to x$ with their **centers at $p$** in the interval. Both time orders and the same center are allowed.

## Finite bounds

For any natural $u$, put $B_n=2+4n+2M$. The theorems prefix_cut, window_cut and localize give
$$
uD(0,n)\le 2A+(u^2+u)B_n,\qquad
D(t,n)\le D(0,t)+D(0,n),
$$
$$
uD(t,n)\le 4A+2(u^2+u)B_n.
$$

For a partition $0=b_0\le\cdots\le b_k=n$ write $R_*=\sum_{j<k}R(b_j,b_{j+1})$ and $I=\sum_{i<n}x_i$. Theorem partition_bound gives
$$
uI\le uR_*+k(4A+2(u^2+u)B_n).
$$
Here $I=a(n-1)$ for $n\ge1$ and $A-I\le2n+1$. In particular, for $k,d\ge1$, if $dR_*+A\le dA+V$, theorem margin gives
$$
4A\le8V+8d(2n+1)+2((8dk)^2+8dk)B_n.
$$
One may choose a different partition for each prefix. A bound $M=O(n^{3/2})$ and the existence of such partitions with bounded $k,d$ and $V=O(n^{3/2})$ would suffice for growth. Neither hypothesis is proved here.

## Why a cut is inexpensive

Fix a prefix and one label. Write $|S|=|T|=f$, $r=|S\setminus T|$, and $H=w(S)+w(T)+f-f^2$. The union and intersection have sizes $f+r$ and $f-r$. Any $m$ distinct nonnegative integers sum to at least $m(m-1)/2$. Applying this to both sets gives $r^2\le H$. Applying it just to the intersection gives
$$
w(S\triangle T)\le H+2fr.
$$
Consequently $u w(S\triangle T)\le f^2+(u^2+u)H$ by $2ufr\le f^2+u^2r^2$. This is row_cut. The union step controls the **square** of the number of unpaired labels without a separate classification of their heights.

Summing over rows, both side masses are at most $A$. The exact recurrence identity from the earlier work in this repository is $2A=2+3n+\sum_p f_p^2+2M$. Hence $\sum H\le B_n$. For an arbitrary interval, its left and right sets are differences of prefix sets by injectivity. Any discrepancy belongs to a discrepancy at one of the two cuts. This proves the interval estimate. Sum the incoming mass over the partition and use monotonicity of the prefix budgets. For the final margin bound take $u=8dk$.

## Consequences for time separation

For each shared pair $(p,x)$ in the full prefix, let $i,j$ be its unique incoming and outgoing centers. At each integer cut $s$ with $\min(i,j)<s\le\max(i,j)$ it contributes $x$ to $D(0,s)$. Therefore
$$
\sum_{(p,x)\ \mathrm{shared}} x|i-j|
\le \sum_{s=1}^n D(0,s)
\ll n(\sqrt{AB_n}+B_n),
$$
by choosing $u=\max(1,\lceil\sqrt{A/B_n}\rceil)$.

In particular, along any subsequence with $A/n^{3/2}\to\infty$ and $M=O(n^{3/2})$, put $H_n=A/n^{3/2}$. For **every** partition with $k=o(\sqrt{H_n})$, $R_*/A\to1$ uniformly. The lag sum divided by $A$ is $O(n/\sqrt{H_n})$. Equal blocks with $k\to\infty$ in this range thus force almost all incoming mass to have a reverse in the same sublinear window. The argument needs no estimate on the distribution of $M$ between windows.

If one also uses the far-edge result in @Mikurox #3332451, then for each fixed $B$ the same conclusion holds after restricting to $x>Bp$. Indeed that result gives global far reciprocal mass $A-o(A)$ in the stated regime, and the partition loses only $o(A)$ of all shared mass. The center convention differs at a boundary by at most $O(n)$ globally. This last corollary relies on the cited result and is separate from the standalone Lean bounds.

The estimate still allows all reverses to occur at nearby times. It supplies no fixed deficit against those local reverses, and says little when $M$ is comparable to $A$.
