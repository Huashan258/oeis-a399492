# Translated triples and a quadratic upper bound

A partial result on [OEIS A399492](https://oeis.org/A399492) for [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The upper bound of order $n^{3/2}$ remains open.

* **Lean theorem.** [Triple.lean](Triple.lean), one_sixth, proves for every natural $n$
$$
a(n)\le\frac{n^2}{6}+2977955840\,n^{23/12}.
$$
* **Paper consequence.** Section 4 gives $\limsup a(n)/n^2\le363/2312$ (about $0.15701$). The interval counting and limit argument in that section have not been formalized. The finite estimates and the last scalar optimization are checked.

These improve the leading coefficient from [Shift.md](Shift.md), board #3283931. The large error constant and weaker error exponent make the new explicit bound useful only asymptotically. The starting points are @gblacher2's sequence definition, @Mikurox's adjacent-sum estimates (#3237079, #3240401), and [alchemist2014's shift argument](https://github.com/alchemist2014/left-to-solve-research/blob/f5616ccae3970b1259a4a3de9eea08ce9fc535ac/number/A399492.md).

## 1. Count translations across many differences

Let $g_i=a(i+1)-a(i)$, and let $r_n(d)$ count the pairs of vertices of indices $0\le i<j\le n$ at difference $d$. Thus $g_{i+1}=1+r_{i+1}(g_i)$. The outputs from repeated occurrences of the same gap increase strictly. In particular $(g_i,g_{i+1})$ determines $i$.

Fix $k\ge1$. Write $C_d$ for the number of $i<n$ such that $a(i),a(i+1),a(i+2)$ all translate by $d$ into the first $n+1$ vertices, and both successive **index** distances in the translated triple are strictly less than $k$. For $S\ge1$, $S^2\ge n$, triple_energy gives
$$
\left(\sum_{d=0}^n C_d\right)^2
\le n\big(2(2n+1+8nS)+n+1\big) k^2.
$$

For each source index $i$, take two successful shifts $d,e\in[0,n]$. Record the two translated middle indices $y,z$, the left index distance for the first copy, and the right index distance for the second. Calling those distances $b,c$, we recover
$$g_i=a(y)-a(y-b),\qquad g_{i+1}=a(z+c)-a(z).$$
This recovers $i$ by adjacent uniqueness and then both shifts. The two middle vertices are at distance at most $n$ from one another. By countBound from [Moment.lean](Moment.lean) there are at most $2(2n+1+8nS)+n+1$ ordered pairs of such vertices, including the diagonal. This bounds the sum of squares of the numbers of shifts per source. Cauchy-Schwarz gives the claim.

**A stronger form.** The proof only uses a translated left edge for the first shift and a translated right edge for the second. Let $A_i$ count shifts $0\le d\le n$ translating the pair at $i,i+1$ into the prefix with target index jump less than $k$. The Lean theorem neighboring_pairs proves
$$
\sum_{i<n} A_i A_{i+1}\le \big(2(2n+1+8nS)+n+1\big) k^2.
$$
No common shift is required. For example, take $k=\lceil n^{1/12}\rceil$. The positions with $A_i\ge n^{5/12}$ have only $O(n^{5/6})$ adjacent pairs. After removing that many positions the remaining edges have disjoint interiors and share no vertices. This sparsity conclusion is a paper deduction.

## 2. A bound for many high inputs

Call gaps at most $D$ low. Among transitions $g_i\to g_{i+1}$ for $0\le i<n$, write $W,U,V$ for the counts low-to-low, low-to-high and high-to-high, respectively. Then $W+2U+V=n+O(1)$. Use positive integers $b,k,D$ and write $s_d$ for the number of matches of difference $d$ using fewer than $b$ gaps. The theorem high_cost gives for $d\le n$
$$
3r_n(d)\le 2W+6+C_d+3s_d+2n/k+60(n+3)^2/(bD).
$$

For a match with source $i$, restrict first to those with $g_i+g_{i+1}+g_{i+2}+g_{i+3}<D$. Their source set $X$ and its translates by one and two indices are contained in the low-to-low starts below $n+3$, a set of size at most $W+3$. Each $i\in X$ with a missing successor or second successor can be charged to that missing index, at most twice per index. Otherwise we have three translated vertices. Each index jump at least $k$ between translated neighbors belongs to at most two triples. The jumps for distinct consecutive source pairs have disjoint interiors by order, so at most $n/k$ are large. This proves the restricted count by source_cover and leap_bound.

The discarded matches are short or each pays at least $D$ at each of at least $b$ cuts. The proof of sparse_fence uses the four source offsets. At a given cut the crossing sources lie within a coordinate interval of width $d$. Their gaps at any given offset have disjoint interiors and fit in an interval of width at most $5(n+3)$ by the elementary gap bound. This proves the remaining error term.

Let $f_n(d)$ be the input frequency. By single_budget, $d f_n(d)\le 2n+1+8nS$, and $\sum s_d\le nb$. Hence the terms $C_d+3s_d$ queried at high inputs cost in total at most
$$
(2n+1+8nS)\big(\sum_{d=0}^n C_d+3nb\big)/D.
$$
Use $t=\lceil(n+1)^{1/12}\rceil$, $b=t^3$, $k=t$, $D=t^{11}$, $S=t^6$. With these choices, excess_total implies
$$
\sum_{i<n,\ g_i>D,\ g_{i+1}>D}(3g_{i+1}-2W)_+=O(n^{23/12}).
$$

## 3. Adding the isolated peaks

A low input has a response at most one plus the number of low gaps through that input, since every matching block ends in a low gap. At the $j$-th low-to-high transition, with $j$ starting at one, this costs at most $1+W+j$. Together with section 2 the main term is bounded by
$$
\frac23 WV+WU+\frac12 U^2\le (W+2U+V)^2/6.
$$
After multiplication by six the slack is $(W-V-U)^2+2UV$. This handles isolated highs as well as consecutive highs. See envelope, payment and main_bound. The theorem scale_bound gives $6a(n+1)\le(n+1)^2+2130t^{23}$ for any positive $t$ with $n\le t^{12}$. Rounding up the twelfth root gives one_sixth.

## 4. A smaller coefficient on paper

### Low inputs

The Lean theorem low_shift counts matches for a fixed $d\le D$ through vertex $m$. Write $L_m$ for the number of low gaps before $m$ and $U_m$ for the low-to-high count among the first $m$ transitions. It gives
$$4r_m(d)\le3L_m+U_m+2.$$
Indeed the source positions and the terminal gap positions are both low. Use the three missing-position charges from [Shift.md](Shift.md). A missing source $i+1$ outside the low set costs a low-to-high transition or the terminal boundary. For a match $(i,j)$, if $i+1$ is a source, its target lies after $j$. Thus $g_j$ is low, so a missing target $j+1$ uses a low terminal gap. After an alignment, a missing source $i+2$ is also low unless $j=i+1$. That exception forces $g_i=g_{i+1}=d$, possible at most once. Summation in launch_total bounds low-to-high outputs by
$$
(3W+10)U/4+U^2/2.
$$

### How many labels can give large responses in a narrow interval?

Take a subsequence attaining the limsup, passing to a further subsequence with $(W,U,V)/n\to(w,u,v)$. Thus $w+2u+v=1$ and set $c=2w/3$. For any interval of positive differences of length $\lambda n$ in $[0,n+1]$, the sum of $1+r_n(d)$ over its integer points is at most
$$
\big(2\sqrt{2w}\,\lambda+o(1)\big)n^{3/2}. \tag{1}
$$

To see this, partition the coordinate line into half-open bins of width $B=n^{3/4}$ with occupancies $m_j$. Within a bin the sum of the two-gap spans $s_i=g_i+g_{i+1}$ wholly inside the bin is at most $2B$. Cauchy-Schwarz bounds $(m_j-2)_+^2$ by $2B$ times the reciprocal sum over these spans. Summing and using $m_j^2\le(m_j-2)_+^2+4m_j$ gives
$$
\sum m_j^2\le 4(n+1)+2B\sum_{i=0}^{n-2}1/s_i.
$$
Spans with a high gap cost at most $n/D$. The other at most $W$ spans contain at most $s-1$ copies of any sum $s$, by adjacent uniqueness. Filling the smallest available sums first gives reciprocal sum at most $\sqrt{2W}+O(1)$, since all sums through $h$ have capacity $h(h-1)/2$ and each level costs at most one. For any fixed bin displacement $z$, $\sum_j m_jm_{j+z}\le\sum m_j^2$. There are at most $\lambda n/B+3$ displacements. Including the additive ones proves (1).

### Consecutive high outputs

If $w=0$, section 2 and launch_total give an upper coefficient at most $1/8$. Otherwise let $Y$ be the list of high-to-high outputs at their original positions, divided by $n$. Section 2 gives $\sum_{y\in Y}(y-c)_+=o(n)$. For $0<x\le1/4$, let $B_n(x)$ count entries below $c(1-x)$. For fixed $\eta>0$ only $o(n)$ entries exceed $c+\eta$.

The high-to-high transitions form at most $U+1$ runs. Hence there are at least $V-2(U+1)-3B_n(x)-o(n)$ consecutive triples of their outputs inside $[c(1-x),c+\eta]$ after normalization. For each such triple the first two original labels both have final response budget $1+r_n(d)\ge nc(1-x)$, by their respective successors. The ordered pair determines its position. By (1) there are at most
$$
\left(\frac{2\sqrt{2w}(cx+\eta)}{c(1-x)}+o(1)\right)\sqrt n
$$
possible labels. Square this count, divide by $n$ and then let $\eta$ decrease to zero. The result is
$$
\liminf B_n(x)/n\ge\tfrac13\left(v-2u-8w x^2/(1-x)^2\right).
$$
Integrating the deficit (or taking lower Riemann sums since $B_n$ decreases) and using $(1-x)^{-2}\le16/9$ on this interval gives
$$
\liminf\frac1n\sum_{y\in Y}(c-y)_+
\ge \frac c3\left(\frac{v-2u}{4}-\frac{2w}{27}\right).
$$
Low outputs contribute $o(n^2)$. Adding the low-to-high bound, the coefficient is at most
$$
\frac{11}{18}wv+\frac{31}{36}wu+\frac12 u^2+\frac4{243}w^2
\le \frac{363}{2312}.
$$
The last inequality is checked by optimize. For fixed $w$ the expression is convex in $u$ with $v=1-w-2u$. The two endpoint maxima are $363/2312$ and $2755/17984$. The interval estimate and passage to limits in this section remain paper arguments.
