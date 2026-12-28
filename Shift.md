# A quadratic upper bound with leading coefficient 3/16

Partial result for [OEIS A399492](https://oeis.org/A399492) on [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The target $a(n)=O(n^{3/2})$ is open. The standalone file [Shift.lean](Shift.lean) checks the following inequality for every natural $n$ in three_sixteenths.

$$
a(n)\le \frac{3}{16}n^2 + 13664256\,n^{15/8}.
$$

In particular $\limsup a(n)/n^2\le 3/16$. The explicit error constant is large. For finite bounds use product_bound below, or the independent area_sqrt estimate $640a(n)\le213n^2+6400n(\lfloor\sqrt n\rfloor+1)$.

## Setup and attribution

Write $g_i=a(i+1)-a(i)$ for $i\ge0$. Let $H_m(d)$ consist of the pairs $0\le u<v\le m$ with $a(v)-a(u)=d$. Put $r_m(d)=|H_m(d)|$. Then $g_0=1$ and $g_{i+1}=1+r_{i+1}(g_i)$. Equal inputs give strictly increasing outputs, since at least the new singleton match is added (row). Thus no ordered adjacent gap pair occurs twice.

[Alchemist2014's argument](https://github.com/alchemist2014/left-to-solve-research/blob/f5616ccae3970b1259a4a3de9eea08ce9fc535ac/number/A399492.md) bounds the multiplicity by $(4N-2)/5$ among $N$ vertices, giving a quadratic coefficient $2/5$. Its analysis of aligned transitions motivates the first step here. The sequence code follows @gblacher2. The short-match budget reuses [Moment.lean](Moment.lean) and is related to @Mikurox, board #3237079 and #3240401.

## 1. A missing source after an alignment

Any subset $T$ of $H_m(d)$ has distinct sources and distinct targets, in the same order. Write $X,Y$ for their respective sets. Suppose a set $U$ contains $u,u+1,u+2,v,v+1$ for each $(u,v)\in T$. Then **local_shift** gives
$$4|T|\le3|U|.$$

For each match use the first applicable case.

* If $u+1\notin X$, charge that missing source.
* Otherwise if $v+1\notin Y$, charge that missing target.
* Otherwise $(u+1,v+1)$ is a match by order. Hence $g_u=g_v$ and $g_{u+1}<g_{v+1}$. The point $a(u+2)+d$ lies strictly between $a(v+1)$ and $a(v+2)$. Charge the missing source $u+2$.

Each case is injective separately, giving $|T|\le2(|U|-|T|)+(|U|-|T|)$. On the full set the possibly out-of-range charge $v+1$ is used only if a later source exists. The third case likewise has $u+2\le m$. This proves **shift_bound**, $4r_m(d)\le3(m+1)$.

## 2. Long matches can be charged to low positions

Fix integers $k,D\ge1$. Call index $i$ low when $g_i\le D$. Let $L_m$ count low positions $i<m$. Write $s_m(d)$ for the number of matches of length $v-u<k$.

For $d\le m+3$ the theorem **long_payment** gives
$$
4r_m(d)\le3L_m+9+4s_m(d)+\frac{100(m+3)^2}{kD}.
$$
Indeed put $F(u,v)=g_u+g_{u+1}+g_{u+2}+g_v+g_{v+1}$. Matches with $F<D$ satisfy the local inequality with $U$ the low positions below $m+3$. The other long matches each contribute at least $kD$ when their cost $F$ is counted at every cut $u\le y<v$.

For fixed $y$, all crossing sources have coordinates between $a(y)-d$ and $a(y)$, and all targets lie between $a(y)$ and $a(y)+d$. For any one of the five offsets the indices are distinct. The gap intervals at those indices have disjoint interiors and fit in a common interval of length at most $2d+3(m+3)$, using the elementary gap bound $g_i\le i+1$ (or jump_three). The five sums cost at most $25(m+3)$ per cut. This proves **sparse_fence** and the displayed estimate. The use of the extra two neighboring source positions is essential for the local argument.

## 3. Control of short matches queried at high inputs

Take $S\ge1$ with $n\le S^2$. Let $f_n(d)$ count gaps equal to $d$ among the first $n$. Distinct predecessors of those occurrences, using a dummy zero for the first gap, have responses at least $d$ when evaluated through time $n$. They lie in $[0,n]$. By countBound and single_budget,
$$
d f_n(d)\le\sum_{j=0}^n(1+r_n(j))\le2n+1+8nS.
$$
Since at most $nk$ short blocks occur in all, **total_short** gives
$$
D\sum_{i<n,\ g_i>D}s_n(g_i)\le(2n+1+8nS)nk.
$$

## 4. Accounting for isolated highs as well as runs

Let $H_i=i-L_i$ count high positions below $i$ (distinct from the match set $H_i(d)$). Use the potential $B_i=H_{i+1}L_i$. For the transition $g_i\to g_{i+1}$ the increase $B_{i+1}-B_i$ is at least

| Next gap | Current gap | Increase at least |
|---|---|---|
| low | either | $0$ |
| high | low | $i+1$ |
| high | high | $L_i$ |

This is **grow_pot**. In the second case apply shift_bound to the response. In the third use long_payment and $L_{i+1}=L_i$. A low output costs at most $D$. In all cases
$$
4g_{i+1}\le 3(B_{i+1}-B_i)+4D+16+
4\mathbf 1_{g_i>D}s_n(g_i)+100(n+3)^2/(kD)
$$
for $i<n$. Since $4B_n\le(n+1)^2$, summation including $g_0=1$ gives **product_bound**,
$$
16a(n+1)\le 3(n+1)^2+16+n(16D+64)
+\frac{16(2n+1+8nS)nk}{D}
+\frac{400n(n+3)^2}{kD}.
$$
Set $t=\lceil(n+1)^{1/8}\rceil$, $S=t^4$, $D=t^7$, $k=t^2$. The error is at most $6672t^{15}$ by eighth_scale. Bounding $t$ by twice the eighth root proves the stated result. Reducing the leading quadratic term to a lower order remains necessary.
