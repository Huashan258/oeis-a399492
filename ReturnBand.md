# Response changes in a band of widths and a narrower upper-bound test

Partial results for [OEIS A399492](https://oeis.org/A399492), [Left to Solve](https://lefttosolve.com/p/oeis-a399492). **The conjectured upper bound remains open.** [ReturnBand.lean](ReturnBand.lean) verifies the finite estimates and the conditional reduction on the original recurrence. The limit statements here are paper deductions.

The sequence definition follows @gblacher2. This uses adjacent uniqueness credited to Yu Masumoto, the reciprocal edges studied by @Mikurox (#3332451 and #3333100), and our [Cut](Cut.md), [Immediate](Immediate.md), [Density](Density.md), [Overlap](Overlap.md) and [Chains](Chains.lean) arguments. The new step counts changes in the responses to a whole interval of widths between two queries, then applies this count to the actual two-step changes across a large gap.

## Main estimate

Let $g_i=a(i+1)-a(i)$, $f_n(p)=\#\{i<n:g_i=p\}$, $A=a(n)$ and $E=\sum_p f_n(p)^2$. Let $w_i$ count the nonsingleton blocks of sum $g_i$ through gap $i$, $L=\sum_{i<n}w_i$ and $P=\sum_{i<n}(10w_i-9g_i)_+$. Thus $g_{i+1}=2+f_i(g_i)+w_i$, and $2a(n+1)=2+3n+E+2L$.

Weight changes of the flanking labels by the gap between them. Write
$$
J_d=\sum_{i<n:\ |g_{i+2}-g_i|\ge d}g_{i+1}.
$$
For natural parameters $n\le kt$, $t+1\le S^2$, $E(18L+42n+12)\le C^2$, **weighted_jumps** proves
$$
dJ_d\le d(kC+2n+L)+8SE+7(n+k)n. \tag{1}
$$
There is no restriction on which rows are frequent, or on the direction of a change.

In particular, along any subsequence with $A/n^{3/2}\to\infty$ and $L=o(A)$, for every fixed $\epsilon>0$,
$$
J_{\lceil\epsilon\sqrt n\rceil}=o(A).
$$
Indeed $E=O(A)$ and the least admissible $C$ is $o(A)$. Take $k$ fixed, $t=\lceil n/k\rceil$, $S=\lceil\sqrt{t+1}\rceil$. Divide (1) by $dA$, take the limsup, then let $k$ tend to infinity. The same conclusion holds with $P=o(A)$ in place of $L=o(A)$ by the quadratic estimate in [Chains](Chains.lean). This concerns the **weight** of the changes. It does not require that every individual change is small.

For a quantitative example, if $A\gg n^2$ and $L=O(n^{3/2})$, take $k=\lceil n^{1/6}\rceil$ to get $J_{\lceil\epsilon\sqrt n\rceil}=O_\epsilon(n^{23/12})$. More generally if $A/n^{3/2}\to\infty$ and $L=o(A)$, the same reasoning works at $d=z\sqrt n$ (rounded up) for $0<z\le1$ whenever
$$
((L+n)/A)^{1/4}+n^{3/2}/A=o(z).
$$
Choose $z^{-2}\ll k\ll\sqrt{A/(L+n)}$ with both ratios tending to infinity in the indicated direction. Then $k=o(n)$ by the elementary quadratic bound.

## Counting new representations

The response at width $x$ is one plus its number of positive vertex differences at the query time. Between successive queries at gap indices $i<j$ of that width, all new hits lie inside gaps $i+1,\dots,j$. A new hit cannot include gap $i$ because that gap already has size $x$. This observation also works for nonconsecutive queries.

**Single width.** Take $x\le 2D$ and a finite set $S_0$ of $m$ labels. Mark as exceptional every gap at most $D$ in that interval which is outside $S_0$ or which has a neighbor at most $D$ (using the full sequence). If there are $B$ exceptional positions, **return_band** gives
$$
g_{j+1}-g_{i+1}\le \#\{i<h\le j:g_h=x\}+m^2+2m+2B.
$$
Each exceptional endpoint costs at most one match at either end. A remaining nonsingleton block must have exactly one gap above $D$ and at most one smaller gap at either end. Code those ends by their labels, padding with zero. The two labels, not both zero, and $x$ determine the first two gaps. Adjacent uniqueness determines the block. For consecutive queries with $B=0$ the increase is therefore at most $(m+1)^2$.

**Many widths.** Let $I=[l,r]$ be an integer interval. Choose distinct widths $x\in[b,b+M]$ and for each width two queries whose newly counted blocks lie inside $I$ (in delay the indices satisfy $l\le i_x+1$, $j_x\le r$). For $D\ge M$ let $W$ count $i\in I$ with $s_i=g_i+g_{i+1}\le D$. For $S>0$, $S^2\ge W$, **delay** gives
$$
\sum_x(g_{j_x+1}-g_{i_x+1})_+\le 8MS+7|I|. \tag{2}
$$
The leading term uses the **breadth** $M$ even when $b$ is very large.

For a nonsingleton block of vertex endpoints $u,v$, compare $s_u$ and $s_{v-2}$ and charge the smaller one. With a fixed charged index $i$ and orientation, all opposite endpoints are in a coordinate interval of length $M$. Their two-gap spans have length at least $s_i$. At most two spans may protrude at the boundary, after which the total length is at most $2M$ by overlap multiplicity. Thus the count is at most $\lfloor 2M/s_i\rfloor+2$ (clipped). Summing the floor over the $W$ small spans costs at most $4MS$ by splitting at $S$ and using at most $s$ ordered pairs per sum $s$. Larger spans cost at most one each. Use both orientations and add at most $|I|$ singletons. The Lean steps are subsetCost, orientedSlice, band_pack and band_all.

**Timing consequence.** For $p<q$, $b>0$, $f_l(p)\le b$ and $b+M\le\min(f_n(p),f_r(q))$, **window_delay** gives
$$
(M-3H)_+(q-p)\le 8MS+7|I|.
$$
Here $H^2$ bounds the three row slacks at $(l,p),(n,p),(r,q)$ defined below. All but $3H$ of the integer widths in $[b,b+M)$ occur before both labels, with the arrival at $p$ at or after $l$ and that at $q$ before $r$. The order follows from strict increase of responses at a fixed input. In particular if $l\le r\le n$, $L=o(n^2)$, $M\gg n$ and $q-p\ge c\sqrt n$ for fixed $c>0$, then $W\ge(c^2/64-o(1))n$ by taking the least positive $S$ allowed in (2). This forces many short two-gap spans specifically in the intervening window.

## From widths to the trajectory

For row $p$ at time $t$, let $R_t(p)$ be the distinct predecessor labels at visits before $t$, with predecessor zero at index zero. The slack
$$
e_t(p)=2\sum_{x\in R_t(p)}(x+1)-f_t(p)^2
$$
is nonnegative and has sum at most $2L_t+5t+2$ over any rows. Each directional difference between $R_t(p)$ and $[0,f_t(p))$ has size at most $\sqrt{e_t(p)}$. Adjoin the missing labels, apply the triangular minimum to the enlarged set, and retain the square of the number adjoined (holes_square).

Consider a window of input indices $[l,r)$, with $c_p=f_r(p)-f_l(p)$ visits to $p$. Each such visit emits a distinct $x=g_{i+1}>f_l(p)$. Exclude the following cases.

1. Outputs $x\ge f_r(p)$. Their count squared is at most $4c_p+2\sum_{i\text{ in row and window}} w_i$, since the associated positive integers $f_r(p)-f_i(p)$ are distinct and at most $2+w_i$.
2. Widths missing from $R_r(p)$ below $f_r(p)$, or already in $R_l(p)$ at or above $f_l(p)$.

Let $B_p$ be the sum of these three exceptional counts. For each remaining width, there is a query of $x$ giving $p$ in the window of destination indices, and another giving $g_{i+2}$ immediately after the emission. Apply (2) to this pair in chronological order. Taking $D=r-l$, the width band has breadth $c_p\le D$. Hence **jump_local** bounds the number $N_p$ of jumps of size at least $d$ from the row by
$$
dN_p\le d B_p+8c_p S+7(r-l+1).
$$
The estimates above give $\sum B_p^2\le18L+42n+12$. Therefore $\sum f_n(p)B_p\le C$. Weight the row inequality by $f_n(p)$, using $g_{i+1}\le f_n(p)+2+w_i$ in the jump sum. Partition the prefix into at most $k$ windows of length at most $t$. The $c_p$ terms sum with these weights to $E$. This gives (1).

## A narrower sufficient condition, checked in Lean

Let $F_0=1$, $F_{h+1}=4F_h^2$. Fix positive integers $h,b,v$, set $u=2hF_h$ and
$$
d=128u\left(\left\lfloor\frac{\lfloor\sqrt n\rfloor}{128uv}\right\rfloor+1\right).
$$
Thus $d/\sqrt n\to1/v$. For each start $i<n$ take the [Chains](Chains.lean) contribution
$$
c_i=\left(\min_{0\le j\le h}g_{i+2j}-b\sum_{t<2h}\min(g_{i+t},g_{i+t+1})\right)_+.
$$
Keep this contribution only if for each $0\le j<h$ with $s=i+2j+1<n$ one has $|g_{s+2}-g_s|<d$. Write $R$ for the sum retained. This describes the Lean subtraction exactly. A failed test subtracts at least $g_{s+1}\ge c_i$ (retained_near). For $b\ge1$, positive contributions already require the odd positions inside the chain to be small relative to the even heights.

For $n\ge1$, $s=\lfloor\sqrt n\rfloor+1$ and $Z=$ refinedConstant $h\ b\ 0\ v$, **unconditional_reduction** proves
$$
a(n)\le 4F_h R +2Zns+(18Z+2)^2[4P+125(n+1)s].
$$
The proof takes $k=(128uv)^2$ in (1) and absorbs the jump loss using the energy identity. Over all starts, removing contributions costs at most $hJ_d$ (restore). Finally the earlier basic inequality in Chains absorbs the remaining multiple of $L$.

Consequently it suffices to show $P,R=O(n^{3/2})$ for **one** fixed choice of positive $h,b,v$ (retained_reduction). These estimates are open. On any subsequence with $a(n)/n^{3/2}\to\infty$ and $P=o(a(n))$, the displayed inequality forces $\liminf R/a(n)\ge1/(4F_h)$ for **every** such fixed choice. In particular the lower fraction is independent of how small the tolerated change $1/v$ is made. This leaves both near-constant flanking labels and the case of large $P$ to be addressed.

## Concentration of the low labels in long runs

Here is a further **paper consequence** of active_diameter. It refines the [previous long-run argument](README.md#lag-two-variation-and-growing-chains) by locating the low labels within a short interval. The counting and asymptotic assembly in this section are not formalized.

Fix $0<\delta\le1/2$, $0<\gamma<\delta/4$, $0<\alpha\le1$ and $\epsilon>0$. Suppose $L_n=O(n^{2-\delta})$ along a subsequence. There is a constant $c>0$ such that for sufficiently large $n$ on it, all but at most $\epsilon n$ starts $i<n$ with $g_{i+1}\ge\alpha n$ have the following property. Set $h=\lfloor c n^{\delta-4\gamma}\rfloor$. For $0\le j\le h$ we have $i+2j<n$ and

* all $g_{i+2j+1}\ge\alpha n/2$,
* the $g_{i+2j}$ belong to a set of at most $\lceil4/\alpha\rceil$ labels, all $O_\alpha(\sqrt n)$, whose diameter is $O(n^{1/2-\gamma})$.

The interval of low labels may depend on the start. The number of starts is an absolute exception bound, so the result is useful when there are linearly many high gaps. For example, under $a(n)\gg n^2$ and $P=O(n^{3/2})$, the quadratic inequality in Chains gives $L_n=O(n^{7/4})$. With $\delta=1/4$ and $\gamma=1/32$ there are then $\Omega(n)$ starts with $\Omega(n^{1/8})$ high gaps and low-label diameter $O(n^{15/32})$. Indeed $g_{i+1}\le n+1$ guarantees linearly many starts above a sufficiently small fixed $\alpha n$. Neither quadratic growth nor this bound on $P$ is assumed in the original problem.

### Proof

Partition $[0,n)$ into integer windows $[l,r)$ of length at most $T=\lfloor n^{1-2\gamma}\rfloor$, using $\lceil n/T\rceil$ windows. Put $m=\lceil4/\alpha\rceil$ and $U=\{p:f_n(p)\ge\alpha n/4\}$, so $|U|\le m$. By [weighted_frequency](Moment.lean), $\sum_p p f_n(p)^2=O(n^{5/2})$, hence every label in $U$ is $O_\alpha(\sqrt n)$.

Take $\tau=\lfloor\eta T\rfloor$ with $\eta>0$ small and fixed. In each window discard high starts whose height $x=g_{i+1}$ lies within $(3m+5)\tau$ of any boundary rank $f_l(p)$ or $f_r(p)$ for $p\in U$, **when the generating label belongs to $U$**. Each generating label emits distinct outputs. This costs at most
$$
\lceil n/T\rceil\, 2m^2(2(3m+5)\tau+1)
$$
starts, at most $\epsilon n/3$ for small enough $\eta$ and large $n$.

Call $s$ faulty if $w_s>\tau$ or $|g_{s+1}-g_{s-1}|>\tau$ with dummy $g_{-1}=0$. By [variation](Variation.lean), the sum of the squared differences is $O(n^{3-\delta})$. So there are $O_\eta(n^{1-\delta+4\gamma})$ faults, including the $O(L_n/\tau)$ excess-count faults. Discard starts for which the next $2h+1$ input positions starting at $i$ meet a fault or do not lie in the same window. Their number is bounded by $(2h+1)$ times the number of faults plus $2h\lceil n/T\rceil$, at most $2\epsilon n/3$ by taking $c$ small after fixing $\eta$. Here $h=o(\tau)$.

For a remaining start put $x_j=g_{i+2j+1}$. Consecutive heights differ by at most $\tau$. Whenever $x_j\ge\alpha n/2$, its generating label is in $U$ by the output formula. On any initial segment above this threshold the heights generated by each one label have diameter at most $2h+\tau\le2\tau$, by the rank formula and the fault exclusion. A list with consecutive changes at most $\tau$ lying in at most $m$ such intervals has total diameter at most $3m\tau$, by joining consecutive intersecting or adjacent intervals with gaps at most $\tau$. Since $x_0\ge\alpha n$ and $\tau=o(n)$, a first drop below $\alpha n/2$ is impossible.

For every generating label $p$ in the run, some rank $f_{i+2j}(p)$ lies within $(3m+2)\tau$ of $x_0$. The excluded boundary strips thus imply $f_l(p)\le x_0-\tau$ and $f_r(p)\ge x_0$. In particular every label crosses the **same** rank interval. Apply active_diameter to each pair with $b=x_0-\tau$, $M=\tau$, $S=\lceil\sqrt{T+1}\rceil$ and $H=\lceil\sqrt{2L_r+5r+2}\rceil$. We have $6H\le M$ eventually because $H=O(n^{1-\delta/2})=o(T)$, and $r-l+1\le SM$. The resulting diameter bound $30S$ proves the claim.
