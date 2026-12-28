# Translated difference counts and small gaps in finite time

For the [step-echo problem](https://lefttosolve.com/p/oeis-a399492). The target upper bound on the sum of the gaps remains open. We give two unconditional consequences on paper.

- Each fixed positive fraction of the prefix taken as a consecutive interval contains a gap $O(\sqrt{n\log n})$. The constant may depend on the fraction.
- Among the first $n$ gaps, at least $\Omega(n/\log^2 n)$ gaps are $O(\sqrt{n\log n})$, with absolute constants.

The interval theorem and the count theorem are separate. The second bound counts occurrences, allowing repetition. The estimates involving logarithms below are paper arguments. The finite ingredients identified by theorem name were checked in [Strips.lean](Strips.lean).

## Notation and sources

Use $g_i=a(i+1)-a(i)$ for $i\ge0$, and let $R_t(p)$ be **one plus** the number of differences of width $p$ among $a(0),\ldots,a(t)$ with strictly ordered indices. Then $g_{i+1}=R_{i+1}(g_i)$. Repeated inputs have strictly increasing outputs. In particular ordered adjacent pairs never repeat, and $1\le g_i\le i+1$.

We use the adjacent-pair counting method discussed by @Mikurox in Left to Solve #3237079 and #3240401 and the prefix bound from #3246969. See [OEIS A399492](https://oeis.org/A399492) for background and the reference to Agyemang. These finite-time estimates use neither a record hypothesis nor an assumption on late matches.

Let $S=\lceil\sqrt{n+2}\rceil$. All implicit constants below are absolute unless stated otherwise.

## Translated intervals

For any nonnegative integers $D,M$, theorem translated gives

$$
\sum_{p=D}^{D+M}R_t(p)\le4(t+1)+1+9MS,\qquad t+1\le S^2.
$$

For a pair of indices of difference in the chosen interval, charge the endpoint with smaller forward two-gap span $s_i=g_i+g_{i+1}$, breaking ties to the left. Forward spans may extend outside the prefix. For a fixed charged endpoint and orientation, the opposite endpoints have diameter at most $M$ in sequence values. Remove the two rightmost opposite endpoints. The forward two-gap intervals of the rest fit inside that diameter, overlap at most twice away from endpoints and each has length at least $s_i$. Thus each side costs at most $2+2M/s_i$ per endpoint. The sum of $2M/s_i$ is at most $4MS$ by splitting at $S$ and using at most $s-1$ occurrences of span $s$.

For a row $p$ and times $l\le i<n$ with $g_i=p$, the values $q=g_{i+1}$ are distinct in $[R_l(p),R_n(p)]$. Each response $r=g_{i+2}$ is at most $R_{n+1}(q)$. Thus local_row with threshold zero gives

$$
\sum_{l\le i<n,\ g_i=p} g_{i+2}\le4(n+2)+1+9S(R_n(p)-R_l(p)).
$$

This depends on the increase over the time interval, even if the initial count is large.

## A local obstruction to consecutive large gaps

Let $F=\{0\le p\le n:R_n(p)\ge d\}$ and $H$ count $l\le i<n$ with both $g_{i+1},g_{i+2}\ge d$. Let $B$ count $l<j\le n$ with $j\ge K$ and $a(j)-a(j-K)\le n$. Theorems steep_size and local_density give

$$
d|F|\le4(n+1)+1+9nS,\qquad dH\le |F|(4(n+2)+1)+9S((n-l)K+B|F|).
$$

Indeed at an endpoint outside the set counted by $B$ there are at most $K$ fresh matches in $F$, and at every endpoint there are at most $|F|$. Thus if $d\ge\delta n$ and $H\ge\rho(n-l)$, an interval much longer than $\sqrt n$ has $\Omega_{\delta,\rho}(n-l)$ endpoints with $K=\lfloor c\sqrt n\rfloor$ preceding gaps of total length at most $n$, for sufficiently small fixed $c=c(\delta,\rho)>0$. In particular a run entirely above $\delta n$ has length $O_\delta(\sqrt n)$ (also high_run).

## A scale estimate

Fix $S\le D\le n$. For $X=2^j D\le n$ with $j\ge0$, put

$$
F_X=\{X\le p<2X:p\le n,\ p\le4R_n(p)\},\quad
U_X=\sum_{l\le i<n,\ g_i\in F_X} g_{i+2}.
$$

By shell, $|F_X|\le56S$. If all gaps in $[l,n)$ are at least $S$, theorem scale_cost proves

$$
U_X\le56S(13n+9)+18S\sum_{l\le i<n}\lfloor 2X/g_i\rfloor.
$$

For the boundary term, at most $n/S$ matches for each width cross from a start before $l$ to an end after $l$. For internal matches, charge the shorter of the first and last gaps. With a fixed charged gap, the opposite gaps are disjoint within a span $2X$ for each orientation. These are the estimates fresh_internal and internal_cost.

## Paper deduction for intervals

Suppose all gaps in $[l,n)$ are at least $D$, and write $m=n-l$, $B=\sum_{l\le i<n}1/g_i$. The scale estimate is

$$U_X\ll nS+SXB.$$

For $i\le n-3$ in the interval write $(p,q,r)=(g_i,g_{i+1},g_{i+2})$. When $p>4q$ or $p>4r$, charge $1/p$ to at most one quarter of the reciprocal at that smaller neighbor. Each neighbor is charged at most twice. Otherwise $p\in F_X$ for its scale, and $1/p\le4r/p^2$. Accounting for the last two positions gives

$$
B\le2/D+B/2+4\sum_X U_X/X^2
\quad\Longrightarrow\quad B\ll 1/D+nS/D^2+SB/D.
$$

For $D$ above a sufficiently large absolute multiple of $S$, absorb the last term to obtain $B\ll nS/D^2$.

For $m\ge3$, walk from $l$ until reaching the last two positions. Step to the smaller of $q,r$ (choose the first in a tie). There are at least $(m-2)/2$ steps. On each step put $y=\min(q,r)/p$. The quantity $1+\log y$ is negative if $p>4q$, and otherwise is at most $y\le r/p$ with $p\in F_X$. The logarithms telescope to at least $-\log n$. Consequently

$$
m\ll 1+\log n+\sum_X U_X/X
\ll 1+\log n+nS/D+nS^2\log(2n)/D^2.
$$

If $m\ge\epsilon n$, then $D\ll_\epsilon\sqrt{n\log(2n)}$. A block earlier in a prefix is handled by taking its own right endpoint as $n$. Also any run above $D\gg S\log(2n)$ has length $O(nS/D)$.

## Paper deduction for the number of small gaps

Take $l=0$, allowing gaps smaller than $D$. Let $b$ be their count, and $B=\sum_{i<n,\ g_i\ge D}1/g_i$. Here the hypothesis of scale_cost can fail. Instead, apply local_row and shell with the following bound on fresh differences through $2X$.

Singletons cost at most $n$. For longer blocks charge the shorter of the first and last **two-gap spans**. Each orientation at a fixed endpoint costs at most $4X/s_i$ by overlap at most two. Among spans starting at gaps at least $D$ the sum of reciprocals is at most $B$. The other at most $b$ spans contribute $O(\sqrt b)$ by splitting at $\sqrt b$ and using pair uniqueness (zero if $b=0$). Thus

$$
U_X\ll nS+SX(B+\sqrt b).
$$

The reciprocal charging argument on positions with $p\ge D$ still works. If the smaller neighbor is below $D$, charge at most $1/D$ instead. This contributes at most $2b/D$ overall. Hence for $D$ a sufficiently large multiple of $S$ or larger,

$$
B\ll (1+b)/D+nS/D^2+S\sqrt b/D.
$$

On the same walk, steps starting below $D$ contribute at most $b(1+\log n)$ to the sum of $1+\log y$. Therefore

$$
n\ll (1+b)\log(2n)+nS/D+S\log(2n)(B+\sqrt b).
$$

Choose $D=\lceil C S\sqrt{\log(2n)}\rceil$ for a sufficiently large absolute constant $C$. The terms independent of $b$ are bounded by $o(n)+O(n/C^2)$ and can be absorbed. Since $D\ge S$, we get $n\ll b\log(2n)+S\sqrt b\log(2n)$, proving $b\gg n/\log^2(2n)$.

These results give returns to small gaps. They do not bound the total mass of the other gaps, which is needed for the conjecture.

## Addition · walk inequalities

[Walk.lean](Walk.lean) checks the telescoping step separately. The theorem walk bounds the interval length using the sum of r/p on positions with p at most four times q. The theorem capped_walk charges each low start at most 1+log(n+1) instead. In these finite versions the sums include the last two positions, and the walk may choose the next or second next position directly. The reciprocal aggregation and asymptotic deductions still require a paper argument.
