# Two hits per divisor and a backward-mass obstruction

Partial results for [OEIS A399492](https://oeis.org/A399492), [Left to Solve](https://lefttosolve.com/p/oeis-a399492). [Divisors.lean](Divisors.lean) combines the divisor argument in [Sparse](Sparse.md) with the order tests in [Immediate](Immediate.md), board #3372812. See those notes for references, including @gblacher2, Yu Masumoto and @Mikurox. The conjectured growth bound remains open.

Write $L$ for the total nonsingleton count at inputs $i<n$, $F$ for down in Immediate (sum of $g_{i+1}$ when $g_{i+2}<g_i$ or $i+2\ge n$), and $C$ for the prefix cut (total weight of rowwise symmetric differences). Put $D=2F+C+4n+2L$.

**Finite result.** Suppose $1\le p\le R$, $R^2\le M$, and at least $p$ distinct odd divisors of $M$ lie in $[3,R]$. Then divisor_frequency gives
$$
R f_n(p)^2\le 768 M^2 D + 256 M^2 R.
$$
There is no restriction on the other frequencies. The price is the downward mass in $D$.

## Why two hits and why average over divisors?

Call $x$ good if $p,x,p$ occurs as consecutive gaps anywhere in the sequence. For $2U\le f_n(p)$, the number of bad heights in $[d,U]$, multiplied by $d$, is at most $D$ (missing_cost). Indeed missing outputs in this interval cost at most $4n+2L$ in this weighted count, by adjoining them to the output set and using its triangular bound and output_cost. Outputs present without the required return cost at most $2F+C$ by nonloop.

Fix a good $q$. Call $k$ ready if there is $t$ with
$$
t+k<q,\qquad 2q+k=2k(p+t)+k^2,
$$
and all of $t,\ldots,t+k$ good. These consecutive returns fit into an alternating run by strict row order. Before $p$ emits $q$, the first $2k$ gaps of the run sum to $q$. Shifting that interval one place retains its sum since the outgoing and incoming end gaps are both $p$. Their starting indices have opposite parities. Thus $s$ distinct ready lengths supply $2s$ different hits as well as the singleton $q$. The response $p$ implies $2s+2\le p$ (double_force).

Take $b\ge2$, $d=Rb$ and $U=4Mb$, assuming $8Mb\le f_n(p)$. For each $b\le a<2b$ use $q=2Ma$. For each chosen divisor $k$ take
$$
t=2(M/k)a-p-(k-1)/2 .
$$
Here $k(d+p+k)\le2Mb$, so $d\le t$ and $t+k<q\le U$. For fixed $k$, successive starting heights advance by $2M/k\ge2k$, giving disjoint intervals. If there are $z$ bad heights, at most $z$ candidates $q$ are bad, and for each divisor at most $z$ candidates fail readiness (avoid_cost). For each good candidate at least half of all chosen divisors fail by double_force. Counting failures both ways gives $b\le3z$ (divisor_mask). No simultaneous success of every divisor is needed. Hence $Rb^2\le3D$. Taking $b=\lfloor f_n(p)/(8M)\rfloor$ gives the stated bound including the small-$b$ case.

## Paper consequence under a power saving

If $D=O(n^{2-\delta})$ for a fixed $0<\delta\le1$, then all gaps $p<2^t$ together occur $o(n)$ times for
$$
t=\left\lfloor\frac{\delta\log n}{12\log\log n}\right\rfloor.
$$
Indeed take $R$ the product of $t$ distinct odd primes at most $t^2$ and $M=R^2$. Such primes exist for large $t$. For an elementary check, the exponent of each prime $r$ in $\binom{2m}{m}$ is a sum of at most $\lfloor\log_r(2m)\rfloor$ terms each at most one, by counting multiples of prime powers in factorials. Hence $(2m)^{\pi(2m)}\ge4^m/(2m+1)$, sufficient with $m=\lfloor t^2/2\rfloor$.

All $2^t-1$ nontrivial divisors of $R$ are eligible. Since $R\le t^{2t}\le n^{\delta/6}$ eventually, each frequency squared is $O(n^{2-\delta/2})$. There are only $n^{o(1)}$ labels to sum and gap zero never occurs. For example, $L=O(n^{3/2})$ and backward weight at delays greater than two of order $O(n^{7/4})$ would suffice with $\delta=1/4$ by prefix_cut with $u=\lceil n^{1/4}\rceil$, the elementary quadratic growth bound, and order_test. This last application is conditional. [Paired](Paired.md) treats smaller thresholds without a backward-weight assumption.
