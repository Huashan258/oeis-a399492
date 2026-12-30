# Small labels cannot carry near-linear frequency under a bound on nonsingleton hits

Partial result for [OEIS A399492](https://oeis.org/A399492) and [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The upper bound on $a(n)$ remains open. The sequence definition is credited to @gblacher2 and adjacent-pair uniqueness to Yu Masumoto. This extends the two-width argument of [Paired](Paired.md), the period estimates of [Excursion](Excursion.md) and the complete-cycle sieve in [Sieve](Sieve.md). See those notes for earlier contributions including those of @Mikurox.

[Corridor.lean](Corridor.lean) verifies the finite inequalities prefix_test, corridor_bound, ordered_price and width_packing, among others. The asymptotic argument and assembly across files are on paper.

## Claim

Write $g_i=a(i+1)-a(i)$, $f_j(x)=\#\{i<j:g_i=x\}$, and $w_i$ for the number of blocks of at least two consecutive gaps through index $i$ with sum $g_i$. Put $L_j=\sum_{i<j}w_i$. The recurrence gives $g_{i+1}=2+f_i(g_i)+w_i$.

Assume **at all sufficiently large prefixes** $L_j=O(j^{3/2+\eta})$ with $\eta=10^{-7}$. Let
$$
 B=\exp\left(10^{-7}\frac{\log n}{\log\log n}\right).
$$
For all sufficiently large $n$,
$$
 \max_{1\le p\le B^2} f_n(p)< n/B^3,\qquad
 \sum_{1\le p\le B^2} f_n(p) \le n/B .
$$
In particular the conclusion holds under $L_j=O(j^{3/2})$. This pushes the population estimate in Paired beyond every fixed power of $\log n$. It leaves open large labels and the hypothesis on $L_j$.

## Choice of the earlier prefix

Suppose $p\le B^2$ and $F=f_n(p)\ge n/B^3$. Take $h=\lceil20\log B\rceil$ and the prime pool of [Sieve, Section 2](Sieve.md). It has more than $(\log n)^3$ primes in an interval $[z,z(1+1/(2h))]$ within $[(\log n)^5,(\log n)^6]$ (one may trim the ends). With $K=\lfloor z^h\rfloor$, products of $h$ pool primes lie in $[K,2K]$, products of $2h$ are at most $n^{0.0001}$, and $K\ge n^{0.000009}$ eventually. Set
$$
 N=\lfloor F/(100K)\rfloor,\qquad Y=\max_x f_N(x).
$$
Here $N\ge n^{0.9998}$ eventually. We show that $Y<N/B^6$ is impossible by counting ordered pairs of differences, and that $Y\ge N/B^6$ is impossible by using long periodic stretches. The second case only needs one maximizing row. It need not be $p$.

## 1. An inequality for an arbitrary set of exceptional widths

In this section the prefix is $N$. Fix positive integers $b,D\le w$, $T,P,R\ge1$. Suppose $2(f_i(g_i)+2)\le D$ for every $i<N$. Let $U$ be any finite set of widths, $C=|U|$, and let $Z$ count pairs $i,j<N$ with $a(j)-a(i)\in[b,5w]\setminus U$. The following is corridor_bound after division:
$$
 Nw \le 3NCR+CL_N+ DNC/R+2ZD
 +(4w+2L_N)\big(2(\lfloor b/T\rfloor+1)+C+P\big)
 +w(T^2+Z/P). \tag{1}
$$

**Upper estimate.** For an endpoint $j<N$, consider consecutive widths
$$
 q=a(j)-a(i+1),\qquad q'=a(j)-a(i+2),\qquad b\le q'<q\le5w,\quad i+2\le j .
$$
Its load is the sum of $\min(D,g_{i+1})$ over these choices of $i$. Pairs with at least one width outside $U$ contribute at most $2ZD$ over all endpoints. For the other pairs, order $U$ increasingly. For each $j$ the differences of ranks telescope to at most $C$. Pairs jumping more than $R$ ranks thus cost at most $DNC/R$.

For shorter jumps there are at most $CR$ ordered pairs of widths. For fixed $(q,q')$ the gap $g_{i+1}=q-q'$ is fixed, so all preceding labels $g_i$ are distinct by adjacent uniqueness (given $i$, the endpoint is determined). Hence their total base charge $f_N(g_i)+2$ is at most $3N$. For each $i$ the term $w_i$ occurs at most $C$ times since $q$ determines $j$. This proves the first four terms as a bound for the total load. See toll_sum, same_tag_base, ordered_price and upper_load.

**Lower estimate.** Partition vertex positions on the number line into cells $[cw,(c+1)w)$. For $j$ in cell $c+3$, $c\ge1$, consider cell $c$. Every gap of length at most $D$ meeting its interior in positive length and starting at a vertex covers that much of the cell through a pair of widths in the load at $j$. Indeed the two vertices are between $(c-1)w$ and $(c+2)w$, and $a(1)=1\le cw$. The uncovered part is bounded by the length of cell $c$ inside gaps longer than $D$. Such a gap has $g_{i+1}\le2w_i$ by the base hypothesis. Summed over cells this loss is at most $2L_N$. Allow an additional $4w$ for the first four cells. See total_excess and load_cell.

Retain vertices $a(i)$ with $i<N$, $a(i+2)-a(i)\ge T$, and at most $P$ outgoing pairs counted by $Z$. At most $T^2+Z/P$ are lost by adjacent uniqueness and counting. In each cell take the first retained vertex. Within distance less than $b$ of it there are at most $2(\lfloor b/T\rfloor+1)$ retained vertices, by grouping by parity and distance divided by $T$. Every other retained vertex in this cell uses a distinct width in $U$ or an outgoing pair of the first vertex counted in $Z$. This bounds the number of retained vertices per cell and gives (1). See occupancy, usable_count and lower_load.

## 2. If the earlier maximum is small

Assume $Y<N/B^6$. Use
$$
 w=\lfloor F/20\rfloor,\quad b=D=\lfloor N/B^4\rfloor,\quad
 s=\lfloor b/4\rfloor,\quad t=\lfloor F/3\rfloor .
$$
The base hypothesis holds and $f_N(p)+2+2s\le b$. Use as $U$ those widths in $[b,5w]$ that do not occur immediately before a visit to $p$ at an index in $[N,n)$. Each remaining width has at most $p-1$ representations through vertex $N$ by the recurrence at that visit. Thus $Z\le (5w+1)p$.

By early_price, sparse_count and prefix_test,
$$
 C\le \frac{2L_n+5n+2}{2t}+\frac{L_N}{s}
     +\frac{6(N+1)L_N+12N(N+1)+1}{s^2}.
$$
Indeed the first term pays for absent predecessors using vacancy_price and slack_bound in [Excursion.lean](Excursion.lean), since $5w<F-t$. Any other exceptional width precedes a visit at $i<N$. Its difference from $g_{i+1}$ is at least $s$ unless $w_i\ge s$. Apply variation to the **earlier** prefix. This is where the bound at $N$ matters. We have $C\le n^{1/2+\eta+o(1)}$.

Take $R=\lfloor n^{0.499996}\rfloor$, $T=\lfloor\sqrt N/B\rfloor$, $P=\lfloor n^{0.1}\rfloor$. Divide (1) by $Nw$.
* $CR/w\le n^{-0.0000039+o(1)}$, and $DC/(Rw)\ll C/(KR)=o(1)$.
* $CL_N/(Nw)\ll n^{2\eta+o(1)}/\sqrt K=o(1)$. Also $ZD/(Nw)=O(B^{-2})$.
* The cell occupancy bound is at most $n^{1/2+\eta+o(1)}$. Its product with $(4w+2L_N)/(Nw)$ tends to zero by the same $\sqrt K$ saving and $N\ge n^{0.9998}$.
* $T^2/N\le B^{-2}$ and $Z/(PN)\ll K B^2/P=o(1)$.

This contradicts (1).

## 3. If the earlier maximum is large

Suppose $Y\ge N/B^6$. Take the last $\lfloor Y/2\rfloor$ visits before $N$ to a fixed maximizing label $x$. Their ranks $r=f_i(x)$ satisfy $r\ge Y/2\ge n^{0.999}$ and $Kr\ge2Y$. As in Sieve, use slots consisting of a low gap and the following height. A stretch of period $d$ has distinct initial $d$ lows. A shift by $d$ slots preserves each low and raises each height by one over the specified length.

**Long stretches, short samples.** Apply uniform_cycles from [Excursion](Excursion.md) on the full prefix $n$ with parameters $\lceil n^{0.995}\rceil,\lceil n^{0.99}\rceil$ for its $b,t$ and $Q=\lceil n^{0.40}\rceil$ cycles. The period is at most $n^{0.005}$. The charge parenthesis after dividing by $t^2$ is $O(n^{0.525+\eta})$ by variation and trouble_bound, its multiplier is $O(n^{0.405})$, and the threshold, strip and tail terms together are $O(n^{0.995})$. This loses $o(Y)$ starts.

Only the first $Q_0=\lceil n^{0.0002}\rceil$ cycles are used to make the samples. Exclude the last $\lceil n^{0.007}\rceil$ positions before $N$ and windows of this length meeting an index $l$ with $w_l$, $\min(g_l,g_{l+1})$ or $|g_{l-1}-g_{l+1}|$ above $\lceil n^{0.79}\rceil$ (dummy $g_{-1}=0$). By overlap_linear in [Overlap](Overlap.md) and variation, these losses are $O(n^{0.007}(1+n^{0.71+\eta}+n^{0.92+\eta}))=o(Y)$. Thus over the short part of every surviving stretch, slot sums differ from $r$ by at most $E=\lceil n^{0.81}\rceil$, and $dr\le N+dE$ by local_box and cycle_mass in [Sieve.lean](Sieve.lean).

**Common multiples.** Use select_factors as in Sieve to choose $2h$ primes after seeing these periods. At least half the survivors have periods coprime to the product $A$. Indeed each period forbids $O(\log n)$ primes, and the pool has more than $(\log n)^3$. Retain these starts as $G$, of size $\gg Y$. The family $\mathcal K$ of products of $h$ selected primes has size at least $2^h\ge B^{13}$. For $k\in\mathcal K$ put $m=A/k\le M=\lfloor A/K\rfloor$. We have $m+k\le Q_0$.

For each $k$ and each start, masked_return in Sieve supplies an interval of $k$ cycles starting after some $0\le t'<m$ cycles, with width $Aq$ and $|Aq-kdr|\le kdE$. This uses that cycle sums increase by $d$, $k$ is odd and $d$ is coprime to $m$. The interval ends before vertex $N$ or at it. The width lies in
$$
 [Y+2+2\lceil n^{0.998}\rceil,F/2]
$$
by $Kr\ge2Y$, $r\ge n^{0.999}$ and $Aq\le k(N+2dE)$. Using early_price with $s=\lceil n^{0.998}\rceil$ and $t=\lfloor F/3\rfloor$, at most $O(n^{0.504+\eta})$ values of $q$ lack an arrival at $p$ from $Aq$ during $[N,n)$.

**Packing the exceptions.** For fixed exceptional $q,k,d$, the ranks at the actual interval starts are in an interval of length at most $2E+2M$, since their ranks are $r+t'$. Every such start still has at least $Q-M$ cycles of the long stretch, with distinct initial lows by periodicity. This part may continue beyond $N$. Two distinct ranks in this collection must be more than $Q-M-k$ apart. Otherwise the later interval ends inside the earlier stretch and its sum is strictly larger. Here each cycle gives the next visit to $x$ since its response increases by exactly one. Thus ranks determine both endpoints. See separated_samples and width_packing in Corridor. There are $O(1+(E+M)/Q)=O(n^{0.41})$ distinct ranks, each from at most $M$ original starts.

For nonexceptional widths the endpoints determine $k$ by the difference of visit ranks, and there are at most $p$ endpoint pairs per width. Each pair comes from at most $M$ original starts. Counting both cases and dividing by $|\mathcal K|$ yields
$$
 |G|\ll n^{0.504+\eta+0.005+0.41} M +
 \frac{M Fp}{A|\mathcal K|}
 \ll n^{0.9191+\eta} + \frac{F}{KB^{11}} = o(Y).
$$
This contradiction excludes the second case and proves the claim. No conclusion about the full growth conjecture follows without additional estimates.

## 4. An implication on polynomial scales

The first case also gives a separate restriction on how late a label can become frequent. Under the same hypothesis on $L$, suppose $p\le n^{0.01}$ and $F=f_n(p)\ge n^{0.99}$. Then for **every** integer $n^{0.60}\le N\le n^{0.90}$ and sufficiently large $n$,
$$
 \max_x f_N(x) > N/(500p).
$$
The maximizing label can depend on $N$.

Indeed suppose the reverse inequality holds for some such $N$. In Section 2 use $w=\lfloor F/20\rfloor$, $b=D=\lfloor N/(100p)\rfloor$, $s=\lfloor b/4\rfloor$ and $t=\lfloor F/3\rfloor$. The base and predecessor hypotheses still hold. The same bound gives $C=O(n^{0.51+\eta}+N^{0.5+\eta}p^2)=O(n^{0.51+\eta})$. Take $R=\lfloor n^{0.46}\rfloor$, $P=\lfloor n^{0.45}\rfloor$ and $T=\lfloor\sqrt N/\log n\rfloor$.

After division by $Nw$, the first three terms of (1) are respectively $O(n^{-0.02+\eta})$, $O(n^{-0.03+2\eta})$ and $O(n^{-0.04+\eta})$. The fourth is at most $2(5+1/w)/100$. The occupancy factor is $O(n^{0.51+\eta})$, so the next term tends uniformly to zero using $N\ge n^{0.60}$ and $\sqrt N\le n^{0.45}$. Finally $T^2/N=o(1)$ and $Z/(PN)=O(n^{-0.04})$. This contradicts (1). This implication does not exclude the large earlier maximum in this wider range.
