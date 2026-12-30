# A lower bound for nonsingleton representations via whole cycles

Partial result for [OEIS A399492](https://oeis.org/A399492), [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The conjectured upper bound on $a(n)$ is still open. This argument strengthens the lower bound on the nonsingleton contribution in [Ascent](Ascent.md). It uses the sequence definition credited to @gblacher2, the adjacent-pair observation credited to Yu Masumoto, the earlier short-block arguments of @Mikurox, and the work in [Overlap](Overlap.md), [Divisors](Divisors.md) and [Excursion](Excursion.md).

**Scope of verification.** [Sieve.lean](Sieve.lean) checks the new finite results, in particular cycle_sieve, select_factors, late_price, local_box, cycle_mass and source_choice. The selection of scales, assembly of the inequalities and asymptotic conclusion below are a paper proof. The Lean files are checked separately with the same definitions.

## Claim

Use natural logs. Write $g_i=a(i+1)-a(i)$, $f_j(x)=\#\{i<j:g_i=x\}$ and $w_i$ for the number of contiguous blocks of at least two gaps through index $i$ of sum $g_i$. For all sufficiently large $n$,
$$
 L_n=\sum_{i<n}w_i > n\exp\left(10^{-7}\frac{\log n}{\log\log n}\right).
$$
This exceeds $n$ times any fixed power of $\log n$. It does not imply the desired upper estimate on $L_n$ or on the squared frequencies.

## 1. Finite counting mechanism

Call the pair of gaps at $i+2j,i+2j+1$ a slot, of low label $p_j$ and height $x_j$. A stretch with parameters $d,H$ has distinct first $d$ lows and
$$
 p_{j+d}=p_j,\qquad x_{j+d}=x_j+1 \qquad (0\le j<H).
$$
The starting positions of successive cycles are consecutive visits to $g_i$. Indeed that row has strictly increasing responses, so none lies strictly between two responses differing by one (rank_step, cycle_rank).

Let $A=km$, $k$ odd and $\gcd(m,d)=1$, with $(m+k)d\le H$. Write $S$ for the sum of the first $d$ slots. Consecutive cycle sums increase by $d$. Taking $k$ cycles starting after $t$ cycles gives width
$$
 k\left(S+d(k-1)/2+dt\right).
$$
Some $0\le t<m$ therefore gives a multiple $Aq$ (masked_cycle). Write $u,v$ for its endpoints in vertex indices. With $x=g_i$, $r=f_i(x)$ and $s=\lfloor f_u(x)/m\rfloor$, the visit count difference $f_v(x)-f_u(x)$ is exactly $k$. If every slot sum before $H$ differs from $r$ by at most $E$, masked_return gives
$$
 |ms-r|\le m,\quad |Aq-kdr|\le kdE,\quad |q-ds|\le d(E+m).
$$

Use a set $\mathcal K$ of such divisors, $m=A/k\le M$, and a common set $G$ of starting positions with $x\in X$, $1\le d\le D$ and $i+2H\le N$. Let $W$ contain the possible $q$. Fix a target label $p$. Put in $U\subseteq W$ the exceptions where there is no visit to $p$ at a position $j\in[N,n)$ with preceding gap $Aq$. We obtain
$$
 |\mathcal K|\,|G| \le
 (2M+1)\left[ |W|p+|U|\,|\mathcal K|\,|X|D(2(E+M)+1)\right]. \tag{1}
$$
For a nonexceptional $q$, the count of representations of $Aq$ through vertex $j$ is $p-1$ by the recurrence. This includes the sampled intervals. Each endpoint pair determines the entire triple $(k,x,s)$ by the visit difference, the first gap and the starting rank. For an exceptional $q$, each $d$ leaves at most $2(E+M)+1$ choices of $s$ around $\lfloor q/d\rfloor$. Finally a triple comes from at most $2M+1$ starts because $|ms-r|\le M$ and a label and rank determine a unique position. This is cycle_sieve. No restriction to a predetermined residue class of starting ranks is needed.

## 2. A common earlier prefix

Suppose the claim fails along a sequence tending to infinity. Write $B=\exp(10^{-7}\log n/\log\log n)$, so $L_n\le nB$ and $B=n^{o(1)}$. We use overlap_linear from [Overlap.lean](Overlap.lean) at every prefix $J\le n$:
$$
 \sum_{i<J}\min(g_i,g_{i+1})\le 26 L_J+41J+8\le 80nB.
$$
At least half the edges therefore touch a label at most $160nB/J$. Each position touches at most two edges, and only position $J$ lies outside the prefix. This gives at least $J/4-1$ such positions below $J$. Taking $J=n$ gives some $p\le B^2$ with $F=f_n(p)\ge n/B^2$ for large $n$.

Put $h=\lceil20\log B\rceil$. Among the primes in $[(\log n)^5,(\log n)^6]$ choose an interval $[z,z(1+1/(2h))]$ containing more than $(\log n)^3$ primes. Indeed $\pi(y)\gg y/\log y$ follows by bounding the exponent of each prime in $\binom{2l}{l}$ by $\lfloor\log_p(2l)\rfloor$ (the floor differences at each power are at most one) and using $\binom{2l}{l}\ge4^l/(2l+1)$. Cover the indicated range by $O(h\log\log n)$ intervals. Retain this pool, without yet choosing the individual primes.

Put $K=\lfloor z^h\rfloor$. Every product of $h$ pool primes lies in $[K,2K]$ for large $n$. Products of $2h$ pool primes are at most $n^{0.0001}$ since $12h\log\log n\le 0.0001\log n$ eventually. Also $K\ge n^{0.000009}$ eventually. Set
$$
 N=\lfloor F/(100K)\rfloor,\quad Y=\max_x f_N(x),\quad
 r_0=\lfloor N/(KB^5)\rfloor,\quad V=\lfloor N/B^6\rfloor .
$$
In particular $N,r_0,V\ge n^{0.999}$ eventually. At $J=N$ the small labels above form an initial interval of size $O(KB^3)$. At most $O(KB^3)r_0=o(N)$ visits to them have rank below $r_0$. By source_choice, one can retain at least $V$ positions below $N$, with labels in a set $X$ of size at most $n^{0.001}$, such that
$$
 r=f_i(g_i)\ge n^{0.999},\qquad Kr\ge 2Y.
$$
Indeed if $2Y\le Kr_0$ use those small labels. Otherwise use the last $V$ occurrences of a maximizer of $Y$. Then $Y>Kr_0/2\ge3V$ and their ranks are at least $Y-V$. This choice controls when the target width can have been queried.

## 3. Preparing the stretches before choosing the modulus

Apply uniform_cycles in [Excursion.lean](Excursion.lean) at the full prefix $n$ with parameters $b=\lceil n^{0.995}\rceil$, $t=\lceil n^{0.99}\rceil$, $Q=\lceil n^{0.0002}\rceil$ whole cycles. The period bound is $n/b\le n^{0.005}$. There are $O(n^{0.995})$ failures per label. To see this directly, the threshold is $O(n^{0.995})$ by costly_count, the strip cost is $O(n^{0.005}t)$ and the reserved tail is $O(Qn^{0.005})$. After division by $t^2$ the charge parenthesis is $O(n^{0.025+o(1)})$ by trouble_bound and $L_n\le nB$, and its multiplier is $O(Qn^{0.005})$. Thus over $X$ the losses are $o(V)$. Take $D=\lceil n^{0.005}\rceil$, $H=Qd$ at each retained start. Discard the last $\lceil n^{0.007}\rceil$ starts before $N$ to ensure $i+2H\le N$.

Put $J_0=\lceil n^{0.70}\rceil$. Exclude windows of this same length $\lceil n^{0.007}\rceil$ in positions that meet a slot index $l$ with any of $w_l,\min(g_l,g_{l+1}),|g_{l-1}-g_{l+1}|$ exceeding $J_0$, using $g_{-1}=0$. The first two tests cost $O(nB/J_0)$ indices before enlarging. The third costs $O(n^2 B/J_0^2)$ by variation in Excursion. Even after enlarging this is $o(V)$. With $E=\lceil n^{0.73}\rceil$, local_box gives both the slot sum bound of Section 1 and $f_N(p_j)\ge r-E$ for $j<d$. Indeed the heights drift at most $HJ_0$, the first one is $r+2+w_i$, and the lows must then be small. Distinctness yields $dr\le N+dE$ (cycle_mass).

Now choose $2h$ distinct pool primes so at least half the remaining starts have periods coprime to their product $A$. Each period forbids at most $\lceil\log_2 n\rceil$ primes. Apply select_factors with this bound and $2h$ factors, or discard primes dividing more than a $1/(4h)$ fraction of periods and choose any $2h$ survivors. This order of selection matters because the periods need not be smaller than the primes. We retain $|G|\ge V/3$ starts. Let $\mathcal K$ be all products of $h$ of the selected primes. Unique factorization gives $|\mathcal K|=\binom{2h}h\ge2^h\ge B^{13}$. Take $M=\lfloor A/K\rfloor$. For every $k\in\mathcal K$ we have $m=A/k\le M$ and $k+m\le Q$.

## 4. The cost of missing or early arrivals

Set $b_0=\lceil n^{0.998}\rceil$, $t_0=\lfloor F/3\rfloor$. Use
$$
 W=\{q\ge0:Y+2+2b_0\le Aq\le F/2\}.
$$
Every width in the window condition of cycle_sieve lies here. Indeed $Aq\ge k d(r-E)\ge Kr-KE$, and $Kr\ge2Y$ and $Kr\ge n^{0.999}$, while $KE=o(b_0)$. Also $Aq\le k(N+2dE)\le 2K(N+2DE)<F/2$.

For $q\in W$ with no arrival at $p$ from $Aq$ anywhere before $n$, the width belongs to vacancy at $(n,t_0,p)$, whose size is at most $(2L_n+5n+2)/(2t_0)$ by vacancy_price and slack_bound in Excursion. If all arrivals are early, take one at $j<N$. Its next gap is at most $Y+2+w_j$. Hence $w_j\ge b_0$ or $|g_{j-1}-g_{j+1}|\ge b_0$. Distinct widths use distinct indices. By late_price and variation,
$$
 |U|=O((L_n+n)/F + L_n/b_0+n^2 B/b_0^2)\le n^{0.005}
$$
eventually. Here a dummy preceding zero cannot realize any tested width.

## 5. Contradiction

Divide (1) by $|\mathcal K|$. Since $|W|\le F/A$, $p\le B^2$ and $2M+1\le3A/K$, the first term is $O(F/(KB^{11}))$. The second is
$$
 O\left(n^{0.005+0.001+0.005+0.73+0.0001}\right)=o(V).
$$
But $|G|\ge V/3\gg F/(KB^6)$, a contradiction. This proves the claimed lower bound on $L_n$. The argument does not control the large-$L_n$ regime needed for the upper growth question.
