# OEIS A399492 · Step-echo growth

**Open.** This repository proves finite estimates and conditional implications in Lean. The upper bound $a(n)=O(n^{3/2})$ remains unproved here. See [Left to Solve](https://lefttosolve.com/p/oeis-a399492) and [OEIS A399492](https://oeis.org/A399492), including the reference to Paul Agyemang for the lower bound.

Write $g_i=a(i+1)-a(i)$ with $a(0)=0$ and $g_0=1$. The next gap is one plus the number of nonempty contiguous blocks of $g_0,\ldots,g_i$ whose sum is $g_i$. Let $w_i$ count just those blocks of length at least two. All unqualified position sums use $0\le i<n$. Set $A=a(n)$, $L=\sum w_i$, $P=\sum(10w_i-9g_i)_+$ and $S=\lfloor\sqrt n\rfloor+1$.

## A population bound for small labels

[Corridor.lean](Corridor.lean) counts pairs of ordered widths and separates repeated sums over complete returns. The [paper argument](Corridor.md) shows that if $L_j=O(j^{1.5000001})$ at all sufficiently large prefixes, then with $B=\exp(10^{-7}\log n/\log\log n)$ at most $n/B$ of the first $n$ gaps are at most $B^2$, eventually. The hypothesis on $L_j$ remains open.

## A lower bound beyond logarithmic factors

[Sieve.lean](Sieve.lean) counts blocks made of complete returns whose sums are multiples of one common modulus. The [paper proof](Sieve.md) deduces $L_n>n\exp(10^{-7}\log n/\log\log n)$ for all sufficiently large $n$. This strengthens the earlier lower estimate on the nonsingleton contribution. The asymptotic argument has not been formalized.

## Consecutive returns of a frequent label

[Excursion.lean](Excursion.lean) proves a finite bound for each label and a counting lemma for whole cycles. The [paper deduction](Excursion.md) puts $R=n^2/(L+n)$. When $R$ grows, for each $1\le Q\le R$ all but $O(n(Q/R)^{1/7})$ occurrences per label have their next $Q$ returns at a common even spacing, with the following gap increasing by one each time.

## Exact periods near linear-sized peaks

[Stream.lean](Stream.lean) proves that when the source and destination sets of the relevant heights coincide with one fixed set, distinct low labels stay distinct after a shift. This forces periodic stretches with heights increasing by one per period. The [paper consequence](Stream.md) shows that if $L=o(n^2)$ then, for fixed $\alpha,\epsilon>0$, all but $\epsilon n$ starts at height at least $\alpha n$ have such a stretch of length $\Omega_{\alpha,\epsilon}(n^2/(L+n))$. The statement allows few or no such high starts.

## Changes across a large gap

[ReturnBand.lean](ReturnBand.lean) and its [proof guide](ReturnBand.md) bound the total middle-gap weight where the two neighboring labels differ by at least a given threshold. In particular, if $A/n^{3/2}\to\infty$ and $P=o(A)$ along a subsequence, changes of size at least $\epsilon\sqrt n$ carry $o(A)$ weight for every fixed $\epsilon>0$. The Lean theorem unconditional_reduction narrows the alternating-chain test to chains with neighboring low labels close on this scale. The remaining estimates on $P$ and the retained chain contribution are open.

## A weighted lower bound and adjacent minima

[Overlap.lean](Overlap.lean) proves the finite inequality finite_lower. A [paper argument](Overlap.md) with an [exhaustive finite check](CheckLower.py) gives $1327a(n)^2\ge320n^3$ for every index. The combined proof is only partly formalized. The same file proves $n^3\le18(26L+41n+8)a(n+1)$. In particular the conjectured upper bound would force $L=\Theta(n^{3/2})$.

## Nonsingleton hits and multiple frequent labels

[Ascent.lean](Ascent.lean) verifies a finite lower bound on the nonsingleton contribution. The [paper argument](Ascent.md) gives $L=\Omega(n\log n)$ unconditionally. [Leaders.lean](Leaders.lean) and [its guide](Leaders.md) give simultaneous bounds on the number of frequent labels in an initial interval.

## Frequency bounds for growing sets of labels

[Paired.lean](Paired.lean) counts two widths ending at the same vertex and pools the cost over frequent rows. The [paper consequence](Paired.md) gives $o(n)$ occurrences below any $o(\log n)$ threshold if $L=O(n^{3/2})$. [Divisors.lean](Divisors.lean) and [the divisor argument](Divisors.md) give a larger threshold under an additional bound on downward transitions.

## Order of reciprocal transitions

[Immediate.lean](Immediate.lean) bounds the weight of distinct incoming labels in a time window by backward reciprocal mass and error terms. The [proof guide](Immediate.md) also separates delays longer than two from the forced four-gap pattern.

## Reciprocal transitions in short windows

[Cut.lean](Cut.lean) bounds the weight of unmatched transitions at any cut and inside arbitrary partitions. The [proof guide](Cut.md) derives a lag estimate and a conditional concentration of reciprocal pairs in sublinear windows, extending @Mikurox #3332451 and #3333100.

## Signed crossing tests

[Rebate.lean](Rebate.lean) verifies a sharp constant for a scalar potential inequality and nonnegative deductions from the adaptive test of @Mikurox. The [proof guide](Rebate.md) explains the remaining unproved summation condition.

## Bounded response increments

[Window.md](Window.md) gives a paper bound $\limsup a(n)/n^2\le2/15$. [Window.lean](Window.lean) checks the response increment, exceptional alignment inequality, area and final scalar optimization. The asymptotic assembly remains on paper. [Links.lean](Links.lean) and [Links.md](Links.md) give independent estimates for aligned returns of lengths four and five and for lengths at least seven under a spacing condition.

## Three-gap representations

[Corners.lean](Corners.lean) applies the Ajtai–Szemerédi corners theorem to consecutive three-gap sums. Theorem sixteenth bounds the actual length-three contribution $T_3$ by $(1/16+o(1))n^2$. The [proof guide](Corners.md) gives a joint paper bound for $a(n+1)+T_3(n)$ with coefficient $1/6$ and explains the remaining role of longer matches.

## Packing active differences

[Packing.md](Packing.md) gives a paper bound $\limsup a(n)/n^2\le9/64$. Near equality would force almost every low-to-high transition to use one input of order $\sqrt n$. [Packing.lean](Packing.lean) verifies the packing, weighted counts, suffix estimate and scalar inequalities. The asymptotic assembly and the near-equality argument are on paper. The full Lean upper bound remains the one below.

## Translated triples

[Triple.lean](Triple.lean) proves $a(n)\le n^2/6+2977955840n^{23/12}$ for all $n$. The proof counts translations of three consecutive vertices and separates low-to-high and high-to-high transitions. The [proof guide](Triple.md) includes a separate paper argument for $\limsup a(n)/n^2\le363/2312$. The quadratic exponent remains above the conjectured $3/2$.

## Earlier unconditional upper bound

[Shift.lean](Shift.lean) proves $a(n)\le (3/16)n^2+13664256n^{15/8}$ for all $n$ and a shift multiplicity bound of $3N/4$ among $N$ vertices. The [proof guide](Shift.md) explains the role of long matches and gives sharper finite parameters. This reduces the leading coefficient compared with the [earlier quadratic estimate by alchemist2014](https://github.com/alchemist2014/left-to-solve-research/blob/main/number/A399492.md). The exponent is still two.

## Frequency bounds with competing labels

[Crowd.lean](Crowd.lean) removes the single dominant label assumption from the fixed-label obstruction when $L=o(n^2)$. It gives an explicit finite inequality for **every** label with no restriction on the other frequencies. In particular, if $P=O(n^{3/2})$, each fixed label occurs $O_p(n^{1-\epsilon_p})$ times for an explicit positive $\epsilon_p$. This does not control labels growing with $n$ uniformly. See the [proof and precise hypotheses](Crowd.md).

## Exceptional arrivals and alternating peaks

[Sparse.lean](Sparse.lean) bounds the multi-step contribution using weighted exceptional arrivals. It also bounds downward changes on a parity by charging each input label at most once, and proves a divisibility obstruction for runs of the form $p,t,p,t+1,p,\ldots$. The [proof guide](Sparse.md) gives a paper deduction ruling out a single asymptotically dominant row when the multi-step contribution is small relative to the square of the maximum frequency. The main conjecture remains open.

## Density at square-root scale

[Density.lean](Density.lean) proves a finite inequality giving at least $\Omega(n/\log n)$ occurrences of gaps $O(\sqrt n)$ among the first $n$ positions. It also bounds adjacent high gaps using a reciprocal sum. The [proof guide](Density.md) distinguishes the checked statements from their asymptotic consequences. This improves the earlier prefix count below. The growth upper bound remains open.

## Earlier small-gap results

[Strips.lean](Strips.lean) proves a translated difference bound and localized two-step estimates. The [paper deductions](Strips.md) give a gap of order at most $O(\sqrt{n\log n})$ in each interval of fixed positive relative length, and $\Omega(n/\log^2 n)$ occurrences at or below this scale in the prefix. The walk inequalities are in [Walk.lean](Walk.lean). The final summation over scales remains to be formalized. The upper bound on the sum of all gaps remains open.

## Alternating chains

[Chains.lean](Chains.lean) checks the estimates below. The initial predecessor is 0. For integers $k\ge0$ put $Z_k=\sum(g_{i+1}-k g_{i-1})_+$. The transport estimate is

$$
(k+1) Z_k\le A+(k+1)\big[L+(k+4)(n+1)\big].
$$

Group occurrences of a fixed input by whether the output $q$ is at most $k$ times the predecessor $r$. Both maps are injective within the row because ordered adjacent pairs never repeat. On parts of sizes $x,y$, sum the distinct positive integers $q$ on the first part and $r+1$ on the second. Use $k(x+y)^2\le(k+1)(x^2+ky^2)$ and the exact energy identity from [the earlier notes](A399492.md). This also controls arbitrary selected positions by summing $q\le kr+(q-kr)_+$ on that selection.

Let $m_h(i)$ be the minimum of the $h+1$ gaps $g_i,g_{i+2},\ldots,g_{i+2h}$, and $M_h=\sum m_h(i)$. A window may extend beyond index $n-1$. With $c_0=1$, $c_{h+1}=4c_h^2$, the theorem chain_bound gives

$$
A\le c_h\big[M_h+10(L+n+1)\big].
$$

Indeed $M_h\le kM_{h+1}+Z_k+1$ by shifting the window and capping its minimum at the new first gap. Take $k=2c_h$ at each induction step.

For a positive integer $b$, define

$$
T_h(i)=\sum_{0\le j<2h}\min(g_{i+j},g_{i+j+1}),\qquad
C_{h,b}=\sum_i(m_h(i)-bT_h(i))_+.
$$

A positive summand forces every intermediate odd-offset gap to be less than $m_h(i)/b$. To bound the loss, group adjacent minima by input. In rows of frequency at most $S$, charge the outgoing response to $1+S+w_i$. In larger rows charge the input as the preceding response. The sum of the frequencies of its distinct predecessors is at most $n$, absorbed by $S$ per occurrence. Thus the sum of adjacent minima is at most $n(1+S)+2L$. Counting the shifted windows, including their right boundary, gives

$$
A\le c_h\left[C_{h,b}+2hb\big(n(1+S)+2L+2h(n+2h)\big)+10(L+n+1)\right].
$$

**Unresolved sufficient condition.** For some fixed positive $h,b$, prove $P,C_{h,b}=O(n^{3/2})$. The theorem alternating_reduction combines the displayed inequality with [Parametric.lean](Parametric.lean). Its precise input uses a fixed natural constant times $nS$ for every prefix.

**Consequence on paper.** If $A/n^{3/2}$ tends to infinity along a subsequence with $P=o(A)$, the earlier quadratic bound gives $L=o(A)$. For every fixed $h,b$ on this same subsequence, $\liminf C_{h,b}/A\ge1/c_h$. Thus arbitrarily long alternating patterns would need to carry positive fractions of the mass, with constants depending on their length. The other case, where $P/A$ stays large, is open too.

## Lag-two variation and growing chains

[Variation.lean](Variation.lean) also uses the time order within each row. With the same dummy predecessor, put $V=\sum(g_{i+1}-g_{i-1})^2$. The following bounds are unconditional.

$$
V\le 6(n+1)L+12n(n+1)+1,
$$

$$
V^2\le 2883(n+1)^2(A+n+1)\big[4P+125(n+1)S\big].
$$

**Proof idea.** Immediately before position $i$, let $t_p$ count past inputs equal to $p$. Let $d_p$ be twice the sum of their predecessors plus one per predecessor inside the sum, minus $t_p^2$. Equivalently $d_p=2\sum_{j<i,\ g_j=p}(g_{j-1}+1)-t_p^2$. Distinctness makes each $d_p$ nonnegative. Summing over rows and using the energy identity gives $d_p\le 2L_i+5i+2$, where $L_i=\sum_{j<i}w_j$.

Use the potential $F_i=\sum_p t_p d_p + g_{i-1}^2+g_i^2$. At the current row $p=g_i$, put $t=t_p$, $r=g_{i-1}$ and $q=g_{i+1}=t+2+w_i$. Only this row changes, with $d'_p=d_p+2r+1-2t$. Expanding yields

$$
(q-r)^2+F_{i+1}\le F_i+d_p+3(t+1)+4q(w_i+1).
$$

Sum and use $F_0=1$, $q\le n+1$ and $t\le i$. The second inequality uses the earlier quadratic bound on $L$. Furthermore $Z_1^2\le nV$ and

$$
A\le C_{h,b}+h(Z_1+1)+2hb\big[n(1+S)+2L+2h(n+2h)\big].
$$

**Paper consequence with additional hypotheses.** Suppose $P=O(n^{3/2})$ and $A\ge c n^2$ for some $c>0$ along a subsequence. Then $L=O(n^{7/4})$, $V=O(n^{11/4})$, and $Z_1=O(n^{15/8})$, using $A=O(n^2)$ from the elementary gap bound. Hence $C_{h,b}/A\to1$ for positive integers $h=o(n^{1/8})$, $hb=o(n^{1/4})$ along that subsequence. For instance both parameters can equal $\lfloor n^{1/10}\rfloor$. This describes a necessary property in a hypothetical quadratic regime. Neither the existence nor the impossibility of that regime is proved here.

### A longer run with few distinct low gaps (paper argument)

Keep the preceding hypotheses $A\ge c n^2$ and $P=O(n^{3/2})$. Then for each sufficiently large such $n$, there is an alternating run with $\Omega(n^{1/4})$ high gaps (the implicit constant may also depend on the overflow bound). The high gaps are $\Omega_c(n)$ and the intervening low gaps use only $O_c(1)$ distinct values, each $O_c(\sqrt n)$. For each low value separately its successive responses within the run increase by exactly one.

Here are the details, independent of any assumption about record spacing.

1. Fix $0<\delta<c/4$. Since $g_j\le n$ for $j<n$, at least $(c-2\delta)n$ gaps exceed $2\delta n$. Work with centers $1\le j<n$. Put $R=\{p:f_n(p)\ge\delta n/2\}$, where $f_n$ counts occurrences in the first $n$ gaps. Then $|R|\le2/\delta$. By weighted_frequency in [Moment.lean](Moment.lean), $\sum_p p f_n(p)^2=O(n^{5/2})$, so every member of $R$ is $O_\delta(\sqrt n)$.
2. Choose a fixed $0<\eta<\delta^2/100$. Discard centers with $w_{j-1}>\eta n$ or $|g_j-g_{j-2}|>\eta n$, using the dummy gap for $j=1$. There are $O(n^{3/4})$ discarded centers by the bounds on $L$ and $V$ above.
3. Partition the centers into consecutive blocks of length $\lfloor\eta n\rfloor$ and a possible shorter last block. Within a block, for each $p\in R$, the possible values of $g_j/n$ at retained centers with predecessor $p$ lie in an interval of length at most $2\eta$. Indeed the inclusive rank varies by at most the block length, and the response is rank plus $1+w_{j-1}$. Every retained center with $g_j\ge\delta n$ has its predecessor in $R$ for large $n$. Enlarge each interval by $\eta$ at both ends. The total length is at most $8\eta/\delta<\delta$. Choose a threshold in $[\delta,2\delta]$ outside the enlarged intervals, separately in each block.
4. Two consecutive retained centers of one parity in the same block, at distance two, cannot straddle that threshold. The larger value would be within $\eta$ of it after normalization, and belongs to one of the original intervals. Cutting each parity at block boundaries and discarded centers leaves $O(n^{3/4})$ pieces. They contain $\Omega(n)$ retained gaps above their respective thresholds. Some piece therefore has $\Omega(n^{1/4})$ such gaps, and all its gaps are high.
5. Each intervening low gap is the predecessor of a high gap, hence in $R$. Between two consecutive occurrences of a low value $p$ in this run, every newly completed block of length at least two contains a high gap greater than $p$. The only new representation of $p$ is the later singleton. This proves the asserted unit increase.

This last argument concerns a conditional quadratic regime, and does not exclude the runs it predicts. The finite inequalities it uses were checked in Lean. The block selection argument itself is not formalized.

## Reproduce the checks

Use Lean 4.33.1 with [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and its pinned [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From a prepared checkout of that project run the following with the absolute path to this repository.

~~~sh
lake env lean /path/to/oeis-a399492/Chains.lean
~~~

To check all thirty-three files from PowerShell in this repository, run

~~~powershell
./verify.ps1 -FormalConjectures /path/to/formal-conjectures
~~~

Each file is standalone. Rebate.lean works with abstract crossing variables. Check each separately. Read the hypotheses as well as the axiom reports. A proof of a conditional implication leaves its hypotheses open.

## Other results and attribution

- [Moment.lean](Moment.lean) proves bounds on weighted frequencies, two-step responses and isolated peaks. [Support.lean](Support.lean) gives a sufficient condition using a subset of labels with bounded total value.
- [RecordReduction.lean](RecordReduction.lean), [Deviation.lean](Deviation.lean), [Band.lean](Band.lean), [Flow.lean](Flow.lean) and [Parametric.lean](Parametric.lean) are described in [the earlier notes](A399492.md). The C++ programs reproduce finite experiments only.
- The [original Gist](https://gist.github.com/Huashan258/9c5abf3d2b3c9e4068aa727dec0caf6f) preserves earlier versions. The [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/1175b98a8f99a62a1b7a8f178a2bf8b4ef48469d/statements/oeis-a399492.lean) credits @gblacher2. Related work includes @Mikurox on adjacent pairs and propagation, Left to Solve notes #3237079 and #3240401.
- Research account Huashan258, developed with Codex. Code under [Apache 2.0](LICENSE). [NOTICE](NOTICE) is retained from the upstream project.
