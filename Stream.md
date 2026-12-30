# Exact periodicity of the low labels around linear-sized peaks

Partial results for [OEIS A399492](https://oeis.org/A399492) and [Left to Solve](https://lefttosolve.com/p/oeis-a399492). **The upper growth question remains open.** [Stream.lean](Stream.lean) proves the finite saturation, period, order and histogram lemmas below on the sequence itself. The global counting argument and its asymptotic consequences are on paper. This builds on the sequence definition by @gblacher2, adjacent uniqueness credited to Yu Masumoto, @Mikurox's reciprocal-edge notes #3332451 and #3333100, and our [ReturnBand](ReturnBand.md), [Immediate](Immediate.md) and [Variation](Variation.lean) estimates.

Write $g_i=a(i+1)-a(i)$, $f_n(p)=\#\{i<n:g_i=p\}$, and $w_i$ for the number of blocks of at least two gaps summing to $g_i$ among gaps through $i$. Set $L=L_n=\sum_{i<n}w_i$. At slot $i$ consider the triple
$$
(p,x,q)=(g_i,g_{i+1},g_{i+2}).
$$
Call $x$ the height, $p$ its source and $q$ its destination. The response formula $x=2+f_i(p)+w_i$ and strict growth of responses on repeated queries are used throughout.

## Paper consequence

Fix $0<\alpha\le1$ and $\epsilon>0$. Along any subsequence with $L=o(n^2)$ there is a constant $c=c(\alpha,\epsilon)>0$ such that for all sufficiently large such $n$, all but at most $\epsilon n$ starts $i<n$ of height at least $\alpha n$ have the following structure. Put
$$
H=\left\lfloor c\,n^2/(L+n)\right\rfloor,\qquad
p_j=g_{i+2j},\quad x_j=g_{i+2j+1}.
$$
There is a period $1\le d\le\lceil 5/\alpha\rceil$ with distinct $p_0,\ldots,p_{d-1}$ and
$$
p_{j+d}=p_j,\qquad x_{j+d}=x_j+1 \qquad (0\le j<H).
$$
All involved heights are at least $\alpha n/2$. The low labels are $O_\alpha(\sqrt n)$ by [weighted_frequency](Moment.lean). The period and labels may depend on the start. Moreover the histogram of differences through vertex $i+1$ is nonincreasing on the consecutive heights $x_0,\ldots,x_0+\lfloor(H-1)/d\rfloor$, with total drop at most $4d$.

The exception bound is absolute. This may be vacuous if few heights are linear in $n$. For example, **if** $a(n)\gg n^2$ and $P=\sum_{i<n}(10w_i-9g_i)_+=O(n^{3/2})$, then $L=O(n^{7/4})$ by quadratic in [Chains.lean](Chains.lean). The bound $g_{i+1}\le n+1$ gives linearly many starts above a suitable fixed $\alpha n$. Hence linearly many starts have this exact pattern for $\Omega(n^{1/4})$ steps, and each associated initial histogram has a constant interval of length $\Omega(n^{1/4})$. These are necessary conditions in a hypothetical regime, not observations about computed terms.

## 1. Saturated heights force a cycle

For a height $x$ take **all** slots $i<n$ of that height. Say $x$ is saturated on a finite set $S$ if its sources and its destinations both equal $S$ as sets (full). Both lists are individually injective, since adjacent ordered gap pairs never repeat. The sources may arrive in different orders at different heights. The destinations always arrive in increasing order.

Suppose $i<j$ are slots at heights $x,y$ both saturated on the same $S$. The destination rank at $i$, starting at zero, is the number of sources that have already emitted $x$ (rank_eq). Compare ranks.

* If $x=y$, the earlier destination is smaller. If $x>y$, all sources that have emitted $x$ through slot $i$ have already emitted $y$ strictly before $j$, since their emissions increase. Again the earlier destination is smaller.
* If $x<y$, every source that emitted $y$ through $j$ had to emit $x$ earlier. Unless some source emits both $x$ and $y$ within $[i,j]$, all these $x$ emissions precede $i$, making the earlier destination strictly larger.

In particular an equal destination forces a repeated source between the two slots inclusive (rank_collision). This uses the complete height histories, even if the particular run being studied has disjoint ranges of heights from different sources.

Now take a run of $T$ slots spaced two indices apart with heights above $D$, flanked by labels at most $D$, all heights saturated on the same $S$ of size $m$. Its destinations are the next low labels. A repetition witnessing rank_collision must be on the run parity since the other heights are low. Thus **any window of distinct low labels stays distinct when shifted forward one slot** (slide). Also, within such a window, the order of destinations reverses the order of heights, with earlier equal heights getting the smaller destination (height_order).

If $d$ consecutive low labels are distinct but extending to $d+1$ fails, the last label must repeat the first, since the shifted $d$ are distinct (closeCycle). Between these two copies of the low label, only its final singleton adds a hit of that width. Every longer new block contains a high gap, and the intervening lows are distinct from it. The corresponding heights differ by exactly one (wider).

Consequently if $T\ge m(H+1)$ and $m,H>0$, some stretch satisfies the displayed translation rule (periodic). More precisely, among starts $0\le l<T-H-m$ at most $mH$ fail to have a period at most $m$ for the next $H$ comparisons (few_failed). Indeed let $d$ be the longest distinct initial string at $l$. If it does not give the rule, distinctness at length $d+1$ must become true by $l+H$. It can turn true only once by slide, so at most $H$ such starts occur per $d$. Counting the tail gives at most $(m+1)H+m$ exceptions per run.

## 2. Why most high slots lie in such runs

Fix a positive integer $t$. Declare a height exceptional if it is emitted at some $i<n$ with $w_i\ge t$, or if for some $p$ it is below $f_n(p)-t$ but missing from the set of predecessors of $p$ at visits before $n$ (initial dummy zero). The Lean estimate exceptional_bound is
$$
2t\,|\mathcal E|\le 4L+5n+2.
$$
The first category costs at most $L/t$. For the second, adding missing labels to a row's predecessor set and applying the triangular minimum costs at least $2t$ per missing label from the pooled slack of [ReturnBand](ReturnBand.md).

Suppose $y>1$ is nonexceptional and all $p\in S$ have $f_n(p)>y+t$, while all other visited labels have $f_n(p)+t+2\le y$. Then every source of $y$ lies in $S$ by the response formula. Every member of $S$ is a destination by the absence of missing predecessors. The predecessor $y$ cannot be the initial gap 1, so it really is the middle of a triple. Equal cardinalities give saturation (saturated).

Here are details of the passage to long runs. Take $b=\lfloor\alpha n/4\rfloor$, $U=\{p:f_n(p)\ge b\}$, $m=\lceil5/\alpha\rceil$ and $t=\lfloor\eta n\rfloor$ for a sufficiently small fixed $\eta>0$. Thus $|U|\le m$ for large $n$. All members of $U$ are at most $b+t$ for large $n$: any larger label occurs at most $1+L/t+|U|$ times since a noninitial occurrence is either costly or emitted by a member of $U$ (high_freq).

Delete high **starts from consideration** whose initial height is within $2t+3$ of any final frequency of a member of $U$. For starts with $w_i<t$ this costs at most $m^2(4t+7)$ by source uniqueness at each height. Choose $\eta$ small enough to make this less than $\epsilon n/3$ and to have $b+3t+3<\alpha n$. These strips are not used to split runs.

Put $s=\lfloor t/(10m)\rfloor$. Mark as faulty any slot $i<n$ with

* $w_i\ge s$,
* $|g_{i+1}-g_{i-1}|\ge s$ (dummy predecessor zero), or
* height in $\mathcal E$ at least $b+t+1$.

There are $O_{\alpha,\eta}(1+L/n)$ faulty slots. The first count follows by summing $w_i$. The second uses [variation](Variation.lean), which bounds the sum of squared changes by $6(n+1)L+12n(n+1)+1$. The third follows from bad_slots, since each exceptional height costs at most $m$ noncostly slots plus the global costly count.

Cut time into blocks of at most $s$ consecutive slots. On each parity split at faults and block boundaries. There are $O_{\alpha,\eta}(1+L/n)$ pieces. Consider a piece with a surviving high start of height $x\ge\alpha n$. All heights in that piece lie within $t$ of $x$. Indeed while heights are at least $\alpha n/2$, their sources lie in $U$. In the block, heights from each source lie in an interval of diameter at most $2s$ by the rank formula. Since consecutive heights on the parity differ by less than $s$, a connected string in these $m$ intervals has diameter at most $3ms$. Going either way from $x$, a first exit below $\alpha n/2$ is impossible since $3ms+s<\alpha n/2$.

All these heights are therefore saturated on the same set $\{p:f_n(p)>x\}$ by the boundary strips and separated_band. This set is contained in $U$. The piece is a run with a common threshold between the lows and highs (band_periods). Using few_failed and discarding the first slot of each piece for the histogram argument costs at most $O_{\alpha,\eta}((H+1)(1+L/n))$ more starts. This is below $2\epsilon n/3$ for sufficiently small fixed $c$ and large $n$, since $L=o(n^2)$.

## 3. A plateau test for every period

Cut at vertex $i+1$, just after the first low label. The preceding peak and all peaks of the stretch can be taken in $(D,2D]$, with all lows at most $D$, by choosing $D=\lfloor(x_0+t+1)/2\rfloor$ and $\eta$ small. For this statement all heights are within $t$ of the chosen surviving start itself, by the same diameter estimate. A new block of a tested width ending after the cut contains exactly one peak, with optional lows on either side. It cannot cross back through the preceding peak (one_peak).

For phase $j$ and its next occurrence $j+d$, the queried width increases by one and the destination is unchanged when $j+1<H$. Translating both endpoints of every new hit by $2d$ gives a distinct new hit for the next query: the single peak increases by one, the optional lows do not change. Thus the initial histogram cannot increase (histogram). At any queried width there are at most $4d$ new hits: specify the phase modulo $d$ and the two end flags. These determine the low labels and hence the peak value, so adjacent uniqueness determines the position (fresh_bound). As the destination stays fixed along phase zero, the initial count can drop by at most $4d$ in total. This proves the plateau assertion.

The argument leaves open the cost of preparing these constant intervals, the case $L$ comparable to $n^2$, and the transition from linear heights to the scales needed for the conjecture.
