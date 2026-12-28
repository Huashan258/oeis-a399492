# Packing active differences and bounding consecutive high outputs

Partial result on [OEIS A399492](https://oeis.org/A399492) for [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The conjectured upper exponent $3/2$ remains open.

**Paper result.** The estimates below give
$$
\limsup_{n\to\infty} a(n)/n^2 \le 9/64 = 0.140625 .
$$
This improves the paper coefficient $363/2312$ in [Triple.md](Triple.md). The new part is a factor of three in the interval estimate for active differences, followed by a weighted count of triples. It puts the largest possible coefficient in the case of isolated highs.

**Verification scope.** [Packing.lean](Packing.lean) checks finite lemmas named below, including the packing injection, the exceptional pair and run entry counts, the weighted row estimate, and the scalar inequalities. The bin estimate, the choice of scales, the assembly of the bounds and the passage to limits are paper arguments. The unconditional end-to-end Lean bound in this repository remains one_sixth in [Triple.lean](Triple.lean).

## 1. A cutoff with few entries into high runs

Write $g_i=a(i+1)-a(i)$, and $R(d)$ for one plus the number of pairs $0\le i<j\le n$ with $a(j)-a(i)=d$. For $i<n$, $g_{i+1}\le R(g_i)$. The pairs $(g_i,g_{i+1})$ never repeat, by strict increase of successors for a given input. Also $g_i\le i+1$.

Choose integers $D<H$ with
$$
D=n^{1-o(1)},\quad H=o(n),\quad nD/H^2=o(1),
\qquad \#\{0\le i\le n:D<g_i\le H\}=o(n).
$$
Indeed take $H_j=\lfloor n\exp(-3^j\sqrt{\log n})\rfloor$ for $0\le j\le\lfloor(\log_3\log n)/4\rfloor$. Take the least populated band $(H_{j+1},H_j]$. There are increasingly many disjoint bands and the estimates are uniform.

Call gaps at most $D$ low, the rest high. Let $W,U,V$ count respectively low-low, low-high and high-high transitions among $i<n$. Along a subsequence attaining the limsup pass to limits
$$
(W,U,V)/n\to(w,u,v),\quad
n^{-2}\sum_{i<n,\ g_i,g_{i+1}>D}g_{i+1}\to y.
$$
Here $w+2u+v=1$. High-high transitions form $o(n)$ runs. In fact a run begins with a pattern low, high, high, up to a boundary. Patterns touching the chosen band in either high position cost $o(n)$. For the rest, entries gives the upper bound
$$
\frac{(D+1+n+8DS)(n+1+n+8nS)}{H^2}=O(n^2D/H^2)=o(n)
$$
with $S=\lceil\sqrt{n+1}\rceil$. The first two inputs must have response at least $H$ and their ordered pair identifies the position.

Put $c=2w/3$. By triple_energy and excess_total in [Triple.lean](Triple.lean), the high-high outputs satisfy
$$
\sum (g_{i+1}-cn)_+=o(n^2), \qquad y\le cv.
$$
Indeed use $b=\lceil n^{1/4}\rceil$, $k=\lceil n^{1/12}\rceil$ and the above $S$. The error before replacing $2W/3$ by $cn$ is
$O(n+n^{3/2}(kn^{5/4}+nb)/D+n^2/k+n^3/(bD))=o(n^2)$.
By launch_total the low-high contribution divided by $n^2$ is at most $3wu/4+u^2/2+o(1)$. Low outputs cost $o(n^2)$ and the first gap changes nothing in the limit.

## 2. Packing the active differences

Call $d\in[1,n]$ active if $R(d)\ge D$. We prove, uniformly over intervals $J\subset[1,n]$ of length $m$,
$$
\sum_{d\in J\ \mathrm{active}} R(d) \le Lm+E,\qquad
L=(K+o(1))\sqrt n,\quad K=2\sqrt{2w}/3,\quad E=O(n^{7/5}).
\tag{1}
$$

Take $A$ the active labels in $J$, $B=\lceil n^{3/5}\rceil$. By active_size, $|A|\le n^{1/2+o(1)}$. For
$P=\{(d,e)\in A^2:0\le e-d\le B\}$,
nearby_size and translated in [Strips.lean](Strips.lean) give
$$
|P|D\le |A|(4(n+1)+1+9BS),\qquad |P|\le n^{3/5+o(1)}.
$$

Let $T$ consist of matches $(i,j)$ for labels in $A$ with $j+2\le n$. Excluding the last two targets loses at most $2n$ pairs. We want to replace each target $j$ by all three indices $j,j+1,j+2$ with the same source.

* Discard matches with $a(j+2)-a(j)>B$. For fixed $i$, the two-gap spans lie in a coordinate interval of length at most $3n$ and overlap at most twice in their interiors. This costs at most $n\lfloor 6n/B\rfloor$ matches (wide_bound).
* For $h=1,2$ discard a remaining match if $(i,j+h)\in T$. Encode it by the two differences $d,e$ and $g_{j+1}$. These recover $g_j$ as $e-d$ for $h=1$ or $e-d-g_{j+1}$ for $h=2$. Adjacent uniqueness recovers $j$, then $d$ recovers $i$. Each case costs at most $|P|(B+1)$ (collisions).
* The three copies now have no collisions and their differences lie in $J+[0,B]$. Taking $F$ to be all pairs of vertices with differences there, packing gives
$$
3|T|\le |F|+3(n\lfloor6n/B\rfloor+2|P|(B+1)).
$$

For clarity, here is the bin bound for $F$ from [Triple.md](Triple.md#4-a-smaller-coefficient-on-paper), keeping the finite errors. Use bins of width $b_0=\lceil n^{3/4}\rceil$ on the coordinate line, with occupancies $m_j$. The two-gap spans $s_i=g_i+g_{i+1}$ wholly within one bin have sum at most $2b_0$. Cauchy-Schwarz on their reciprocals gives
$$
\sum_j m_j^2\le 4(n+1)+2b_0\sum_{i=0}^{n-2}1/s_i
\le 4(n+1)+2b_0(\sqrt{2W}+O(1)+n/D).
$$
Indeed there are $(m_j-2)_+$ spans per bin and $m_j^2\le(m_j-2)_+^2+4m_j$. At most $W$ spans have both gaps low. Each sum $s$ occurs at most $s-1$ times, so filling in increasing order through the first level with cumulative capacity at least $W$ costs at most $\sqrt{2W}+O(1)$. All remaining spans contain a high gap.

There are at most $(m+B)/b_0+3$ bin displacements, each costing at most $\sum_j m_j^2$ by Cauchy-Schwarz. Dividing by three and restoring the discarded pairs and additive ones proves (1). For example take
$L=\lceil(4(n+1)/b_0+2(\sqrt{2W}+3+n/D))/3\rceil$.
The extra bin widths cost $O(n^{5/4})$, collisions $n^{6/5+o(1)}$ and wide spans $O(n^{7/5})$.

## 3. Weighted count along runs

If $w=0$, $y=0$. Otherwise fix $0<\eta<1-c$, set $C=\lfloor(c+\eta)n\rfloor$, $t=\lfloor C/4\rfloor$. Take all consecutive triples $(p,q,r)=(g_i,g_{i+1},g_{i+2})$ of high-high **outputs** within one run, with all three at most $C$. There are $vn+o(n)$ such triples. Indeed each run loses at most two positions, and only $o(n)$ outputs exceed $C$. Both $\sum p$ and $\sum r$ are $yn^2+o(n^2)$ since each omitted output costs at most $n+1$.

Let $A$ now contain all active labels at most $C$. In every retained triple, $p,q\in A$ since $R(p)\ge q>D$ and $R(q)\ge r>D$. For fixed $p$ the second labels $q$ are distinct. Applying (1) to their enclosing prefix, then to suffixes of $A$, gives
$$
\begin{aligned}
\sum_{\rm triples}(p-t)_+r
&\le \sum_{p\in A}(p-t)_+\big(LR(p)+E\big)\\
&\le L\left(L(C-t)(C-t+1)/2+(C-t)E\right)+EC|A|.
\end{aligned}
$$
The first line is flow (truncate the prefix at $C$ when necessary). The second is ramp, summing the bounds for $p>t+j$ over $0\le j<C-t$. Both terms involving $E$ are $o(n^3)$ since $|A|\le n^{1/2+o(1)}$.

For the lower bound use rectangle,
$$
(p-t)_+r\ge Cp+(3C/4)r-C^2,
$$
by $(C-p)(C-r)\ge0$. Divide by $n^3$, take limits and then send $\eta$ to zero. Thus
$$
(7/4)cy-c^2v\le K^2(3c/4)^2/2,\qquad
y\le (8wv+2w^2)/21
$$
by run_mass. This last inequality also holds for $w=0$.

## 4. Optimization and remaining obstacle

The lemma combined proves
$$
\min\{2wv/3,(8wv+2w^2)/21\}+3wu/4+u^2/2\le9/64 .
$$
For fixed $w$ substitute $u=(1-w-v)/2$. Each branch is convex in $v$ so only $0,w/3,1-w$ need checking when feasible. At zero the slack is $(4w-1)^2/64$, at the switch it is $w^2/18-w/24+1/64>0$, and the second branch at $1-w$ is at most $8/63$. This proves the paper result. Equality in this relaxation requires $w=1/4,u=3/8,v=0$. Improving the consecutive-high estimate alone cannot eliminate that isolated-high case.

## 5. What equality would require

Here is a further paper deduction using suffix_response. Along any subsequence attaining $9/64$ we can pass to the subsequence above. There must be an input $p=p_n$ of order $\sqrt n$ such that all but $o(n)$ low-high transitions use that same input. Moreover, after discarding $o(n)$ integers from $[3n/16,9n/16]$, the final response $R(h)$ on that interval is uniformly $p+o(\sqrt n)$.

To see this, write $W_i,U_i$ for prefix counts over positions below $i$. Call a low-high transition a launch. By low_shift and balance, at the $j$-th launch at position $i$,
$$
g_{i+1}\le 3W_i/4+j+2\le 3W/4+j+2.
$$
Equality in the limiting coefficient forces total slack against the rightmost bound to be $o(n^2)$ and $W/n\to1/4$, $U/n\to3/8$, $V/n\to0$. Thus all but $o(n)$ launches have slack uniformly $o(n)$ (take a threshold tending to zero sufficiently slowly after dividing by $n$). Take the first and last such launches, at $k$ and $l$. Then $U_k=o(n)$, $U_l=U-o(n)$ and $W-W_k=o(n)$.

Put $p=g_l$ and use $R_m$ for the response through vertex $m$. By suffix_response,
$$
3W/4+U-o(n)\le g_{l+1}=R_{l+1}(p)
\le R_k(p)+2(W-W_k)+\#\{k\le i\le l:g_i=p,\ g_{i+1}>D\}+1 .
$$
Here a new multigap match pays at its penultimate gap, a low-low start, except for at most one match ending at vertex $k+1$. A new singleton pays at a low-low start or a launch of the same input. Since low_shift gives $R_k(p)\le 3W_k/4+U_k+2$, the displayed count is $U-o(n)$ and $R_k(p)=3W/4+o(n)$.

By single_budget applied to at least $U-o(n)$ occurrences, $p=O(\sqrt n)$. Before $k$ there are only $o(n)$ singleton matches for $p$, since at most $U_k$ launch and the rest have distinct low successors, at most $D$ possibilities. The multigap matches cost at most $8p\lceil\sqrt n\rceil$ by longBound. Hence $p=\Omega(\sqrt n)$.

For all but $o(n)$ launches, the next launch is exactly two positions later. Indeed a high-high transition or a low-low transition after $k$ accounts for each internal failure. Thus, except for $o(n)$ launches, the gaps are locally $p,h,p$, with
$h=3n/16+j+o(n)$ uniformly. These $h$ are distinct by row monotonicity and cover all but $o(n)$ integers of the claimed interval. At that time $R_{i+2}(h)=p$.

Finally, all pairs of difference at most $n$ ending after vertex $k$ number $o(n^{3/2})$. For pairs internal to the suffix, repeat the bin estimate of section 2 with bin width $n$. The reciprocal span sum is at most $\sqrt{2(W-W_k)}+O(1)+n/D=o(\sqrt n)$, and only two bin displacements occur. For pairs crossing the cut, both endpoints lie within distance $n$ of $a(k)$. Any interval of length $2n$ contains $O(n^{2/3})$ vertices, since the internal two-gap spans sum to at most $4n$ and at most $O(n^{2/3})$ have size below $n^{1/3}$ by adjacent uniqueness. This costs $O(n^{4/3})$ crossing pairs. Consequently the sum of $R(h)-p$ on the retained labels is $o(n^{3/2})$, proving the uniform claim after a further $o(n)$ exceptions. This necessary condition does not exclude equality.

This builds on the earlier [shift argument and references](Shift.md), including alchemist2014, and the work of @Mikurox on adjacent gaps. The sequence code follows @gblacher2. No finite experiment is used in the proof.
