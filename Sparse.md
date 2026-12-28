# Exceptional arrivals, descending peaks and a divisor obstruction

Partial results for [OEIS A399492](https://oeis.org/A399492) and [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The growth question is still open. All named finite lemmas below are in [Sparse.lean](Sparse.lean) unless otherwise stated. The limit arguments and the choice of simultaneous multiples are paper deductions. The definitions follow @gblacher2. This extends the [earlier chain and variation estimates](README.md), including board #3263553, and addresses isolated peaks, a limitation noted independently by @Feather1118 in #3272009.

Use zero-based gaps $g_i$. Write $f_n(p)$ for the frequency among the first $n$ gaps. Put $w_i$ equal to the number of contiguous sums of length at least two equal to $g_i$ through position $i$, and write
$$
g_{i+1}=2+f_i(g_i)+w_i,\quad L_n=\sum_{i<n}w_i,\quad P_n=\sum_{i<n}(10w_i-9g_i)_+.
$$
For a given input label its outputs increase strictly with time (row). Thus the predecessors of any given destination are distinct, with predecessor zero at index zero.

## One dominant label cannot persist in the small-error regime

**Paper theorem.** Let $m=m_n$ and $s=s_n$ be the largest and second largest frequencies, counting ties, with second largest zero if necessary. Along any subsequence with
$$
n+L_n=o(m^2),\qquad s=o(m),
$$
the maximizing label $p=p_n$ tends to infinity. Consequently these two assumptions cannot hold for all large $n$. Indeed the unique maximizing label would eventually be fixed, since each step changes just one frequency by one. This still allows changes of leader outside a subsequence.

Here is the proof. Call $x$ a sandwich if $p,x,p$ occurs consecutively. For any fixed $0<d<3/4$, all but $o(m)$ integers in $[dm,3m/4]$ are sandwiches.

1. Let $R$ consist of the $m$ predecessors of $p$. By slack_eq and slack_bound,
$$
2\sum_{r\in R}(r+1)\le m^2+2L_n+5n+2.
$$
If $b$ integers of the interval are missing, adjoin them to $R$. The sum of the distinct positive integers after adding one to each is at least $(m+b)^2/2$. Hence $(m/2-2)b\le 2L_n+5n+2$, so $b=o(m)$ (holes).
2. For an attained $x$ in that interval, consider the occurrence just before $p$. For large $n$ it cannot be the initial gap 1. If the gap preceding this $x$ is some $u\ne p$, the response formula requires $w_i\ge dm-2-s\ge dm/2$ at that input. At most $2L_n/(dm)=o(m)$ different $x$ can fail this way. The finite lemma missed checks this with an integer threshold $D$ bounding all competing frequencies, requiring $x\ge 2D+2$ and giving at most $L_n/D$ failures for $D>0$. Take $D=\lfloor dm/3\rfloor$.

Suppose $p$ stays bounded by a fixed $B$ along a further subsequence. Choose $B$ distinct odd integers $k\ge3$ and a common multiple $M$. For a multiple $q$ of $M$ in $[m/2,2m/3]$, set
$$
t_k=q/k-p-(k-1)/2.
$$
For large $m$, all of $q$ and $t_k+j$ for $0\le j\le k$ are in $[dm,3m/4]$ for $d=1/(4M)$, and $t_k+k<q$. Each map from $q$ to a required label is injective for fixed $k,j$. There are only finitely many maps, so only $o(m)$ candidates are spoiled. There are $\gg_M m$ candidates. Choose one for which every required sandwich exists.

The rest is formalized in forced_lengths. Sandwiches at consecutive heights must fit together. After $p,t,p$ the next output of $p$ must be $t+1$ if a sandwich of that height exists, by strict increase. Thus $k$ consecutive pairs starting at the first $p$ sum to
$$
k(p+t_k)+k(k-1)/2=q.
$$
The final $p$ emits $t_k+k<q$, so this entire block occurs before the $p$ that emits $q$. Different lengths give distinct matches. The response to $q$ is at least $1+B$, contradicting $p\le B$. This uses actual earlier matches, without a heuristic about the distribution of differences.

**Quantitative paper version.** For any integer $M\ge3$,
$$
m^2>192M^4(L_n+n),\qquad 16Ms\le m
\quad\Longrightarrow\quad
p\ge \#\{k:k\mid M,\ k\text{ odd}\}.
$$
It suffices to consider $p\le M$. Now $m>192M^4$ since $m\le n$. Take all odd divisors $k>1$ of $M$. On $[m/(4M),3m/4]$ there are at most $21(L_n+n)/m$ missing predecessors by holes and at most $16M L_n/m$ additional failures by missed with $D=\lfloor m/(12M)\rfloor\ge m/(16M)$. The total is at most $24M(L_n+n)/m$. For every candidate $q$, $t_k\ge m/(2M)-2M$ and $t_k+k\le q/3+M<q$. All required heights are in the interval. There are at most $1+\sum_{k=3}^M(k+1)\le M^2$ maps to check, and at least $m/(8M)$ multiples to choose from. The displayed strict hypothesis leaves a good candidate. Apply forced_lengths, counting the extra one for the omitted divisor 1.

In particular, if $a(n)\gg n^2$ and $P_n=o(n^2)$ for all large $n$, the second frequency must be $\Omega(n)$ **along a subsequence**. Indeed [Parametric.lean](Parametric.lean), quadratic, gives $L_n=o(n^2)$, and identity gives $mn\ge\sum f_n^2\gg n^2$. The theorem above rules out $s=o(n)$. No such quadratic growth assumption is asserted.

## A linear bound with weighted exceptional arrivals

Take $S>0$, $n+1\le S^2$. At position $i\le n$ let $p=g_i$, $r=g_{i-1}$, $e=w_{i-1}$, $u=(10e-9r)_+$, using zeros for the missing terms. Define $W$ as the sum of $f_{n+1}(p)$ over positions where
$$
p>100S,\qquad r<\lfloor21p/20\rfloor,\qquad 4u>p.
$$
Then linear_bound gives
$$
L_n\le 3P_n+20W+2170(n+1)S.
$$
In particular $W=0$ if every $u\le25S$. More generally, at most $C S$ exceptional arrivals **per destination** give $W\le CS(n+1)$. The bound complements the quadratic inequality in Parametric.lean, which needs no information on $W$.

For a fixed destination $p$ with frequency $m$, set $b=\lfloor21p/20\rfloor$. At most $105S$ predecessors below $b$ are nonexceptional. For $p\le100S$ this follows by distinctness. Otherwise $10p\le9r+u+10f_{n+1}(r)+10$ forces $f_{n+1}(r)\ge S$ on such arrivals, and those frequencies sum to at most $n+1$. On the $g$ arrivals at or above $b$, use the distinct positive codes $z=r-b+1$, and put $z=0$ elsewhere. Now $m^2\le g^2+2m(m-g)$ and $g^2\le2\sum z$. Sum the pointwise estimate $20z+21e\le20r+3u+40$ and apply the exact energy identity. This avoids a multiplicative loss on the full energy when only a few arrivals have to be discarded.

## Charging each row once during a descent

Let $V_N=\sum_{i<N}(g_{i+1}-g_{i-1})^2$ with $g_{-1}=0$, and $M_h(m)=\sum_{i<m}\min_{0\le j\le h}g_{i+2j}$. For $n+2h\le N$ and positive integers $H,K$, long_chains proves
$$
a(n+1)-M_h(n+1)
\le 1+n(H+2)+\frac{nKN}{2H}+\frac{hV_N}{2K}+hL_N.
$$

Consider the outputs at inputs $i,i+2,\ldots,i+2h$. Bound the descent to the minimum by working backwards. Stop at the minimum or pay $H+2+w_i$ for an input with frequency below $H$. For a new frequent row charge the downward step $d$ using $2Kd\le K^2+d^2$. If its label is already represented in the suffix estimate, the earlier output is smaller, so the same bound works without an extra row charge. The witness in erase_rows remembers a later occurrence and a bound on its output for every selected label. Thus the total charge of type $K^2$ uses at most $N/H$ labels. Summing over starts counts each squared change and each extra term at most $h$ times.

Theorem clean_long also subtracts $b$ times the sum of adjacent minima along each window before taking the positive part, as in [Variation.lean](Variation.lean). A positive remainder forces every intervening gap below the minimum peak divided by $b$ for $b\ge1$.

**Paper consequences.** Suppose $a(n+1)\ge c n^2$ along a subsequence. Take $N=n+2h$, $S=\lfloor\sqrt N\rfloor+1$. If $P_N+W(N,S)=O(N^{3/2})$ uniformly, then $L_N=O(N^{3/2})$ and $V_N=O(N^{5/2})$ by variation. For every fixed $b\ge1$ and $h=o(\sqrt n)$ the clean mass is $(1-o(1))a(n+1)$. Indeed choose $H=\lfloor\epsilon n\rfloor$, $K=\lfloor\epsilon^2 n\rfloor$. The first two scale terms cost $O(\epsilon n^2)$, and the remaining costs including the overlap tax are $o_\epsilon(n^2)$. Let $\epsilon$ decrease after taking the limit. For a sufficiently small fixed multiple of $\sqrt n$ the same estimates retain a positive fraction. Removing the last $2h$ starts costs $O(nh)$, so a chain of this length with peaks of order $n$ occurs inside the prefix. With only $P_N=O(N^{3/2})$, quadratic gives $L_N=O(N^{7/4})$ and the same argument gives almost full clean mass for $h=o(n^{1/4})$. Neither conditional estimate rules out these chains.
