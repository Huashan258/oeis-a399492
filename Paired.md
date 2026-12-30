# Counting two widths with a common endpoint

Partial results for [OEIS A399492](https://oeis.org/A399492), [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The growth conjecture is open. [Paired.lean](Paired.lean) checks the finite estimates through low_population. The limit argument here is on paper. This extends [Crowd](Crowd.md) and [Variation](README.md), using the definition of @gblacher2 and adjacent pair uniqueness credited to Yu Masumoto.

Let $g_i=a(i+1)-a(i)$, $f_n(p)=\#\{i<n:g_i=p\}$, and $L=L_n$ be the sum over $i<n$ of the number of nonsingleton blocks of sum $g_i$ through gap $i$. Let $Q=1+L/n^{3/2}$.

**Consequence.** For integers $P\ge1$ with $P Q^2=o(\log n)$,
$$
\sum_{0\le p<P} f_n(p)\ll n\left(\frac{P Q^2}{\log n}\right)^{1/3}.
$$
In particular under $L=O(n^{3/2})$ only $o(n)$ positions can have gaps below any $P=o(\log n)$. This grows beyond the double logarithmic threshold in Crowd, under a different error hypothesis. It still allows most inputs to be much smaller than $\sqrt n$.

## Two widths determine the sample

Use the first prefix of length $N$ at which any row $x$ has frequency $M=10U$. For now assume some frequency reaches $40U$ by time $n$. At time $N$, call $q\in[2M+2,3M)$ crowded if it has at least $p$ representations as a vertex difference. Denote this set by $C$.

Take any collection of samples $(k,i)$ with $k\ge2$, $g_i=x$, $i+2k\le N$. Suppose both
$$
u=a(i+2k)-a(i+1),\qquad v=a(i+2k)-a(i+2)
$$
belong to the indicated band. Then **pair_count** bounds the collection size by
$$
6Mp+|C|^2.
$$
For either coordinate separately, an uncrowded value costs at most $p$ samples since the two endpoints recover both indices. If both are crowded, $u-v=g_{i+1}$ determines $i$ because the input $x$ is fixed and its outputs increase strictly. Either coordinate now determines the common endpoint and hence $k$. Thus the square cost is paid once over **all lengths**, independently of the input alphabet.

## Getting many samples and pooling rows

Take natural parameters $K=32\cdot 2^h$, $n\le S^2$, $d>0$, $10K^2d\le U$. Put
$$
G=d[n(1+S)+3L]+6(n+1)L+12n(n+1)+1.
$$
Suppose $4K^2(G+d^2)\le Ud^2$. As in [Crowd](Crowd.md), use starts in row $x$ with $22U\le k f_i(x)\le24U$ for $32\le k<K$, removing starts too close to the end or with local cost at least $d^2$. The cost is summed over the following $2K$ positions starting at $i$. At each position it is $d$ times the sum of the nonsingleton count and the adjacent minimum, plus the squared lag-two change. The count lemma enough gives at least $hU/4$ samples. The full width lies in $[21U,26U]$, and deleting the first two gaps costs at most $d+25U/k$. This leaves both widths in the band (shifted_band).

Let $J$ be a nonempty set of labels with $f_n(r)\ge 40U$ for all $r\in J$, and take $p=\max J$. A common bound for the crowded set is
$$
2M|J||C|\le 4L+5n+2.
$$
To see this, let $R_r$ be the incoming labels at row $r$ with initial dummy zero. For $q\in C\cap R_r$, the transition $q\to r$ must have its input before the prefix has accumulated $p$ hits for $q$, since otherwise its output exceeds $p$. The input producing this $q$ therefore has frequency at most $M$ at the time and incurs at least $M$ nonsingletons. Charge it only to $r$, the gap two steps later. For missing labels $C\setminus R_r$, adjoining them to the distinct predecessors in $R_r$ gives
$$
2M|C\setminus R_r|\le 2\sum_{z\in R_r}(z+1)- f_n(r)^2 .
$$
Indeed each added term $z+1$ is at most $3M$ and $f_n(r)\ge4M$. The right sides sum to at most $2L+5n+2$ by the frequency identity (slack_pool). This proves crowded_pool. Together with the sample count it gives **pooled_escape**
$$
100(h-240p)U^3|J|^2\le (4L+5n+2)^2
$$
when $h>240p$.

## Summing the distribution and passing to limits

For **low_population**, choose $B>0$ in place of $U$ in the size and local cost hypotheses. They then hold for every $U\ge B$. Suppose $h>240P$ and
$$
(4L+5n+2)^2\le 100(h-240P)BV^2.
$$
Applying pooled_escape to the labels below $P$ with $f_n(r)\ge40U$ bounds their number by $V\sqrt B/U^{3/2}$. Group frequencies at $U=B,4B,16B,\ldots$. The group from $40U$ up to $160U$ contributes at most $160V\sqrt{B/U}$. Including smaller frequencies yields the finite Lean bound
$$
\sum_{p<P} f_n(p)\le 40BP+320V.
$$

For the stated paper consequence take $h=\lfloor(\log_2 n)/16\rfloor$, $S=\lceil\sqrt n\rceil$,
$$
B=\left\lceil n\left(\frac{Q^2}{P^2\log n}\right)^{1/3}\right\rceil,
\quad d=\left\lfloor B/(10K^2)\right\rfloor,
\quad V=\left\lceil (4L+5n+2)/\sqrt{100(h-240P)B}\right\rceil.
$$
Eventually $h-240P\gg\log n$, $n/\log n\ll B\ll n$, $K^2\ll n^{1/8}$ and $d\gg n^{7/8}/\log n$. The left side of the local cost hypothesis is $O(n^{21/8}\sqrt{\log n})$, whereas $Bd^2\gg n^{11/4}/(\log n)^3$. Both $BP$ and $V$ are $O(n(PQ^2/\log n)^{1/3})$. The proof does not assume a unique most frequent row. It does not currently bound $L$ or give the corresponding estimate at polynomial thresholds.
