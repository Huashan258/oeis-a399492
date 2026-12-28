# Fixed-label frequency bounds with arbitrarily many competing rows

Partial results for [OEIS A399492](https://oeis.org/A399492), [Left to Solve](https://lefttosolve.com/p/oeis-a399492). [Crowd.lean](Crowd.lean) checks the finite inequalities below. The limit statements are paper consequences. The conjectured $O(n^{3/2})$ upper bound remains open.

Use zero-based gaps $g_i=a(i+1)-a(i)$ and $f_n(p)=\#\{i<n:g_i=p\}$. Through the input $g_i$, let $w_i$ count matches of width $g_i$ using two or more gaps. Thus $g_{i+1}=2+f_i(g_i)+w_i$. Put $L=\sum_{i<n}w_i$ and $P=\sum_{i<n}(10w_i-9g_i)_+$. As in [Sparse.md](Sparse.md), the responses in a given input row increase strictly.

## Results

For integers $h>120p+40$, $K=4\cdot 2^h$, set
$$
Q(K,R)=200R^3+6R^2 K R^K,\qquad b=4(K+2).
$$
For every positive integer $C$ with $n\le C f_n(p)$ the theorem **frequency_obstruction** gives
$$
n^2\le Q(K,800CK^2)^2(L+n).
$$
No bound on the second-largest frequency is required. In particular along any subsequence with $L=o(n^2)$, every fixed label has frequency $o(n)$. The earlier single-row argument in #3273603 allows a much smaller maximum frequency if its second frequency is negligible. The present argument tackles competition between rows.

For $S\ge1$, $S^2\ge n+1$, set $J=4P+125(n+1)S$. Then **frequency_power** gives
$$
f_n(p)^b n^2\le 100Q(K,800K^2)^4(2n)^b J.
$$
Taking $S=\lfloor\sqrt n\rfloor+1$, this implies $f_n(p)=o(n)$ for fixed $p$ when $P=o(n^2)$. Under $P=O(n^{3/2})$ the stronger bound is $O_p(n^{1-1/(2b)})$. The exponent saving for any fixed label is extremely small. The required estimate on $P$ remains unproved.

The constants also give a moving threshold. Under $P=O(n^{3/2})$, for any fixed $0<\alpha<1/120$ the **total** number of occurrences of labels $p\le\alpha\log_2\log n$ is $o(n)$. Choose $h=120p+41$. Uniformly $K=O((\log n)^{120\alpha})$, $\log Q(K,800K^2)=O(K\log K)=o(\log n)$. Taking logarithms of the frequency inequality for positive frequencies gives $f_n(p)/n\le 2\exp(-\log(n)/(3b))$ eventually. This pays for summing over the indicated labels.

## Why many input rows can be handled together

1. **Select an early prefix.** Suppose $f_n(p)\ge40U$ and let $M=10U$. At the first time $N$ a row $x$ attains frequency $M$, every row has frequency at most $M$. For $2M+2\le q<3M$ call $q$ crowded if it has at least $p$ representations by differences through $a(N)$. Such a $q$ can only have sent $p$ before time $N$, which costs at least $M$ extra hits at the input that produced $q$. Values missing as predecessors of $p$ are controlled separately by the squared-frequency slack (holes). Hence by crowded_bound the number of crowded values times $M$ is at most $2L+3n+1$.

2. **Use entire words of inputs.** A block of $2k$ gaps starting at $i$ has input word $(g_i,g_{i+2},\ldots,g_{i+2k-2})$. Among blocks with an identical word, every paired output increases with the start, so total width increases strictly. If the input alphabet has size at most $R$, one width can occur at most $R^k$ times at this length. For uncrowded widths we instead count fewer than $p$ blocks across all lengths up to time $N$. The theorem packing sums both budgets over arbitrary families of starts with widths in the indicated interval.

3. **Produce many blocks.** Take $10K^2 d\le U$ with $d>0$. For $4\le k<K$ start at instances of row $x$ with $22U\le k f_i(x)\le24U$. There are at least $U/k$ starts before exclusions. Require $i+2K\le N$ and total cost below $d^2$ on the window of $2K$ indices beginning there. The per-index cost is
$$
d\big(w_j+\min(g_j,g_{j+1})\big)+(g_{j+1}-g_{j-1})^2,
$$
with dummy predecessor zero. The earlier [variation and overlap inequalities](Variation.lean) control its sum. At retained starts the $k$ peaks stay in $[21U/k,25U/k]$ by telescoping the lag-two changes. Every paired input is at most $d$ and has frequency at least $d$ by the response formula. Thus $R\ge n/d$ suffices. The widths lie in $[2M+2,3M)$ (width_band). For few enough excluded starts the retained family sizes sum to at least $hU/4$ by dyadic grouping (enough).

4. **Compare the counts.** In scaled_escape take $U=10K^2d$, $400K^2d\le f_n(p)$ and $n\le Rd$. If $Q(K,R)^2(L+n)<n^2$, the number of excluded starts is at most $U/(2K)$, and crowded widths cost at most $M$ blocks in total. The other widths cost at most $3Mp$. Consequently $hU/4\le M(3p+1)$, a contradiction. Rounding $d$ down from $f_n(p)/(400K^2)$ gives frequency_obstruction, handling the small cases directly. The one-sided inequality from [Parametric.lean](Parametric.lean) with parameter $10Q^2$ gives overflow_obstruction. Setting $C=\lfloor n/f_n(p)\rfloor+1$ for a positive frequency and using $Q(K,CR)\le C^{K+2}Q(K,R)$ gives frequency_power.
