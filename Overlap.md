# A weighted triangle bound and the cost of adjacent minima

Partial results for [OEIS A399492](https://oeis.org/A399492) and [Left to Solve](https://lefttosolve.com/p/oeis-a399492). **The upper bound remains open.** The finite estimates below are checked in [Overlap.lean](Overlap.lean). The passage to a limit and the evaluations of integrals are on paper.

We build on the array definition by @gblacher2, adjacent-pair uniqueness credited to Yu Masumoto, the forced two-gap counts of @Mikurox and Huashan258 on the problem board, and [Ascent](Ascent.md). The lower estimate improves our earlier board note #3246509 (0.483523379...) and the $\sqrt{2}/3$ bound attributed to Paul Agyemang in OEIS. No claim of priority.

Use $g_i=a(i+1)-a(i)$, $A=a(n+1)$, and edges $(g_i,g_{i+1})$ for $0\le i<n$. In particular $A$ here includes the last output. Write $f_p$ for the number of edges starting at $p$, $w_i$ for the number of nonsingleton blocks of sum $g_i$ in $g_0,\ldots,g_i$, $W_p=\sum_{i<n:g_i=p}w_i$ and $L=\sum_p W_p$. Outputs in each row $p$ strictly increase, since each visit adds at least the new singleton. At visit $j$ (from 1) the output is $1+j+w_i$. Thus the output sum $Q_p$ satisfies $2Q_p=f_p^2+3f_p+2W_p$.

## A lower bound for the sequence

The pointwise version below implies
$$
\liminf_{n\to\infty} a(n)/n^{3/2}\ \ge\ \sqrt{320/1327}=0.4910656176\ldots
$$

Fix an integer $D\ge1$. For $1\le p\le D$ set $d=D-p$. Define the cost $Z_p$ by charging $d-y$ for each missing output $1\le y\le d$ and $y-d$ for each present output $y>d$. Then
$$
2Z_p=2Q_p-2df_p+d(d-1)=(f_p-d)(f_p-d+1)+2f_p+2W_p.
$$
The Lean definition twiceZ uses natural subtraction, justified by this nonnegativity. Summing and ignoring rows above $D$ in the signed edge cost (their terms are positive) gives
$$
\sum_{p=1}^D Z_p\le 2A-Dn+\frac12\sum_{p=1}^D(D-p)^2.
$$

Call an ascent $r\to x$ supported if $r\to x-r$ occurs. Its smaller output must have occurred earlier. Let $s_x$ count such arrivals whose destination index is still below $n$. At the $j$-th such arrival at $x$, the $j$ distinct preceding blocks $(r,x-r)$ are already available, since the sources are distinct. Even the weaker bound $W_x\ge s_x(s_x-1)/2$ suffices. In Lean, linked_low bounds the number of supported visits with $w_i<H$ by $H$. Summing these threshold estimates gives linked_energy, hence $2Z_x\ge s_x^2$ (triangle_row).

Reserve a fraction $\beta_x=1/2$ of $Z_x$ if $2x\le D$, and $\beta_x=1$ otherwise. Put
$$
c_x=\min(x/2,(D-x)/6),\qquad
\lambda_{r,x}=\min(c_x,(D-x-r)/2)
$$
for $1\le r<x,\ r+x\le D$. We want to pay every such pair its weight.

* If both edges occur, the number of these pairs for a given $x$ is at most $s_x+1$ (good_card), allowing the terminal edge. Their total weight is at most $\beta_x Z_x+c_x^2/(2\beta_x)+c_x$ by completing the square.
* Otherwise use the missing outputs in row $r$, where $2r<D$. A missing $y$ can be charged only for $x=y$ or $x=y+r$. Put $v=D-y$. When $v<2r$ only the first can contribute, at most $(v-r)/2$. When $v\ge 2r$, the two weights sum to at most $(2v-r)/6\le(v-r)/2$. Thus the unused half of $Z_r$ covers all these charges (price_capacity, missing_price, hole_cost).

Consequently
$$
Dn+\sum_{r,x}\lambda_{r,x}\le
2A+\sum_{x=1}^D\left(\frac{(D-x)^2}2+\frac{c_x^2}{2\beta_x}+c_x\right).
$$
This is **finite_lower** multiplied by the reciprocal of 72. The Lean prices are six times the weights. The bound holds without any growth assumption.

For the leading cubic term take $t=x/D$, $b=1-t$, $c=\min(t/2,b/6)$ and the same fraction $\beta$ split at $1/2$. The net gain divided by $D^3$ tends to the integral from 0 to 1 of
$$
F(t)=\int_0^{\min(t,b)}\min(c,(b-u)/2)\,du-c^2/(2\beta).
$$
These are Riemann sums of bounded piecewise polynomial functions on a polygon and an interval. Boundary cells contribute $O(1/D)$ after normalization, as do the interior approximation errors and the linear correction $\sum c_x/D^3$. Splitting the inner integral at $b-2c$ gives, in order,

| Range | $F(t)$ |
|---|---|
| $0\le t\le 1/4$ | $t^2/4$ |
| $1/4<t\le 2/5$ | $tb/6-b^2/36$ |
| $2/5<t\le 1/2$ | $tb/6-b^2/36-(5t-2)^2/36$ |
| $1/2<t\le 1$ | $b^2/8$ |

Integrating gives $1/768+[(b^2/12-7b^3/108)]_{1/2}^{3/4}-1/4320+1/192=113/8640$. Hence
$$
2A\ge Dn-(1327/8640)D^3-O(D^2).
$$
Take $D=\lfloor\sqrt{2880n/1327}\rfloor$ and divide by $2n^{3/2}$. Shifting the index by one does not change the liminf.

## A pointwise version, including small indices

In fact for every integer $N\ge0$,
$$
1327\,a(N)^2\ \ge\ 320\,N^3.
$$
This section gives a second derivation of the constant. It combines finite_lower, a paper subdivision of the sums, Lean algebra checks (polynomial20 and round20), and a reproducible **exhaustive integer check** for the finite initial range. The combined theorem has not been formalized end to end.

For $D=20k$, let $G$ be the sum of the integer prices in finite_lower, and $C$ the sum of $36(D-x)^2$ plus correction. Then
$$
3(C-12G)=265400k^3-11730k^2+451k.
$$
Here are the reindexing details for checking the identity. Write $Q_m(a,b,c)=\sum_{i=0}^{m-1}(ai^2+bi+c)$ and $d=20k-x$.

* For $1\le x\le5k$ every $1\le r<x$ pays $3x$, giving $Q_{5k}(3,3,0)$ with $i=x-1$. For $5k<x\le8k$ they pay $d$, giving $Q_{8k}(-1,20k-1,0)-Q_{5k}(-1,20k-1,0)$.
* For $8k<x\le20k$, first allow $1\le r\le d$. The sum at $d$ is $H(d)=md+3(d-m-1)(d-m)/2$ with $m=\lfloor 2d/3\rfloor$. The first $m$ prices equal $d$ and the rest equal $3(d-r)$. Group $0\le d<12k$ in triples. Direct substitution gives $H(3i)+H(3i+1)+H(3i+2)=(45i^2+21i+4)/2$. Remove the forbidden $x\le r\le d$ when $8k<x\le10k$. Since $x>2d/3$, their sum is $3(d-x)(d-x+1)/2=6i^2+3i$ with $i=10k-x$. Thus this last part of $G$ is $Q_{4k}(45/2,21/2,2)-Q_{2k}(6,3,0)$.
* In $C$ sum the square term over $0\le d<20k$. The correction for $x\le5k$ is $18x^2+36x$. For the rest it is $2d^2+12d$ if $10k\le d<15k$ and $d^2+12d$ below that. This gives exactly cost20. The Lean proof evaluates these quadratic sums by induction and polynomial normalization.

Take $N\ge56444$, $t=\sqrt{36N/6635}$ and $k=\lfloor t+1/2\rfloor$. Then $k\ge18$. Substituting $n=N-1$ in finite_lower gives
$$
432a(N)\ge4320kN-265400k^3+11730k^2-4771k.
$$
The first two terms equal $530800t^3-265400(k-t)^2(k+2t)$. The loss is at most $66350(3k+1)\le11730k^2-4771k$ for $k\ge18$. Therefore $432a(N)\ge530800t^3$, which gives the claimed inequality by squaring.

For $0\le N<56444$ run [CheckLower.py](CheckLower.py) with Python 3.8 or later. It computes $a(N)$ from the defining recurrence for $N<40$. Thereafter set $D=1+\lfloor\sqrt{2880N/1327}\rfloor$ and use the integer lower bound $B=72D(N-1)+12G-C\le144a(N)$ directly from finite_lower, now evaluating the original sums for arbitrary $D$. For the first 40 terms use $B=144a(N)$. For **each** index the checker verifies $B\ge0$ and $1327B^2\ge320\cdot144^2N^3$. It uses integer square roots and integer arithmetic only, with no extrapolation.

## A necessary condition for the desired upper bound

Put $B=\sum_{i<n}\min(g_i,g_{i+1})$. The Lean results overlap_linear, adjacent_product and product_cost give
$$
B\le26L+41n+8,\qquad n^3+9B^2\le18BA,\qquad
n^3\le18(26L+41n+8)A.
$$
In particular, **if** $A=O(n^{3/2})$, then $L=\Theta(n^{3/2})$, since $L\le A$. An approach requiring $L=o(n^{3/2})$ cannot establish the conjecture.

Here are the main steps. In each source row $r$, replace every unsupported ascent output $x$ by $x-r$. These replacements are distinct and avoid all original outputs. Comparing their sum with the triangular minimum shows the total savings are at most $2f_r+W_r$ (shift_cost). Transfer each saving to the next index as a fee, with initial fee zero. Their sum through index $n-1$ is at most $2n+L$.

Let $S_p$ be the set of predecessors at visits to $p$ (dummy zero at index zero), of size $f_p$ by pair uniqueness. Set $E_p=2\sum_{z\in S_p}(z+1)-f_p^2$. This is nonnegative and $\sum E_p\le 2L+5n+2$ by telescoping and the output formula. Put $m=\min(p,f_p)$. Of $0,\ldots,m-1$, let $b$ be missing from $S_p$ in number. Adjoining these labels to $S_p$ gives $(f_p+b)^2\le f_p^2+E_p+2bm$, so $b^2\le E_p$. The others belong to the supported visits or to the remaining arrivals from below, including the dummy. Their respective counts $s,u$ satisfy $s^2\le4W_p+2f_p$ by linked_square and $u^2\le 2\sum_{\text{row }p}\mathrm{fee}+f_p$ by distinctness of the latter fees. Thus $m^2\le3(b^2+s^2+u^2)$, giving
$$
\sum_p\min(p,f_p)^2\le24L+36n+6
$$
(core_total). Count each edge minimum at the larger endpoint. In row $p$ the incoming and outgoing labels at most $p$ have combined sum at most $m^2+(3f_p+E_p+2W_p)/2$. For $f_p\le p$ use the full sums, otherwise use two copies of $1+\cdots+p$. The terminal endpoint adds at most $n+1$, proving the first estimate.

Finally group edges by minimum $s$, with counts $k_s$. Twice the maximum, minus one for a descending edge, gives distinct positive codes in each group. The triangular minimum gives $\sum k_s^2\le 8A-4B$. With $z_s=(3B-ns)_+$, we have $\sum z_sk_s\ge2nB$ and $3n\sum_{s\ge1}z_s^2\le(3B)^3$ by telescoping consecutive cubes. Cauchy-Schwarz gives the second estimate for $n>0$, and the zero case is immediate.
