# Small-gap density at square-root scale

[Density.lean](Density.lean) is a standalone Lean 4 file for [OEIS A399492](https://oeis.org/A399492). The main growth conjecture at [Left to Solve](https://lefttosolve.com/p/oeis-a399492) remains open. This note strengthens the prefix count in #3269809. It does not assume the high-tail targets proposed by @Feather1118 in #3270579.

## Exactly what is checked

Number the gaps $g_i=a(i+1)-a(i)$ starting at zero. Put

$$
D=262144(\lfloor\sqrt{n+2}\rfloor+1),\qquad b=\#\{0\le i<n:g_i<D\}.
$$

The Lean theorem **density_log** gives, for every natural $n$,

$$
n\le33000(\lfloor\log_2 n\rfloor+2)(b+1),
$$

using Lean's convention for the logarithm at zero. The theorem **density** allows any $k$ with $n<2^k$ in place of $\lfloor\log_2 n\rfloor+1$.

Thus at least $\Omega(n/\log n)$ positions have gaps $O(\sqrt n)$. This counts positions, not distinct values. The constants in the checked inequality are deliberately loose. The same order of magnitude holds below $c\sqrt n$ for **any fixed** $c>0$, with a constant depending on $c$. Apply the inequality to a prefix of length $\lfloor\alpha n\rfloor$ with $0<\alpha<1$ and $262144\sqrt\alpha<c$. The theorem **density_scaled** checks the finite rescaling. For any positive integer $m$ it replaces $D$ by $\lfloor\sqrt n/m\rfloor$ and the coefficient 33000 by $33001(1048576m)^2$. This rescaling says nothing about where those positions lie in later subintervals.

## How the estimate closes

Write $s_i=g_i+g_{i+1}$. Let $R_t(p)$ be one plus the number of pairs of sequence indices through $t$ at difference $p$. The response is $g_{i+1}=R_{i+1}(g_i)$. The first step is to make the counting parameter $S$ adjustable. We say $S$ fits if, for every natural $M$,

$$
\sum_{i<n+2}\left\lfloor\frac{2M}{s_i}\right\rfloor\le 4MS.
$$

Here and below $S$ is a positive integer. Initially $B=\lfloor\sqrt{n+2}\rfloor+1$ fits by adjacent-pair uniqueness. The endpoint argument from [Strips.md](Strips.md) still works with any fitting $S$. In particular long blocks of width at most $M$ through $a(n+1)$ number at most $8MS$, and an interval of differences of width $M$ has total response budget at most $4(n+2)+1+9MS$. See also @Mikurox on adjacent sums and first crossings, Left to Solve #3237079 and #3240401.

### First crossings

For a label $p<2X$, stop at the first time $R_t(p)$ reaches $X$, or at $n$ if it has not reached $X$. Counts increase by at most one per new endpoint. Every match paid for at that time is either a long block or a singleton $g_i=p$ whose response is at most $X$. Charge the latter to the two-gap block starting at $i$, of width at most $3X$. For each type the charges are injective across labels. Consequently, for $X\ge8$, any set of labels $p<2X$ with $4R_n(p)\ge X$ has size at most $384S$ (clipped and few_core). There is no additive $n/X$ term.

Put $(p,q,r)=(g_i,g_{i+1},g_{i+2})$. In one row $p$, the outputs $q$ are distinct. Summing their responses via the translated bound, then summing over active rows in $[X,2X)$, gives the theorem shell_bound

$$
U_X=\sum_{i<n,\ X\le p<2X,\ p\le4q}r
\le 4000(n+2)S+162XS^2.
$$

### Feeding the count back into the parameter

For $p\ge D$ with $p\le4q,4r$, charge $\lfloor M/p\rfloor$ using $X^2\lfloor M/p\rfloor\le4Mr$ on each dyadic shell. The geometric sum (good_cost) is at most $2048BSM/D$ when $S\le B$. If $p>4q$ or $p>4r$, charge one quarter of the corresponding later reciprocal, allowing two uses per position and two terminal exceptions. The exact bound in reciprocal for the total over $p\ge D$ is twice the good contribution plus $4(b+2)\lfloor M/D\rfloor$.

Now take $T=\lfloor\sqrt b\rfloor+1$. For spans below $T$, use at most $s$ pairs of sum $s$. The other spans starting at low gaps cost at most $b\lfloor 2M/T\rfloor$. At high gaps use the preceding reciprocal bound with numerator $2M$. The theorem improve uses strong induction to decrease a fitting $S$ whenever $S>4T$. Hence some positive $S\le4T$ fits.

### Summing over scales

The capped walk from [Walk.lean](Walk.lean) gives a cost at most $1+\log(n+1)$ per low start. For high starts the total walk cost is bounded by summing $U_X/X$ with $X=2^jD$. In upper_bound this is at most

$$
8000(n+2)S/D+162k S^2\qquad(n<D2^k).
$$

The first term is absorbed using $D=262144B$ and $S\le4B$. The second costs only $O(k(b+1))$ by the improved parameter. All steps through the finite density inequality are proved in the file.

## A separate bound on adjacent high gaps

Let $H$ count $0\le i<n$ with both $g_i,g_{i+1}\ge4X$. For $X\ge8$, $n<X2^k$, and any fitting $S$, **pair_tail** gives

$$
X H\le X+24000(n+2)S+324(k+1)XS^2.
$$

This uses a walk with the logarithm clipped below at $\log X$. To enter the high region from $p<X$ with $q\ge X$, use the same first-crossing bound followed by the translated estimate (launch_cost). The theorem fits_harmonic allows any positive integer $S$ with $2S\ge\sum_{i<n+2}1/s_i$.

For example, if this reciprocal sum is $o(\sqrt{n/\log n})$ on a subsequence, then only $o(n)$ adjacent pairs there can have both gaps above any fixed positive multiple of $\sqrt n$. This last asymptotic statement is a paper consequence, conditional on the reciprocal sum. The estimate leaves isolated high gaps and the total high-tail mass uncontrolled.

## Local extension (paper only)

Each fixed positive fraction of the prefix, taken as a consecutive interval, contains $\Omega(n/\log^2 n)$ occurrences of gaps $O(\sqrt{n\log n})$. This extends the single return in [Strips.md](Strips.md). It is weaker in scale and count than the prefix theorem above. Here are the boundary details needed when there may be small values inside the interval.

Take $[l,t)\subseteq[0,n)$ of length at least $\epsilon n$. Now $S=\lceil\sqrt{n+2}\rceil$, $D=\lceil C S\sqrt{\log(2n)}\rceil$, $b$ counts positions below $D$ in the interval, $B$ sums reciprocals of the other gaps there, and $J=B+\sqrt b$. Use $U_X$ only on this interval, over $X=2^jD\le n$. The number of relevant rows is $O(S)$ by few_core.

In the translated row estimate use the increment $R_t(p)-R_l(p)$. Matches internal to the interval cost $O(n+XJ)$ in total over the rows. This follows by charging singletons directly and longer blocks to the shorter end span as in Strips.md. For a crossing match of width $p<2X$, its end $j>l$ satisfies $a(j)-a(l)\le2X$. Hence there are only $O(X^{2/3})$ possible ends. Indeed in a segment of this span, the internal two-gap sums total at most $4X$. At most $O(X^{2/3})$ are below $X^{1/3}$ by pair uniqueness, and at most $4X^{2/3}$ are larger or equal. Each end and width determine at most one match. Therefore
$$
U_X\ll nS+SXJ+S^2X^{2/3}.
$$

Reciprocal charging inside the interval and the capped walk stopped at its last two positions give, as in Strips.md,
$$
B\ll (1+b)/D+nS/D^2+SJ/D+S^2/D^{4/3},
$$
$$
\epsilon n\ll (1+b)\log(2n)+nS/D+SJ\log(2n)+S^2/D^{1/3}.
$$

Absorb the $SB/D$ term in the first inequality and substitute. The boundary terms $S^3\log(2n)/D^{4/3}$ and $S^2/D^{1/3}$ are both $o(n)$. The term $nS^2\log(2n)/D^2$ is at most $n/C^2$. Choosing $C$ sufficiently large depending on $\epsilon$ leaves $n\ll_\epsilon(b+S\sqrt b)\log(2n)$, proving the stated count.
