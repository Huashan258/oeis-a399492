# Exact returns at sublinear scales

Partial results for [Left to Solve](https://lefttosolve.com/p/oeis-a399492), [OEIS A399492](https://oeis.org/A399492). See [Stream](Stream.md) for the fixed linear scale and the saturation argument, [Window](Window.lean) for the row Lipschitz bound and [Variation](Variation.lean) for the squared changes. [Excursion.lean](Excursion.lean) includes the needed finite arguments in one standalone file. The asymptotics below are paper deductions. The upper bound on $a(n)$ remains open.

## What happens to a frequent label?

Use the notation of the [README](README.md). Write $f(p)$ for the number of occurrences of $p$ among $g_0,\ldots,g_{n-1}$, and put $R=n^2/(L+n)$. Assume $R\to\infty$ along the prefixes considered. The following estimates are uniform in $p$, including labels varying with $n$.

* For every integer $1\le Q\le R$, all but $O(n(Q/R)^{1/7})$ occurrences **per label** have their next $Q$ returns within the prefix at one and the same even spacing $2d=O((R/Q)^{1/7})$. At each of those returns the following gap increases by exactly one and $w$ is unchanged. The constants are absolute.
* Consequently if $M\ge1$ and $M^7=o(R)$, given $\epsilon>0$, for every $p$ all but $\epsilon n/M$ occurrences have $\lfloor c_\epsilon R/M^7\rfloor$ consecutive such returns with $d=O_\epsilon(M)$. For $f(p)\ge n/M$ this covers at least a $1-\epsilon$ fraction.
* For a different, global count let $M^7=o(R)$. Among **all** starts at height at least $n/M$, at most $\epsilon n$ fail to have a stretch of length $\lfloor c_\epsilon R/M^6\rfloor$ and period $O(M)$. This bound can be vacuous if high starts are rare.

For instance if $L=O(n^{3/2})$, the first count for any fixed $Q$ is $O_Q(n^{13/14})$. The second applies to every label of frequency at least $n^{13/14+\eta}$ for fixed $0<\eta<1/14$, giving $\Omega_\epsilon(n^{7\eta})$ consecutive equal return distances. No hypothesis that such a label exists is used.

A stretch starting at $i$ means that the first $d$ labels $p_j=g_{i+2j}$ are distinct and, writing $x_j=g_{i+2j+1}$, we have
$$
 p_{j+d}=p_j,\qquad x_{j+d}=x_j+1\quad(0\le j<H).
$$
The strict increase of responses along one label precludes an intermediate occurrence between matching positions. The formula $g_{i+1}=f_i(g_i)+2+w_i$ now gives equality of the two $w$ values. See consecutive_response and phase_returns. The first statement uses stretches of length $H=Qd$, so the period can vary from start to start.

## Controlling a whole segment with a single budget

Take integers $1\le t\le n$, $b\ge1$. Let $U=\{p:f(p)\ge b\}$, $m=|U|\le n/b$. In a walk with colors in $A$, assume two positions of the same color have values differing by at most twice their index distance. Then
$$
 (|z_l-z_r|-2(r-l))_+^2\le |A|\sum_{l\le j<r}(z_{j+1}-z_j)^2 .
$$
Skip from the left endpoint to the last occurrence of its color. Pay for the next edge, if present, and recurse on the remaining suffix with that color removed. Skipped distances sum to at most $r-l$ and at most $|A|$ individual edges remain. Apply Cauchy–Schwarz (shortcut, excursion).

For slots of one parity clip the height $g_{i+1}$ from below at $b+t$. Color by $g_i$ if in $U$, using one extra color otherwise. At noncostly slots ($w_i<t$), the extra color has constant clipped value by response_eq. Equal actual labels obey the required bound by row_lipschitz. Let $V_i=(g_{i+1}-g_{i-1})^2$ with $g_{-1}=0$. Clipping only reduces changes. Let $C$ count costly slots and let $J$ collect these and the slots of exceptional height at least $b+t+1$ as in Stream. Then
$$
 t C\le L,\quad 2t|J|\le4L+m(4L+5n+2),\qquad
 \sum V_i\le V=6(n+1)L+12n(n+1)+1.
$$
Charge each slot $4t+4(m+1)V_i+t^2 [i\in J]$. A segment of total charge below $t^2$ has fewer than $t/4$ slots, avoids $J$, and has clipped diameter at most $t$ by the walk inequality (confined).

Set $X=\max(b+3t+3,1+C+m)$. For a start of height $x\ge X$ outside the strips $[f(p)-2t,f(p)+2t+2]$ for $p\in U$, all heights of its segment are within $t$ of $x$ without clipping. Stream's band_periods applies on that whole segment. At most $(m+1)(H+1)$ such starts fail, including the end loss (seg_bound). Cut greedily on each parity, setting aside the slot that reaches the budget and starting afresh. Each cut costs at least $t^2$ across its piece and that slot. Thus the total of these failures is at most
$$
 F=((m+1)(H+1)+1)\left(2+\frac{4tn+4(m+1)V}{t^2}+|J|\right).
$$
See cut_budget, parity_bound and global_miss.

## Counting and optimizing

For all starts at height at least $X$, excursion_periods bounds failures by
$$
 C+m^2(4t+3)+F .
$$
Each strip height is used at most once per noncostly source in $U$. For a **fixed** label, each height occurs at most once even including costly slots. Thus uniform_row bounds failures among all occurrences of that label, including low heights and the reserved tail, by
$$
 X+m(4t+3)+2(H+m)+F .
$$
This saves a factor $m$ in the strip term. The integer Lean inequalities are multiplied by $t^2$.

### Counting returns instead of slots

The key improvement for a fixed label is to require $Q$ cycles directly. On a saturated segment with $s\le m$ labels, discard the last $(Q+1)s$ slots. At each remaining start $l$ take the largest distinct prefix length $d\le s$. If length $d+1$ stays nondistinct over the next $Qd$ starts including $l$, the block lemma gives the desired stretch. Otherwise length $d+1$ is distinct by $l+Qd$ and stays distinct wherever it fits. For fixed $d$, all failing starts of this type are therefore within $Qd$ slots of the first one (right endpoint excluded). Two such starts with the same label are at least $d$ apart by distinctness. There are at most $Q$ of them. This is delayed_bound and row_cycles in Lean.

The finite assembly is verified in uniform_cycles. In each low-charge segment with any eligible occurrence of the specified label, use that occurrence as the center in confined and the Run construction of band_periods. The bound from row_cycles, including the discarded tail, is $(2Q+1)m$ per segment. Every successful stretch fits in that segment so the corresponding returns occur before $n$. Greedy cutting as above and counting the excluded starting heights and reserving the last $2(Q+1)m$ positions gives at most
$$
 X+m(4t+3)+2(Q+1)m+((2Q+1)m+1)\left(2+\frac{4tn+4(m+1)V}{t^2}+|J|\right)
$$
exceptions per label. The separate uniform_row inequality above uses a fixed number of slots and is fully formalized.

### Rates

Take $b=\lfloor\beta n/M\rfloor$, $t=\lceil\tau n/M^2\rceil$ with fixed positive $\beta,\tau\le1$ and $1\le M^7\le R$. Then $m\le2M/\beta$, $C=O_\tau(nM^2/R)$ and $M^2=o(n)$. The parenthesis in the last display is $O_{\beta,\tau}(M^5 n/R)$ by the bounds on $|J|,V$ and $R\le n$. The tail term is $O_\beta(QM)$, absorbed by $O_\beta(QM^6 n/R)$. Taking $\beta=\tau=1$ and $M=(R/Q)^{1/7}$ gives $O(n/M+QM^6 n/R)=O(n/M)$, uniformly for the entire stated range. The second result follows by taking $Q=\lfloor c_\epsilon R/M^7\rfloor$ with small enough $c_\epsilon$.

For the global version take $\beta=1/2$ and sufficiently small $\tau$ so $X\le n/M$ and $m^2(4t+3)\le\epsilon n/3$. Now $C=o(n)$ and $F=O_{\beta,\tau}((H+1)M^6 n/R)$. Choose $c_\epsilon$ small in $H=\lfloor c_\epsilon R/M^6\rfloor$.

These estimates constrain the order of returns. They do not bound the total mass concentrated on long regular stretches or exclude large $L$.
