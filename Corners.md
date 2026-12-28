# Three-gap representations and the corners theorem

Partial results for [OEIS A399492](https://oeis.org/A399492) on [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The growth conjecture remains open. [Corners.lean](Corners.lean) uses the [Ajtai–Szemerédi corners theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/Corner/Roth.lean) via corners_theorem_nat.

Write $g_i=a(i+1)-a(i)$, $s_i=g_i+g_{i+1}+g_{i+2}$ and
$$
T_3(n)=\sum_{0\le i<n}\#\{j\ge0:j+3\le i+1,\ s_j=g_i\}.
$$
This counts exactly the three-gap terms actually used to produce $g_1,\ldots,g_n$. Define $B_p=\{0\le j<n:s_j=p\}$, $C_p=\{j\in B_p:s_{j+1}=p\}$ and $Q(n)=\sum_{i<n}|C_{g_i}|$. The latter quantity allows lookahead for an upper bound.

**Lean result.** For every positive integer $b$, for all sufficiently large $n$,
$$
16b T_3(n)\le (b+1)n^2,\qquad bQ(n)\le n^2.
$$
This is sixteenth, in particular $\limsup T_3(n)/n^2\le1/16$ and $Q(n)=o(n^2)$. It does not bound all contributions to $a(n)$ by $n^2/16$.

**Paper consequence.** Applying the high-input estimates of [Triple.lean](Triple.lean) to the finite inequality joint gives
$$
\limsup_{n\to\infty}\frac{a(n+1)+T_3(n)}{n^2}\le 1/6 .
$$
The asymptotic combination across the standalone files is on paper. Section 4 gives a further necessary condition in the equality case of [Packing.md](Packing.md).

## 1. A forbidden corner

Equal input labels have strictly increasing successors (row). Thus an ordered pair of successive gaps determines its position. On any set of positions with $s_i=p$ and $g_i<g_j\Rightarrow g_{i+3}<g_{j+3}$, the pairs $(g_i,g_{i+1})$ form a corner-free set. To see this take three putative triples
$$
A=(x,y,z),\qquad B=(x,y+d,z-d),\qquad C=(x+d,y,z-d).
$$
For $d>0$, the first row $x$ forces $A$ earlier than $B$. The common third label $z-d$ forces $B$ earlier than $C$ by the return condition. The common second label $y$ forces $C$ earlier than $A$. For $d<0$ all three inequalities reverse. This proves no_corner. Since coordinates lie in $[0,p)$, thin follows by applying corners_theorem_nat.

For $i\in C_p$, subtraction gives $g_{i+3}=g_i$, so the condition holds. Hence $|C_p|=o(p^2)$ uniformly in the prefix length as $p\to\infty$ (thin_runs). In particular when $p=O(\sqrt n)$, $|C_p|=o(n)$, using the trivial bound $p^2$ for bounded $p$.

## 2. Weighted estimates

Take $S=\lfloor\sqrt n\rfloor+1$, a positive integer $m$, and $D=mS$. For $p\le D$, using density $1/m^3$ in the corners theorem gives
$$
m|C_p|\le S^2 + mK_m^2
$$
where $K_m$ is the threshold in small_runs. For $p>D$, single_budget gives $m f_n(p)\le 11(n+1)$, where $f_n$ counts the input gaps. Since $\sum_p|B_p|\le n$, the contribution of large labels to either $Q$ or $T_3$ is at most $11(n+1)n/m$. This proves the weighted bound on $Q$ after including the small labels.

Write $W,U,V$ for the counts of low-low, low-high and high-high transitions among $i<n$, where low means $g_i\le D$. For $p\le D$, starts in $B_p$ and their shifts by one are all low-low starts through index $n$. Intersections cost at most $|C_p|$. Thus
$$
2|B_p|\le W(n+1,D)+|C_p|
$$
by low_blocks. Low outputs cost at most $nD$ in total. Large inputs were already paid for. The remaining low-high transitions cost at most $U W(n+1,D)/2$ plus half the repeated-start error. Use $W(n+1,D)+2U\le n+2$. Explicitly load_bound gives
$$
16mT_3(n)\le m(n+2)^2+16m^2nS+8n(S^2+mK_m^2)+176(n+1)n.
$$
Theorem eventual uses $n\ge (2m^2+1)^2+mK_m^2$. Taking $m=416b$ proves sixteenth. The resulting threshold is extremely large.

## 3. A joint bound

Let $H_{\ge3}(n,p)$ count matches of width $p$ containing at least three gaps, ending by vertex $n$. Then long_plus_three gives, for $p\le D$,
$$
H_{\ge3}(n,p)+|B_p|\le W(n,D)+|C_p|.
$$
Shift each long match start $j$ to $j+1$, a low-low start. If $s_{j+1}=p$, its target $j+4$ must be strictly after the original target. The latter must therefore be $j+3$, forcing $j\in C_p$. Distinct sources and distinct shifted starts make this a cardinality bound.

At low input $g_i$, singleton matches cost at most $U(i+1,D)+D+1$ by adjacent uniqueness, and two-gap matches cost at most $D+1$ by their first labels. Combining with the preceding inequality gives launch_bonus. Let $E_i=(3g_{i+1}-2W)_+$ on high-high transitions and zero elsewhere. Summing with the transition counts as in [Triple.md](Triple.md), joint proves
$$
6(a(n+1)+T_3(n))\le(n+1)^2+6+n(12D+24)+6Q(n)+6\sum_{i<n,\ g_i>D}|B_{g_i}|+2\sum_{i<n}E_i.
$$
Take $m=\lceil n^{5/12}\rceil$ and $D=mS$. The large-input sum is $o(n^2)$ by heavy_inputs. Use sixteenth for $Q(n)$ independently of this growing $m$. For $E_i$, apply triple_energy and excess_total from Triple.lean with block cutoff $\lceil n^{1/4}\rceil$ and jump cutoff $\lceil n^{1/12}\rceil$. As $D\asymp n^{11/12}$ the excess is $O(n^{23/12})$. This proves the joint paper consequence.

## 4. Consequence for the isolated-high case

Assume the paper equality scenario of [Packing.md, section 5](Packing.md#5-what-equality-would-require). Use its cutoff $D$ and prefix $k$, with $W(k,D)\sim n/4$ and $U(k,D)=o(n)$. Its dominant input $p=\Theta(\sqrt n)$ has $3n/16+o(n)$ matches by vertex $k$. At most $U(k,D)+2(D+1)=o(n)$ have length one or two by pay_short. By thin_runs and long_plus_three the number of length-three matches is therefore at most $n/16+o(n)$. At least $n/8-o(n)$ matches have length four or greater. They are available for $3n/8-o(n)$ later queries of $p$. Thus length at least four must contribute at least $(3/64-o(1))n^2$ in this scenario. No contradiction has been obtained.

The sequence definition follows @gblacher2. Earlier adjacent counting is due to @Mikurox (Left to Solve #3237079 and #3240401). See [Shift.md](Shift.md) for alchemist2014's related shift estimates and [Packing.md](Packing.md) for the previous partial bound. No experiment is used as a proof.

## 5. A finite set of return lengths forced by equality (paper)

In the same hypothetical equality case, pass to a further subsequence. There must be **one fixed integer $4\le l\le7$** for which at least $(5/512-o(1))k$ starts satisfy
$$
a(i+l)-a(i)=p,\qquad g_{i+l}=g_i .
$$
Here $p$ may vary with the prefix. This is a necessary condition for the extremal scenario, not a disproof of that scenario.

First, balance gives $k\sim n/4$ since $W(k,D)\sim n/4$, $U(k,D)=o(n)$ and $V(n,D)=o(n)$. By the response estimate at the end of [Packing.md](Packing.md), all but $o(n)$ labels in $[3n/16,9n/16]$ have final response $p+o(\sqrt n)$ uniformly. The **unrestricted** bin estimate of its section 2, before division by three, bounds the total response there by
$(3n/8)(2\sqrt{2W(n,D)}+o(\sqrt n))$. Hence $p\le(2\sqrt2+o(1))\sqrt k$.

List the $r=(3/4+o(1))k$ width-$p$ matches through vertex $k$ in source order. Targets are in increasing order too. Among successive matches at most $k+1-r$ pairs skip a source index and at most that many skip a target index. Consequently at least $3r-2k-3$ pairs advance both indices by one. Writing the first match as $(i,i+l)$ gives the displayed return relation. Lengths one and two account for $o(k)$ terms by pay_short. Length three costs $o(k)$ by thin_runs, since the next match also has length three.

There is additional spacing. After an alignment $(i,j),(i+1,j+1)$, row gives $g_{i+1}<g_{j+1}$ since $g_i=g_j$ and $i<j$. Thus $a(i+2)+p$ lies strictly between $a(j+1)$ and $a(j+2)$. The index $i+2$ cannot be a source. In particular aligned starts are at least three indices apart.

Let $M$ count aligned starts of length at least eight. For each one use the first eight two-gap spans $u_j=g_j+g_{j+1}$ starting there. Their sum is at most $2p$: indeed all $l$ such spans together sum to exactly $2p$ because $g_{i+l}=g_i$. Each span index is used at most three times by the spacing just proved. For every integer $h>0$,
$$
M(8h-2p)
\le 3\sum_{j<k}(h-u_j)_+
\le 3\sum_{s=1}^h(s-1)(h-s)
=(h^3-h)/2.
$$
The second inequality uses adjacent uniqueness. Taking $h=\lceil3p/8\rceil$ gives $M\le 27p^2/1024+O(p+1)\le(27/128+o(1))k$. Subtraction leaves at least $(1/4-27/128-o(1))k$ aligned returns over four lengths. Pigeonholing and passing to a subsequence proves the claim.

To exclude equality it would therefore suffice to prove a uniform $o(p^2)$ estimate for the displayed returns at each of those four lengths. The three-gap corner proof uses a third label determined by the first two and $p$, which is precisely the step that fails at length four.
