# Bounded response increments and the cost of low inputs

Partial progress on [OEIS A399492](https://oeis.org/A399492) for [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The exponent $3/2$ remains open.

**Paper result.** The argument below gives
$$
\limsup_{n\to\infty}a(n)/n^2\le 2/15 .
$$
This improves the paper coefficient $9/64$ in [Packing.md](Packing.md). [Window.lean](Window.lean) verifies row_lipschitz, aligned_exception, area and optimize_window. The missing-position count, product cutoff and asymptotic combination with earlier results are paper arguments. The strongest end-to-end Lean upper bound on the full sequence here is still one_sixth in [Triple.lean](Triple.lean).

## 1. A small adjacent product after an exceptional alignment

Write $g_i=a(i+1)-a(i)$. Let $r_m(d)$ count pairs $0\le i<j\le m$ with $a(j)-a(i)=d$. The recurrence gives $g_{i+1}=1+r_{i+1}(g_i)$. If $i<j$ and $g_i=g_j$, then
$$
1\le g_{j+1}-g_{i+1}\le j-i .
$$
The new singleton gives the lower bound. Each newly available terminal vertex gives at most one new match, proving the upper bound. In particular ordered pairs of adjacent gaps are unique.

Fix $1\le d\le D$. An alignment consists of two matches $(i,j),(i+1,j+1)$ of difference $d$. Then $g_i=g_j$, and with $e=g_{j+1}-g_{i+1}$,
$$
a(j+2)-d=a(i+2)+e,\qquad 0<e\le j-i.
$$
Thus $i+2$ cannot be a source, since its translate lies strictly between $a(j+1)$ and $a(j+2)$. If $j+2$ is a target, its source is at least $i+3$, so $g_{i+2}\le e$. If $g_{j+1}>D$ and $j\ge i+2$, then $g_i+g_{i+1}\le d\le D$, so $g_i<e$. In either case, for $j\ge i+2$,
$$
\min(g_i,g_{i+2})g_{i+1}\le (j-i)g_{i+1}.
$$
This is aligned_exception. The omitted case $j=i+1$ forces the pair $(d,d)$ and occurs at most once.

For any subset of matches of length at least two, area gives
$$
\sum (j-i)g_{i+1}\le 2md .
$$
Indeed for each cut $i\le y<j$, the intervals $[a(i+1),a(i+2)]$ have disjoint interiors and lie within $[a(y)-d,a(y)+d]$. Sum over $0\le y<m$.

Consequently the number of exceptional alignments in either case is at most
$$
1+2K(1+\log K)+2md/K
$$
for every positive integer $K$. For products at most $K$, each of the two adjacent-pair orientations costs at most $\sum_{x\le K}\lfloor K/x\rfloor$ by uniqueness. All larger products pay from area. With $m\le n$, $K=\lceil\sqrt{nD}\rceil$ and $D\log^2 n=o(n)$ this bound is $o(n)$ uniformly.

## 2. Charging a missing target after an alignment

Let $L_m$ be the count of low gaps ($g_i\le D$) at $i<m$ and let $U_m$ count low-to-high transitions there. Let $X,Y$ be the source and target sets of the $r=r_m(d)$ matches. Each source is a low gap index, and each target lies one index after a low gap. Both sets have size $r$. Use the following three cases for each match.

* If $i+1\notin X$, charge that missing source. If it is outside the low indices below $m$, use a low-to-high transition or the end boundary. This costs at most $L_m-r+U_m+1$.
* If $i+1\in X$ but $j+1\notin Y$, charge the missing target $j+1$. The target of $i+1$ is after $j$, and the distance from $a(j)$ to it is $g_i\le d$, so $g_j$ is low.
* Otherwise order forces an alignment. Charge $j+2$ as a missing target after a low gap, except when $j+2>m$, $j+2\in Y$ or $g_{j+1}>D$. The first exception costs at most one and the others are covered by section 1.

The last two cases **share a single budget** $L_m-r$. Each is injective. For a collision the second case would use the match $(i+1,j+1)$ of the alignment in the third case, requiring $i+2\in X$, already excluded. This gives
$$
3r_m(d)\le 2L_m+U_m+o(n)
$$
uniformly over the stated range. This replaces the third missing-source charge in [Shift.md](Shift.md) with a disjoint missing-target charge.

## 3. Summation

Use exactly the cutoff of [Packing.md, section 1](Packing.md#1-a-cutoff-with-few-entries-into-high-runs), which satisfies $D\le n\exp(-\sqrt{\log n})$, hence the additional logarithmic condition. Write $W,U,V$ for low-low, low-high and high-high counts at $i<n$. At the $j$-th low-to-high transition $i$, we have $L_{i+1}\le W+j$ and $U_{i+1}=j$. The output is at most $2W/3+j+o(n)$. The total of these outputs is thus at most
$$
2WU/3+U^2/2+o(n^2).
$$

Along a subsequence as in Packing.md, write $(W,U,V)/n\to(w,u,v)$ and let $y$ be the normalized high-high output sum. Then $w+2u+v=1$. Keep the two bounds from sections 1 and 3 there,
$$
y\le 2wv/3,\qquad y\le (8wv+2w^2)/21 .
$$
Those arguments use the high-high excess estimate and interval packing independently of the old low-to-high bound. Low outputs cost $o(n^2)$. Now optimize_window gives
$$
y+2wu/3+u^2/2\le 2/15.
$$
For fixed $w$, the bound is convex on each side of $v=w/3$. At $v=0$ it equals $2/15-(5w-1)^2/120$. At the switch it is $1/8$ and the far endpoint is at most $8/63$. Thus equality requires $w=1/5,u=2/5,v=0$. The former $9/64$ equality case is excluded by this argument.

The independent [short-chain and seven-span estimates](Links.md) were developed while studying the previous equality case. The new bound does not assume those estimates or the exclusion of any particular return length. The sequence definition follows @gblacher2, with adjacent counting by @Mikurox (#3237079, #3240401) and [earlier shift work by alchemist2014](https://github.com/alchemist2014/left-to-solve-research/blob/f5616ccae3970b1259a4a3de9eea08ce9fc535ac/number/A399492.md).
