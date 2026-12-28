# Aligned returns of short and long lengths

[Links.lean](Links.lean) proves two finite estimates for [OEIS A399492](https://oeis.org/A399492). They were developed to study the hypothetical equality case in [Corners.md](Corners.md), which the later [window argument](Window.md) excludes independently. They may also apply to shorter portions of a trajectory. No claim of a full solution is made.

Fix a width $p$. Write $g_i=a(i+1)-a(i)$. An aligned start $(i,l)$ gives both width-$p$ matches $(i,i+l),(i+1,i+l+1)$, so $g_i=g_{i+l}$. Distinct aligned starts are separated by at least three indices because $i+2$ cannot be a source (hole).

## Short chains

Consider an increasing list of $n+1$ aligned starts of lengths 4 and 5. A link from $(i,l)$ to $(j,r)$ requires
$$
j+l=i+4+r,\qquad
j-i\ge4\ \Longrightarrow\ a(j+r-2)=a(j-1)+p .
$$
If we pass from the first match to the next start by jumps $(1,1),(2,1)$ and then $q$ jumps $(1,2)$, these conditions hold and $l\le r+1$ (regular_link).

The potential $P(i,l)=g_{i+8-l}$ is at most $p$. By drop, across a link
$$
P(i,l)-P(j,r)=\begin{cases}0&r=4,\\g_{j+4}&r=5.\end{cases}
$$
For $r=4$ the old index is $j$ and the new one $j+4$, with equal gaps. For $r=5$ the old index is $j-1$ and that gap splits into $g_{j+3}+g_{j+4}$. In the case $l=r=4$ there is a second potential, with $g_{i+3}-g_{j+3}=g_{j+2}$ by the same split (drop_four).

Let $B$ count failed links and $F$ count fives excluding the initial entry. For any positive integer $t$, fives and short_chain give
$$
tF\le p(B+1)+(p+1)t^2+tB,
\quad tn\le(p+t)(B+2F+2)+(p+1)t^2 .
$$
For each potential, losses at least $t$ can be paid by telescoping between exceptions. Smaller losses are positive gaps preceded by a gap at most $p$, so at most $(p+1)t$ indices give them by adjacent uniqueness. The second potential additionally treats both edges incident to each five as exceptional. It follows that if $p\to\infty$ and $B=o(p^2)$ then $n=o(p^2)$, first taking $t$ near $\delta p$ and then letting $\delta$ decrease to zero in each inequality in turn.

## Seven spans with extra coverage at triple overlaps

Let $I$ be a set of aligned starts through vertex $n$ of lengths $l_i\ge7$. Assume whenever $i,i+3\in I$ that $l_{i+3}=l_i-1$. This assumption matters. Theorem seven_bound gives for any natural $h$
$$
126h|I|\le36p|I|+7h^3 .
$$
In particular $|I|\le3p^2/98+O(p+1)$ by $h=\lceil3p/7\rceil$.

Indeed set $s_j=g_j+g_{j+1}$ and $Z=\sum_{j<n}(h-s_j)_+$. Each span value $s$ occurs at most $s-1$ times by adjacent uniqueness, so $6Z+h\le h^3$. For each start the first seven spans sum to at most $2p$, because the full cyclic sum equals $2p$. Put $Y=\{i\in I:l_i\ge9\}$. Any span covered three times requires starts at $i,i+3,i+6$, so $i\in Y$ by hypothesis. The triple overlap costs at most $h$ per such $i$. Thus
$$
(7h-2p)|I|\le2Z+h|Y|.
$$
Now extend the windows in $Y$ to nine spans. No span is covered more than three times. This gives
$$
(7h-2p)|I|+2h|Y|\le3Z .
$$
Adding this to twice the preceding inequality proves the estimate.

## Application to the old equality scenario (paper)

In the notation of [Corners.md, section 5](Corners.md#5-a-finite-set-of-return-lengths-forced-by-equality-paper), suppose $r=(3/4+o(1))k$ width-$p$ matches occur through vertex $k$, with $p=\Theta(\sqrt k)$ and $p^2\le(8+o(1))k$. There are $(1/4+o(1))k$ aligned starts. The lower bound follows from counting skipped indices. For the upper bound, the jump after each alignment except possibly the last skips a source. The skipped-source budget is $k+1-r$. Thus all but $o(k)$ such jumps skip exactly one source and there are only $o(k)$ additional source skips. The skipped-target budget is the same. The $r-1$ jumps include $(1/4+o(1))k$ alignments and $(1/4+o(1))k$ jumps skipping sources. The remaining $(1/4+o(1))k$ must each skip a target. Consequently up to $o(k)$ exceptional jumps the list is partitioned into the regular patterns above.

Remove starts incident to irregular patterns from the list of lengths at least seven. Starts three apart are consecutive in the full list and obey the length decrement. Thus these lengths cost at most $(12/49+o(1))k$ by seven_bound. Lengths one to three cost $o(k)$ as in Corners.md. If length six also had count $o(k)$, the sublist of lengths four and five would have $o(k)$ failed links. Indeed a regular transition into this sublist from length at least six must start at length six. The short-chain estimates would give only $o(k)$ entries, contradicting $1/4-12/49=1/196$. This argument does not require length four to be individually sparse for arbitrary prefixes.

The code follows the sequence definition by @gblacher2 and uses adjacent uniqueness as in @Mikurox's notes #3237079 and #3240401.
