# The first time several labels reach a frequency threshold

Partial work for [A399492](https://oeis.org/A399492). [Leaders.lean](Leaders.lean) combines [Crowd](Crowd.md) and [Paired](Paired.md). See those notes for the sample construction and credits, including @gblacher2, Yu Masumoto and @Mikurox. No upper growth conclusion is claimed.

Let $J$ be a nonempty set of labels at most $P$, all with $f_n(p)\ge40U$. Write $m=|J|$, $L=\sum_{i<n}w_i$, $E=4L+5n+2$. With the same local cost $G$ as in Paired, require $n\le S^2$, $d>0$, $10K^2d\le U$ and $4K^2(G+d^2)\le Ud^2$.

* For $K=4\cdot 2^h$, $R\ge1$ and $Rd\ge n$, leaders gives
$$
5mhU^2\le600PU^2+E K R^K.
$$
* For $K=32\cdot 2^h$, $1\le j\le m$, $j+b\le m+1$, paired_leaders gives
$$
100jhU^3 b^2\le24000PU^3 b^2+jE^2 .
$$

Take the first prefix $N$ at which $j$ rows have reached $M=10U$. Then fewer than $j$ rows exceed $M$. A crowded width $q\in[2M+2,3M)$ has at least $P$ representations through vertex $N$. Every incoming occurrence $q\to p$ for $p\in J$ must therefore have started early. The generating transition $x\to q$ either incurred at least $M$ nonsingletons or belongs to a row with frequency above $M$ at $N$. For fixed $q$ the latter can account for at most $j-1$ labels by adjacent uniqueness. At least $b$ labels thus pay via a missing predecessor or an expensive generation. Pooling both costs as in Paired gives $2Mb|C|\le E$ for the set $C$ of crowded widths (priced).

Each of the $j$ rows provides $hU/4$ samples by the earlier dyadic estimate. They are disjoint by starting input. For the first bound use $j=m,b=1$ and count the input words jointly. For the second use two widths ending at the same vertex. Uncrowded hits are counted just once across rows, while the pair of crowded widths needs the additional starting label to identify the sample.

**Paper consequences.** Under $L=O(n^{2-\delta})$ for fixed $0<\delta\le1/2$, take $U=n^{1-o(1)}$ and any fixed $h$. Then $m\le120P/h+o(1)$, so $m=o(P)$ uniformly over these sets. Indeed $d=\lfloor U/(10K^2)\rfloor$, $S=\lceil\sqrt n\rceil$, $R=\lceil n/d\rceil$ give $KR^K=n^{o(1)}$ and the local cost inequality holds by the power saving. Unlike a fixed-label exclusion this also limits the fraction of labels in a growing initial interval that can have near-linear frequencies.

For $L=O(n^{3/2})$, $U\gg n/m$ and $m=o(\log n)$, the second bound gives $P\gg m\log n$. Take $j=b=\lceil m/2\rceil$, $h=\lfloor(\log_2 n)/16\rfloor$ and the same choices of $d,S$. The cost check is as in Paired. Here $E^2/(U^3b^2)=O(m)=o(h)$, giving the claim. Neither consequence excludes widely spaced frequent labels.
