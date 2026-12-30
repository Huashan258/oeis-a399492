# An unconditional lower bound on the nonsingleton contribution

Partial results on [A399492](https://oeis.org/A399492), [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The upper growth conjecture remains open. This extends [Paired](Paired.md) and [Cut](Cut.md), with the array definition from @gblacher2, adjacent uniqueness credited to Yu Masumoto and earlier two-step counts by @Mikurox and Huashan258 (including #3246509). [Ascent.lean](Ascent.lean) verifies the finite argument through lower_test. The asymptotic choice of parameters is on paper.

Put $g_i=a(i+1)-a(i)$, let $w_i$ be the number of blocks of length at least two and sum $g_i$ through position $i$, and set $L_n=\sum_{i<n} w_i$. Then
$$
\liminf_{n\to\infty}\frac{L_n}{n\log_2 n}\ \ge\ \frac{1}{3145728}.
$$
This concerns the error term in $2a(n+1)=2+3n+\sum_p f_n(p)^2+2L_n$, where $f_n(p)$ counts occurrences of $p$ at positions below $n$. It rules out an almost pure singleton recurrence with $L_n=o(n\log n)$. It does not by itself improve the known order of the lower bound for $a(n)$.

## Accounting for ascents

Consider an edge $r=g_i<x=g_{i+1}$ with both $w_i,w_{i+1}<H$. Call it supported if $r$ also emits $x-r$ at some time. Since outputs at $r$ strictly increase, this happens earlier.

* At most $H$ unsupported ascents can start at a fixed $r$. Through the last such input, all the distinct missing positive values $x-r$ fit below its output, disjoint from the outputs already used. If this input is visit number $m$, its output equals $1+m+w_i$, leaving at most $H$ holes. This is missing_ascents.
* At most $H$ supported ascents can end at a fixed $x$. Through the last such arrival, each has produced a different earlier two-gap representation $r,(x-r)$ of $x$. All count toward the last arrival's nonsingleton charge. This is paid_ascents.

Thus if both endpoints belong to a set $X$ there are at most $2H|X|$ such ascents. Descents can also be bounded. In row $p$, write $S_p,T_p$ for the sets of predecessors and successors at centers below $n$, with predecessor zero at the initial position. Both sets have size $f_n(p)$. Let $e_p=|S_p\setminus T_p|$. Applying triangular lower bounds to the union and intersection as in Cut gives
$$
\sum_p e_p^2\le 2+4n+2L_n.
$$
A descent into $p$ either has a reverse ascent somewhere in the prefix or uses a missing label counted by $e_p$. Reverse ascents are used at most once. There is also at most one equal edge per label.

## A finite feedback inequality

Take $X=\{p:f_n(p)\ge T\}$ with $T>0$ and put $N(P)=\sum_{p<P}f_n(p)$. Theorem feedback proves
$$
Hn\le4H N(T+H+2)+6L_n+4n+2+6H+6H^2|X| .
$$
Indeed the number $b$ of positions outside $X$ or with $w_i\ge H$ satisfies $b\le N(T+H+2)+L_n/H+1$. An infrequent input with small charge has a small next gap. At least $n-2b-1$ edges have both ends good. If there are $z$ such edges, all ascents together number at most $2H|X|+n-z$. Hence $2z\le n+4H|X|+|X|+\sum_{p\in X} e_p$. Multiply by $H$ and use $He_p\le H^2+e_p^2$.

## Applying the small-label bound

With $T=24H$, $P=25H+2$, $H\ge64$, $n\ge128$, lower_test gives $Hn\le24L_n$ under the following numerical hypotheses. Use the size and cost conditions of [low_population](Paired.md) with $L_n$ replaced by $Hn$, and require $16(40BP+320V)\le n$. Indeed if $24L_n<Hn$ then low_population applies and gives $16N(P)\le n$. The feedback inequality and $24H|X|\le n$ contradict that assumption.

Take
$$
H=\lfloor(\log_2 n)/131072\rfloor,\quad h=8192H,\quad K=32\cdot2^h,\quad
B=\lfloor n/(2000P)\rfloor,\quad V=\lfloor n/20000\rfloor,\quad
d=\lfloor B/(10K^2)\rfloor,\quad S=\lceil\sqrt n\rceil.
$$
The population requirement follows from $16(40/2000+320/20000)<1$. We have $h-240P\gg\log n$, $K^2=O(n^{1/8})$, $B\asymp n/\log n$ and $d\gg n^{7/8}/\log n$. Thus the local cost left side is $O(n^{21/8})$ versus $Bd^2\gg n^{11/4}/(\log n)^3$. The remaining square $(4Hn+5n+2)^2=O(n^2\log^2 n)$ is smaller than $100(h-240P)BV^2\gg n^3$ eventually. The finite estimate gives the stated liminf.
