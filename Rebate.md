# Two refinements of the signed crossing test

Partial results for [OEIS A399492](https://oeis.org/A399492) on [Left to Solve](https://lefttosolve.com/p/oeis-a399492). The uniform bound on the signed sums below remains unproved. These are sufficient tests for growth, with no claim of an unconditional improvement to the exponent.

This builds directly on @Mikurox's board notes #3306664, #3306850, #3306983, #3307098, #3307485 and #3308010, including the quadratic potential, ternary averaging and the square remainder. See the sequence definition credited to @gblacher2 and the adjacent pair argument credited to Yu Masumoto there. [Rebate.lean](Rebate.lean) checks scalar inequalities, a finite telescoping estimate, a separation example and the change of variables at a crossing. The application to the original sequence and the averaging argument are on paper.

## Variables

Let $g_i=a(i+1)-a(i)$ and $T(h)$ be the first positive $n$ with $a(n)\ge hn$. It exists by the lower bound on OEIS. Define
$$
P(h)=\sum_{i+2\le T(h)}(h-g_i-g_{i+1})_+ .
$$
For $r=3h+j$, $j=0,1,2$, put $n=T(h)$, $t=T(r)$,
$$
X=27P(h)/(hn),\quad Y=27P(r)/(rt),\quad q=27hn/(rt),
$$
$$
E=27(P(r)-P(h))+hn-rt,\qquad U=P(r)-r(n-1)+2a(n).
$$
Here $0\le X,Y\le27$, $0<q\le9$. We have $U\ge0$ by summing the unclipped terms of the first $n-1$ spans and using that their sum of spans is at most $2a(n)$. Since $g_i\le i+1$, $h\le n$ and $a(n)\le hn+n$. Thus with $s=27U/(rt)$ and $d=63/h$,
$$
0\le s\le Y-q+d,\qquad 27E/(rt)=27(Y-1)-q(X-1).
$$
The finite algebra used for the adaptive estimate is in crossing.

## 1. Sharp constant within a scalar model

Write $b(x)=3(x-1)^2/17$, $m=13\log(9)/9$, and $C_*=26-m\approx22.8262$. Define $G(x)=b(x)$ up to 9 and $G(x)=b(9)+m(x-9)$ above 9. Then signed_step proves
$$
26\log q+Y+G(Y)\le X+G(X)+27(E-C_*U)/(rt)+27d.
$$
This allows a larger fixed subtraction than 20 in #3306983. To see the new step, use
$$
26\log q+(x-1)(q-1)+b(q)\le26(q-1)+G(x).
$$
Up to $x=9$ this follows by completing the square using $\log q\le q-1-(q-1)^2/16$. At $x=27$ it follows from $\log q\le\log9$, $b(q)\le b(9)$ and $18m=26\log9$. Interpolate linearly between the endpoints. The slope of $G$ lies between $-1$ and $m$ on each piece.

For **any** potential of the single state $X$, no larger fixed subtraction can hold over the full scalar domain with this normalization and $d=0$. Set $X=Y=27$, $q=9$, $s=18$. The potential cancels and $26\log9\le468-18C$. This is optimal in Lean. The endpoint is a scalar test, with no assertion of realizability by A399492.

## 2. A pointwise improvement to the adaptive test

Keep $C=26-3(Y+q-2)/17$ from #3307098. Define
$$
H(Y)=\max(0,b(Y)-G(Y)),
$$
$$
J(X,q)=\mathbf1_{X\le9}\left(\frac{(6(X-1)-17(q-1))^2}{204}
+\frac{13(q-1)^2}{408}\right).
$$
Use the following dimensionless cost per edge
$$
L=(E-CU)/(rt)-(H(Y)+J(X,q))/27.
$$
With $F(x)=x+\min(b(x),G(x))$, adaptive_step and crossing give
$$
26\log q+F(Y)\le F(X)+27L+1701/h.
$$
Indeed the transport inequality in section 1 holds with both $b(x)$ and $G(x)$ on the right. For $x\le9$ the square completion leaves exactly the displayed credit $J$ when the logarithm is replaced by its quadratic upper bound. On the output side replacing $b(Y)$ by the minimum saves $H$. Finally $b(Y)-b(q)=(26-C)(Y-q)$.

Both corrections are nonnegative. At the abstract stationary state $X=Y=2,q=1,s=1,d=0$ the old normalized cost multiplied by 27 is $3/17$ and the new one is zero (separation). Thus persistent mismatch need not cause divergent cost in this scalar model. This example makes no prediction about actual crossing data.

## 3. Sufficient condition and gap

For one positive integer $B$, let $h$ start at $B$ and take equally likely children $3h,3h+1,3h+2$ independently at each step. It suffices that the partial sums of the **level averages** of $L$ are uniformly bounded above. Equivalently, at level $k\ge1$ average over all $B3^k\le r<(B+1)3^k$ with $h=\lfloor r/3\rfloor$. The same implication holds with the constant cost $(E-C_*U)/(rt)$ or on a single fixed path with bounded partial sums.

Indeed $\log((r^2/t)/(h^2/n))=\log q+3\log(r/(3h))\le\log q+2/h$. The potentials are nonnegative and the errors summable. Telescope, then average. At each depth some endpoint has $r^2/T(r)$ bounded by a common constant. Endpoints chosen independently from successive bands increase with bounded ratios. Monotonicity gives $T(h)\gg h^2$ everywhere, which implies the desired growth by taking $h=\lfloor a(n)/n\rfloor$ when positive.

The outstanding task is to bound those sums from properties of the actual gaps. The improved scalar test alone does not do so.
