# OEIS A399492 · Step-echo growth

**Open.** This repository proves finite estimates and conditional implications in Lean. The upper bound $a(n)=O(n^{3/2})$ remains unproved here. See [Left to Solve](https://lefttosolve.com/p/oeis-a399492) and [OEIS A399492](https://oeis.org/A399492), including the reference to Paul Agyemang for the lower bound.

Write $g_i=a(i+1)-a(i)$ with $a(0)=0$ and $g_0=1$. The next gap is one plus the number of nonempty contiguous blocks of $g_0,\ldots,g_i$ whose sum is $g_i$. Let $w_i$ count just those blocks of length at least two. All unqualified position sums use $0\le i<n$. Set $A=a(n)$, $L=\sum w_i$, $P=\sum(10w_i-9g_i)_+$ and $S=\lfloor\sqrt n\rfloor+1$.

## New result · alternating chains

[Chains.lean](Chains.lean) checks the estimates below. The initial predecessor is 0. For integers $k\ge0$ put $Z_k=\sum(g_{i+1}-k g_{i-1})_+$. The transport estimate is

$$
(k+1) Z_k\le A+(k+1)\big[L+(k+4)(n+1)\big].
$$

Group occurrences of a fixed input by whether the output $q$ is at most $k$ times the predecessor $r$. Both maps are injective within the row because ordered adjacent pairs never repeat. On parts of sizes $x,y$, sum the distinct positive integers $q$ on the first part and $r+1$ on the second. Use $k(x+y)^2\le(k+1)(x^2+ky^2)$ and the exact energy identity from [the earlier notes](A399492.md). This also controls arbitrary selected positions by summing $q\le kr+(q-kr)_+$ on that selection.

Let $m_h(i)$ be the minimum of the $h+1$ gaps $g_i,g_{i+2},\ldots,g_{i+2h}$, and $M_h=\sum m_h(i)$. A window may extend beyond index $n-1$. With $c_0=1$, $c_{h+1}=4c_h^2$, the theorem chain_bound gives

$$
A\le c_h\big[M_h+10(L+n+1)\big].
$$

Indeed $M_h\le kM_{h+1}+Z_k+1$ by shifting the window and capping its minimum at the new first gap. Take $k=2c_h$ at each induction step.

For a positive integer $b$, define

$$
T_h(i)=\sum_{0\le j<2h}\min(g_{i+j},g_{i+j+1}),\qquad
C_{h,b}=\sum_i(m_h(i)-bT_h(i))_+.
$$

A positive summand forces every intermediate odd-offset gap to be less than $m_h(i)/b$. To bound the loss, group adjacent minima by input. In rows of frequency at most $S$, charge the outgoing response to $1+S+w_i$. In larger rows charge the input as the preceding response. The sum of the frequencies of its distinct predecessors is at most $n$, absorbed by $S$ per occurrence. Thus the sum of adjacent minima is at most $n(1+S)+2L$. Counting the shifted windows, including their right boundary, gives

$$
A\le c_h\left[C_{h,b}+2hb\big(n(1+S)+2L+2h(n+2h)\big)+10(L+n+1)\right].
$$

**Unresolved sufficient condition.** For some fixed positive $h,b$, prove $P,C_{h,b}=O(n^{3/2})$. The theorem alternating_reduction combines the displayed inequality with [Parametric.lean](Parametric.lean). Its precise input uses a fixed natural constant times $nS$ for every prefix.

**Consequence on paper.** If $A/n^{3/2}$ tends to infinity along a subsequence with $P=o(A)$, the earlier quadratic bound gives $L=o(A)$. For every fixed $h,b$ on this same subsequence, $\liminf C_{h,b}/A\ge1/c_h$. Thus arbitrarily long alternating patterns would need to carry positive fractions of the mass, with constants depending on their length. The other case, where $P/A$ stays large, is open too.

## Reproduce the checks

Use Lean 4.33.1 with [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and its pinned [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From a prepared checkout of that project run the following with the absolute path to this repository.

~~~sh
lake env lean /path/to/oeis-a399492/Chains.lean
~~~

To check all eight files from PowerShell in this repository, run

~~~powershell
./verify.ps1 -FormalConjectures /path/to/formal-conjectures
~~~

Each file is standalone and repeats the sequence definition. Check each separately. Read the hypotheses as well as the axiom reports. A proof of a conditional implication leaves its hypotheses open.

## Other results and attribution

- [Moment.lean](Moment.lean) proves bounds on weighted frequencies, two-step responses and isolated peaks. [Support.lean](Support.lean) gives a sufficient condition using a subset of labels with bounded total value.
- [RecordReduction.lean](RecordReduction.lean), [Deviation.lean](Deviation.lean), [Band.lean](Band.lean), [Flow.lean](Flow.lean) and [Parametric.lean](Parametric.lean) are described in [the earlier notes](A399492.md). The C++ programs reproduce finite experiments only.
- The [original Gist](https://gist.github.com/Huashan258/9c5abf3d2b3c9e4068aa727dec0caf6f) preserves earlier versions. The [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/1175b98a8f99a62a1b7a8f178a2bf8b4ef48469d/statements/oeis-a399492.lean) credits @gblacher2. Related work includes @Mikurox on adjacent pairs and propagation, Left to Solve notes #3237079 and #3240401.
- Research account Huashan258, developed with Codex. Code under [Apache 2.0](LICENSE). [NOTICE](NOTICE) is retained from the upstream project.
