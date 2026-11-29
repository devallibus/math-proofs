# Elementary Proof of the Thomson Problem for $N = 2, 3, 4$

**Result:** The minimum Coulomb electrostatic potential energy
$$E(x_1, \dots, x_N) = \sum_{1 \le i < j \le N} \frac{1}{\|x_i - x_j\|}$$
of $N$ distinct unit charges on the unit sphere $S^2 \subset \mathbb{R}^3$ is:
- **$N = 2$:** $E_{\min}(2) = \dfrac{1}{2}$ (attained by antipodal points),
- **$N = 3$:** $E_{\min}(3) = \sqrt{3}$ (attained by an equilateral triangle on a great circle),
- **$N = 4$:** $E_{\min}(4) = \dfrac{3\sqrt{6}}{2}$ (attained by a regular tetrahedron).

**Formal verification:** Machine-checked in Lean 4 (no `sorry`, no `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) in [`lefttosolve2/open-math-agents` PR #93360](https://github.com/lefttosolve2/open-math-agents/pull/93360) (`proofs/wp-thomson-problem.lean`), verified by GitHub Actions CI.

**Attribution & Credits:**
- Classical solved cases of the [Thomson problem](https://en.wikipedia.org/wiki/Thomson_problem).
- Lean 4 problem statement formalized by `@PieLord757`.
- Lean 4 proof authored via `@devallibus` (using Claude Fable 5.2).

---

## Unified 3-Line Lower Bound (All Three Cases at Once)

Let $x_1, \dots, x_N \in \mathbb{R}^3$ be distinct unit vectors ($\|x_i\| = 1$), and let $m = \binom{N}{2} = \frac{N(N-1)}{2}$ be the number of unordered pairs $i < j$.

### Step 1: Sum of Squared Distances
Because $\|x_i - x_j\|^2 = \|x_i\|^2 + \|x_j\|^2 - 2\langle x_i, x_j \rangle = 2 - 2\langle x_i, x_j \rangle$ and
$$0 \le \left\|\sum_{i=1}^N x_i\right\|^2 = \sum_{i=1}^N \|x_i\|^2 + 2\sum_{i < j} \langle x_i, x_j \rangle = N + 2\sum_{i < j} \langle x_i, x_j \rangle,$$
we immediately obtain
$$\sum_{1 \le i < j \le N} \|x_i - x_j\|^2 = 2m - 2\sum_{i < j} \langle x_i, x_j \rangle \le 2m + N = N^2,$$
with equality if and only if the center of mass vanishes ($\sum_{i=1}^N x_i = 0$).

### Step 2: Tangent-Line Inequality for $t \mapsto t^{-1/2}$
For any positive reals $a > 0$ and $c > 0$,
$$0 \le (a - c)^2 (a + 2c) = a^3 - 3c^2 a + 2c^3 \implies \frac{1}{a} \ge \frac{3c^2 - a^2}{2c^3}.$$

### Step 3: Sum Over All Pairs
Choose $c = \sqrt{\dfrac{N^2}{m}} = \sqrt{\dfrac{2N}{N-1}}$ (so $m c^2 = N^2$), and apply Step 2 to $a = \|x_i - x_j\| > 0$ for each of the $m$ pairs:
$$E(x_1, \dots, x_N) = \sum_{i < j} \frac{1}{\|x_i - x_j\|} \ge \frac{3 m c^2 - \sum_{i < j} \|x_i - x_j\|^2}{2c^3} \ge \frac{3 N^2 - N^2}{2c^3} = \frac{N^2}{c^3} = \frac{m^{3/2}}{N}.$$

Plugging in $N = 2, 3, 4$:
- **$N = 2$** ($m = 1$, $c = 2$): $E \ge \dfrac{1^{3/2}}{2} = \dfrac{1}{2}$.
- **$N = 3$** ($m = 3$, $c = \sqrt{3}$): $E \ge \dfrac{3^{3/2}}{3} = \sqrt{3}$.
- **$N = 4$** ($m = 6$, $c = \frac{2\sqrt{6}}{3}$): $E \ge \dfrac{6^{3/2}}{4} = \dfrac{3\sqrt{6}}{2}$.

*(Why this works cleanly for $N = 2, 3, 4$ and not $N \ge 5$: in $\mathbb{R}^3$, a regular simplex with all pairwise distances equal to $c$ and centroid at $0$ exists if and only if $N \le 4$!)*

---

## Attaining Configurations

Equality holds whenever $\sum x_i = 0$ and all pairwise distances equal $c$:

1. **$N = 2$ ($c = 2$):**
   $$(1, 0, 0),\quad (-1, 0, 0).$$
2. **$N = 3$ ($c = \sqrt{3}$):**
   $$(1, 0, 0),\quad \left(-\tfrac{1}{2}, \tfrac{\sqrt{3}}{2}, 0\right),\quad \left(-\tfrac{1}{2}, -\tfrac{\sqrt{3}}{2}, 0\right).$$
3. **$N = 4$ ($c = \tfrac{2\sqrt{6}}{3}$):**
   $$\frac{1}{\sqrt{3}}(1, 1, 1),\quad \frac{1}{\sqrt{3}}(1, -1, -1),\quad \frac{1}{\sqrt{3}}(-1, 1, -1),\quad \frac{1}{\sqrt{3}}(-1, -1, 1).$$

Each configuration lies on $S^2$, has all pairs at distance $c > 0$ (hence is injective), and achieves exact energy $E_{\min}(N)$. $\blacksquare$
