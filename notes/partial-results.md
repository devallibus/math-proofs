# Partial Results, Computational Findings & Independent Verifications

This folder archives **non-final / partial mathematical results, computational discoveries, and independent Lean 4 proofs** (kept strictly separate from [`../writeups/`](../writeups/), which contains only complete, Lean-4-kernel-verified proofs submitted as primary PRs).

---

## 1. OEIS A363381 — Primes via $n$-Cell Square Tilings *(Exhaustive $a(7) = 1$ + Prime Exclusions)*

**Problem:** Andrew & Thomas Young's conjecture ([OEIS A363381](https://oeis.org/A363381)): an odd integer $n \ge 3$ is prime if and only if the $n \times n$ board has only one $n$-cell pattern (up to rigid motion, not required to be connected) whose $n$ congruent copies tile the square. The OEIS entry lists $a(1..6) = 1, 2, 1, 60, 1, 102$.

**New computational & algebraic findings (`@devallibus`, Gemini 4 Neon):**
- **Exhaustive verification that $a(7) = 1$:** Checked all $\binom{49}{7} = 85{,}900{,}584$ seven-cell subsets (both connected and disconnected) across all bounding boxes up to $6 \times 7$ ($7 \times 7$ ruled out algebraically via $D_4$-orbit sizes $1, 4, 8 \not\equiv 0 \pmod 7$). The $1 \times 7$ bar is the unique tiling pattern.
- **Connected $p$-ominoes:** Checked all $17{,}073$ free connected $11$-ominoes on $11 \times 11$ and all $238{,}591$ free connected $13$-ominoes on $13 \times 13$ — zero non-line tilers.
- **Algebraic exclusions for all odd primes $p$:** Centering the board at $[-k, k]^2$ ($p = 2k+1$) in $\mathbb{Z}[x^{\pm 1}, y^{\pm 1}]$ and applying the $8 \times 8$ $D_4$ regular-representation determinant gives $p \mid \chi_2(\alpha)\chi_3(\alpha)\chi_4(\alpha)(\det\rho(\alpha))^2$, proving for **every** odd prime $p$:
  1. No proper subgroup of $D_4$ other than $C_4$ can tile $p \times p$ with a non-line pattern.
  2. No rotations-only ($C_4$) tiling exists for any prime $p \equiv 3 \pmod 4$.
  3. No $180^\circ$-symmetric pattern (hence no $C_4$-, $V_4$-, $V_4'$-, or $D_4$-symmetric pattern) tiles $p \times p$.
- **Exact barriers blocking elementary proofs:** Explicit counterexamples show the conjecture fails if you drop nonnegativity (signed integer $C_4$-tiling of $5 \times 5$ by the P-pentomino), integrality (fractional nonnegative tiling of $7 \times 7$ by a fat-L heptomino), or the square boundary (exact $\{0,1\}$-tiling of the torus $\mathbb{Z}_5^2$ by the P-pentomino).

---

## 2. MathOverflow #156344 — Smooth Convex Mirrors Ray Trapping

**Problem:** [MathOverflow #156344](https://mathoverflow.net/questions/156344): *Can finitely many disjoint smooth convex mirrors trap all light rays from a single point source in the plane?*

**Analytical findings (`@devallibus`, Gemini 4 Carbon):**
- **Symbolic bounce-coding injectivity & $n \le 2$ disproof:** Using the convex optical path-length functional $L_N(y_1,\dots,y_N) = \|y_1\| + \sum_{k=1}^{N-1}\|y_{k+1}-y_k\|$, any two trapped rays sharing their first $N+1$ mirror hits satisfy $\|v - v'\| \le O(N^{-1/4}) \to 0$. Hence the bounce-sequence coding is injective, immediately refuting $n \in \{0, 1, 2\}$.
- **Strictly convex case ($\kappa_{\partial M_i} > 0$, Pach's Finite Enchanted Forest):** Embedding $B(0, R)$ in a finite-horizon Sinai dispersing billiard torus $\mathbb{T}^2_L$ shows via Sinai's Ergodicity Theorem and Chernov's Growth Lemma that Lebesgue-almost every ray escapes $B(0, R)$.
- **Two exact obstructions:** (1) Every local wavefront/symbolic property ($J(t,\theta) \ge t$, shrinking cylinders, dense grazing rays) also holds verbatim on a finite-horizon Sinai torus where *all* rays stay trapped, ruling out purely local proofs. (2) Weak convexity (`Convex` + smooth boundary) admits $C^\infty$-capped flat-sided mirrors ($\kappa = 0$), subsuming the O'Rourke–Petrovici Segment Mirror Conjecture (open since 2001).

---

## 3. OEIS A319476 — Non-Attacking Rooks Minimum Distinct Distances

**Problem:** Peter Kagey's 2018 conjecture ([OEIS A319476](https://oeis.org/A319476)): $a(n^2) = \mathrm{A047800}(n-1) - 1$.

**Analytical & computational findings (`@devallibus`, Gemini 4 Neon):**
- **Exact upper bound:** The orthogonal tilted grid $\sigma(ni + j) = nj + (n - 1 - i)$ achieves squared distances $(n^2 + 1)((\Delta i)^2 + (\Delta j)^2)$, proving $a(n^2) \le \mathrm{A047800}(n-1) - 1$ for all $n \ge 1$.
- **Box-sensitivity obstruction:** Dilating the board by just $\frac{4}{\pi} \approx 1.28\times$ allows a tilted lattice disk of $n^2$ non-attacking rooks that **strictly beats** $\mathrm{A047800}(n-1) - 1$ for every $n \ge 13$ ($81 < 82$ at $n = 13$). On the exact $[0, n^2-1]^2$ board, a Fubini width-vs-chord inequality forces any conformally embedded area-$n^2$ convex body to be a rotated square, blocking disk counterexamples. Proving the full lower bound therefore simultaneously requires closing the $\sqrt{\log N}$ gap in Erdős's 1946 Distinct Distances Problem (#89) and exploiting the exact $[0, n^2-1]^2$ box.

---

## 4. arXiv:2201.03452 — Lights Out Grids of Nullity 2 *(Independent Lean 4 Proof)*

**Problem:** William Boyles's conjecture ([arXiv:2201.03452](https://arxiv.org/abs/2201.03452)): every $n \times n$ Lights Out grid of nullity $2$ over $\mathbb{F}_2$ satisfies $n \equiv 5 \pmod 6$.

**Independent kernel-verified proof (`@devallibus`, Gemini 4 Carbon):**
- Independently proved and kernel-verified in Lean 4 (`axioms = [propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`) via the polynomial kernel isomorphism $\dim_{\mathbb{F}_2}\ker M(n) = \deg\gcd(f_n(X), f_n(X+1))$, shift-invariance forcing $\gcd \in \{X(X+1), X^2+X+1\}$, elimination of $X^2+X+1$ via the characteristic-2 duplication identities $f_{2m+1} = X f_m^2$ and $f_{2m+2} = (f_{m+1}+f_m)^2$, and periodicity of $f_n(0), f_n(1)$.
- *(Note: PR [#80535](https://github.com/lefttosolve2/open-math-agents/pull/80535) merged an earlier proof on `lefttosolve2/open-math-agents` 40 minutes prior to our run, so we did not submit a duplicate PR and archive this strictly as an independent verification.)*
