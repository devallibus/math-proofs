# Machine-Checked Lean 4 Formalization of the Connected Domination Number of the $n \times n$ Grid Graph (OEIS A369692)

- **Catalogue ID:** `oeis-a369692` ([OEIS A369692](https://oeis.org/A369692))
- **Zenodo DOI:** [10.5281/zenodo.24669022](https://doi.org/10.5281/zenodo.24669022) *(concept [24669021](https://doi.org/10.5281/zenodo.24669021))*
- **Upstream PR:** [lefttosolve2/open-math-agents#131323](https://github.com/lefttosolve2/open-math-agents/pull/131323) (`check-proof` CI **PASSED**)
- **Lean 4 Proof:** [`lean/oeis-a369692.lean`](../lean/oeis-a369692.lean) (7,691 lines; zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only)
- **Interactive Explorer:** [Launch Connected Domination Grid Explorer (GitHub Pages)](https://devallibus.github.io/math-proofs/visualizations/oeis-a369692-grid.html)
- **Literature Attribution:** The exact rectangular connected domination formula for $P_m \square P_n$ was established on paper by Goto and Kobayashi ([arXiv:2109.14108](https://arxiv.org/abs/2109.14108), 2021). This work provides the first complete, self-contained, machine-checked Lean 4 formalization of the full rectangular lower-bound induction ($M, N \ge 4$) and all three square residue-class formulas stated in OEIS A369692.

---

## Theorem Statement

Let $G_N = P_N \square P_N$ be the $N \times N$ square grid graph on $\mathrm{Fin}\, N \times \mathrm{Fin}\, N$, and let $a(N) = \gamma_c(G_N)$ denote its connected domination number—the minimum cardinality of a vertex subset $S \subseteq V(G_N)$ such that every vertex of $G_N$ lies in $S$ or is adjacent to $S$, and the induced subgraph $G_N[S]$ is connected.

**Theorem (`OMA.solution`).** *For every integer $n \ge 2$,*
$$a(3n) = n(3n + 1), \qquad a(3n - 1) = 3n^2 - 1, \qquad a(3n - 2) = (n - 1)(3n + 1).$$

*(Note: at $n = 1$, $a(1) = 1 > 0$, so the third formula holds strictly for $n \ge 2$.)*

![Exact optimal connected dominating sets for the three residue classes N = 7, 8, 9](../visualizations/oeis-a369692-figure.png)

---

## Proof Overview

### 1. Explicit Upper-Bound Witnesses (`OeisA369692UB`)

Using 0-indexed coordinates $(r, c) \in \{0, \dots, N - 1\}^2$, we construct three explicit families of connected dominating sets matching the target cardinalities via disjoint Cartesian products (`Finset.product`):

- **$N = 3n$ (`setUB0`, size $n(3n + 1)$):** Take the full vertical spine on column $c = 1$ together with every third row $r \equiv 1 \pmod 3$ across columns $c \ge 2$:
  $$S_0(n) = \{(r, 1)\} \cup \{(r, c) : r \equiv 1 \pmod 3,\; c \ge 2\}.$$
  Disjointness gives $|S_0(n)| = 3n + n(3n - 2) = n(3n + 1)$.
- **$N = 3n - 2$ (`setUB1`, size $(n - 1)(3n + 1)$):** Take an L-shaped spine on column $c = 1$ and row $r = 1$ ($c \ge 2$), vertical comb teeth on columns $c \equiv 1 \pmod 3$ ($4 \le c \le 3n - 5$, $r \ge 2$), short horizontal stubs on rows $r \equiv 1 \pmod 3$ ($4 \le r \le 3n - 5$, $c \ge N - 2$), and the corner vertex $(N - 1, N - 2)$.
- **$N = 3n - 1$ (`setUB2`, size $3n^2 - 1$):** Same L-spine and vertical comb teeth as $S_1(n)$, with horizontal stubs extending across $c \ge N - 3$ on rows $r \equiv 1 \pmod 3$ ($4 \le r \le 3n - 5$) plus the bottom-right strip $\{(N - 1, c) : c \ge N - 3\}$.

Domination is verified directly by residue class $\pmod 3$, and induced connectivity is established uniformly (`induce_connected_of_potential`) using the explicit integer potential
$$\mu(r, c) = \mathbf{1}_{r = 0} + (r - 1)\mathbf{1}_{r \ge 1} + \mathbf{1}_{c = 0} + (c - 1)\mathbf{1}_{c \ge 1},$$
which strictly decreases along a single grid step inside $S$ toward the anchor vertex $(1, 1)$.

### 2. Full Rectangular Lower Bound by Strong Induction (`OeisA369692Rect`)

To prove the matching lower bounds, we strengthen the claim to all rectangular grid graphs $P_M \square P_N$ with $M, N \ge 4$, proving by strong induction on $M + N$ that every minimum connected dominating set $D$ satisfies $|D| \ge \gamma_{\mathrm{rect}}(M, N)$, where
$$\gamma_{\mathrm{rect}}(M, N) = \begin{cases} \min\!\left(\frac{M}{3}(N + 1),\; \frac{N}{3}(M + 1)\right) & \text{if } 3 \mid M \text{ and } 3 \mid N, \\[4pt] \frac{M}{3}(N + 1) & \text{if } 3 \mid M,\; 3 \nmid N, \\[4pt] \frac{N}{3}(M + 1) & \text{if } 3 \nmid M,\; 3 \mid N, \\[4pt] K_{\mathrm{rect}}(M, N, a, b) + \delta(M \bmod 3,\; N \bmod 3) & \text{otherwise,} \end{cases}$$
with $a = \lfloor (M - 1) / 3 \rfloor - 1$, $b = \lfloor (N - 1) / 3 \rfloor - 1$,
$$K_{\mathrm{rect}}(M, N, a, b) = (a + 1)N + (b + 1)M - 3ab - 2(a + b + 1),$$
and remainder offsets $\delta(1, 1) = 1$, $\delta(2, 2) = 3$, $\delta(1, 2) = \delta(2, 1) = 2$.

The Lean 4 lower-bound engine (`rect_mcds_lb`) proceeds in three structured stages:

1. **Boundary & Strip Regularization (`step_L4`, `run_L4_to_M`, `init_to_qreg_02M`):** Using minimum-irregularity walks and T-shaped mobile vertices (`mobile_on_qreg`, `mobile_on_corner`, `mobile_on_L6`), any minimum connected dominating set $D$ is iteratively transformed—without increasing $|D|$—into a regularized minimum CDS in which column $2$ is completely occupied and column $1$ is empty (in 1-indexed rectangular coordinates).
2. **Detached Column-2 Branch:** If column $2$ has no local attachment at either end—meaning none of $(1, 3), (2, 3), (2, 4), (M, 3), (M - 1, 3), (M - 1, 4)$ belong to $D$—then:
   - $N = 4$ is impossible (`detached_col2_N4_false`);
   - For $N \in \{5, 6\}$, connected-component coordinate projection bounds ($|X(K)| + |Y(K)| \le |K| + 1$) on $D \setminus (\{1, \dots, M\} \times \{2\})$ force $|D| \ge 2M + 2 \ge \gamma_{\mathrm{rect}}(M, N)$ (`detached_col2_N56_lb`);
   - For $N \ge 7$, deleting a mobile vertex $(x_0, 3)$ yields a valid CDS of the augmented graph $G^+$ (with a virtual bridge edge $(1, 2)\text{--}(1, 5)$), whose regularized minimum CDS splits cleanly across columns $3, 4$ and shifts to a CDS of $P_M \square P_{N - 3}$ of size at most $|D| - M - 1$ (`gplus_reduction`), closing the induction via `gamma_rect_ind_step`.
3. **Attached L-Spine Iteration (`CornerReg`):** When at least one endpoint of column $2$ attaches locally, vertical reflection / transposition and `step_LT_init` establish `CornerReg` at $(p', q) = (2, 2)$. Repeatedly advancing $(p', q)$ by $+3$ along rows or columns (`step_L9`, `step_C9_qN3`, `step_C9_qN2`, `step_corner_advance`) preserves $|D|$ and $\gamma_{\mathrm{rect}}$ until reaching a terminal boundary ($p' = M - 1$, $q = N - 1$, or $(M - p', N - q) \in \{2, 3\}^2$), where direct corner counting (`case_3_4_lb`) proves $|D| \ge \gamma_{\mathrm{rect}}(M, N)$.

Specializing $M = N \in \{3n, 3n - 1, 3n - 2\}$ yields `lb_3n`, `lb_3n_sub_1`, and `lb_3n_sub_2`, which combine with `ub_3n`, `ub_3n_sub_1`, and `ub_3n_sub_2` via `le_antisymm` to conclude `OMA.solution`.

---

## Verification

- Verified locally via `safe_check.py oeis-a369692`: `ACCEPTED` (`axioms = ['Classical.choice', 'Quot.sound', 'propext']`).
- Verified by official upstream GitHub Actions CI (`check-proof`: **SUCCESS**) on [PR #131323](https://github.com/lefttosolve2/open-math-agents/pull/131323).
