# Graphs Whose Complement Has at Most $n - 3$ Edges Admit Two Distinct Eigenvalues (arXiv:2411.12917)

**Problem:** [arXiv:2411.12917](https://arxiv.org/abs/2411.12917) (`arxiv-2411.12917`)  
**Zenodo Preprint:** [10.5281/zenodo.24662780](https://doi.org/10.5281/zenodo.24662780) *(concept DOI: [10.5281/zenodo.24662779](https://doi.org/10.5281/zenodo.24662779))*  
**Formal Lean 4 Proof:** [`lean/arxiv-2411.12917.lean`](../lean/arxiv-2411.12917.lean) (6,913 lines, 383.93 KiB, 151 declarations)  
**Upstream PR:** [lefttosolve2/open-math-agents#118074](https://github.com/lefttosolve2/open-math-agents/pull/118074) *(only proof PR; locally kernel-verified)*  
**Author / Credit:** `@devallibus`

![Base SSP Seeds and 4-Stage Proof Architecture](../visualizations/arxiv-2411.12917-figure.png)

---

## 1. Theorem Statement

For a simple graph $G$ on $n$ vertices, let $S(G)$ be the set of real symmetric $n \times n$ matrices $A$ whose off-diagonal entry $A_{ij}$ ($i \ne j$) is nonzero if and only if $\{i, j\} \in E(G)$ (diagonal entries are unrestricted), and let $q(G)$ be the minimum number of distinct real eigenvalues attained by any matrix $A \in S(G)$.

> **Theorem (`arxiv-2411.12917`).** For every $n \ge 3$ and every simple graph $G$ on $n$ vertices whose complement $H = G^c$ satisfies $e(H) \le n - 3$, we have $q(G) = 2$.

Previously, $q(G) = 2$ was proved only for $e(G^c) \le \lfloor n / 2 \rfloor - 1$, leaving the full threshold $e(G^c) \le n - 3$ open as a conjecture.

---

## 2. Proof Architecture

The Lean 4 proof maintains the stronger inductive invariant `IsGoodProj H P` for a symmetric orthogonal projector $P = P^\top = P^2 \in S(G)$: nontrivial rank $3 \le \mathrm{tr}(P) \le n - 1$, strictly positive diagonals, pairwise non-parallel rows, exact off-diagonal zero pattern $H$, and the **Strong Spectral Property (SSP)**: every real symmetric matrix $X$ supported on $E(H)$ with $[X, P] = 0$ satisfies $X = 0$.

1. **Small Cases ($n \in \{3, 4\}$) & $n = 5$ SSP Seeds:** Explicit symmetric projectors handle $n = 3, 4$ (`q_top_eq_two`, `q_four_one_edge`). For $n = 5, e(H) = 2$ ($H \cong P_3 \sqcup 2K_1$ or $2K_2 \sqcup K_1$), explicit rational rank-$3$ Gram projectors $P = U U^\top$ satisfy `IsGoodProj` (`good_proj_five_two_edges`).
2. **Flat-Space Cayley IFT Perturbation, Edge Deletion & Pendant Reduction:** Using the rational Cayley parameterization $Q(K) = (I - K)(I + K)^{-1}$ on skew-symmetric matrices and Mathlib's flat-space Inverse Function Theorem (`cayley_ift_curve`), SSP implies surjectivity of the commutator map $K \mapsto ([P_0, K]_e)_{e \in E(H)}$, yielding single-edge deletion (`ssp_delete_edge`, reducing $e(H) \le n - 3$ to the tight budget $e(H) = n - 3$) and degree-$1$ pendant extension (`pendant_extend_fin`).
3. **Leaf-Free Core Gram Construction ($\delta(F) \ge 2$):** At exact budget $e(H) = n - 3$ with no degree-$1$ vertices, $H$ splits into a nonempty leaf-free core $F = H[S]$ ($s = |S| > 0$, $\delta(F) \ge 2$) and $T = n - s$ isolated vertices, where $e(F) = s + k$ gives $T = k + 3 \ge 3$. Every component of $F$ contains a spanning unicyclic subgraph (`exists_spanning_unicyclic_forest`). Explicit stress-free faithful orthogonal representations (`IsCoreGram` + `IsStressFree`) are constructed in $\mathbb{R}^4$ for cycles (`core_gram_cycleGraph`), extended along trees (`pendant_gram_step`), combined across components via generic $\mathrm{SO}(4)$ Cayley rotations (`disjoint_union_gram`), lifted across the $k$ excess edges in $\mathbb{R}^{4+k}$ (`lift_many_edges`), and column-compressed to full column rank $r \in [3, \min(s, k + 4)]$ (`exists_full_rank_core_gram`).
4. **Parseval Frame Completion & SSP Inheritance:**
   - **Full-rank regime ($r \le T$, `build_W0_full_rank`):** Uniform positive weights yield $W_0 \in \mathbb{R}^{T \times r}$ with $M^\top \mathrm{diag}(w) M + W_0^\top W_0 = \alpha I_r$ and trivial kernel.
   - **Tight-rank regime ($r = T + 1 = k + 4$, `build_W0_tight_rank`):** Edge counting forces $F \ne K_s$, giving a non-edge $\{u_0, v_0\} \notin E(F)$. Perturbing $A_0 = t_0 a a^\top + b b^\top$ ($a = M_{u_0}, b = M_{v_0}$) to $Q_\varepsilon = A_0 + \varepsilon M^\top M$ isolates a simple top eigenvalue $\alpha = \lambda_{\max}(Q_\varepsilon)$ whose unit eigenvector $h$ is non-collinear with every row $M_i$, yielding $W_0$ of rank $T = r - 1$ with $\ker W_0 = \mathbb{R} h$.
   - Generic $\mathrm{SO}(T)$ row-mixing via a product of two Cayley transforms (`orthogonal_mix_rows`) eliminates accidental orthogonalities and parallelisms while preserving $W^\top W = W_0^\top W_0$, transferring stress-freeness directly to SSP of the rank-$r$ projector $P \in S(G)$ (`complete_core_to_proj`).

---

## 3. Verification Summary

- **Lean / Mathlib:** Lean `v4.33.1`, statement `OMA.S_arxiv_2411_12917.main`.
- **Kernel verification (`safe_check.py`):** `ACCEPTED` — `6,913` lines, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **Transparency:** Proof construction and Lean 4 formalization developed by `@devallibus` with AI assistance (Gemini 4 Carbon) and independently verified end-to-end by the Lean 4 kernel.
