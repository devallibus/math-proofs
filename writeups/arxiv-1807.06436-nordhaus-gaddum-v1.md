# Spectral-to-Combinatorial Reduction & Verified H1/H2 Modules for the Nordhaus–Gaddum Minimum Distinct Eigenvalues Conjecture (arXiv:1807.06436 — v1)

**Problem:** [arXiv:1807.06436](https://arxiv.org/abs/1807.06436) (`arxiv-1807.06436.R1.H2`, $n \ge 8$ regime of Conjecture 1.2)  
**Zenodo Preprint (v1):** [10.5281/zenodo.24683960](https://doi.org/10.5281/zenodo.24683960) *(concept DOI: [10.5281/zenodo.24683959](https://doi.org/10.5281/zenodo.24683959))*  
**Formal Lean 4 Modules (10,347 lines total):**
- Reduction `R1.H2.R1`: [`lean/arxiv-1807.06436.R1.H2.R1.lean`](../lean/arxiv-1807.06436.R1.H2.R1.lean) (1,387 lines, 74.3 KiB — **CI `SUCCESS`** on [PR #153134](https://github.com/lefttosolve2/open-math-agents/pull/153134))
- Module `H1` (Dense-Block SSP): [`lean/arxiv-1807.06436.R1.H2.R1.H1.lean`](../lean/arxiv-1807.06436.R1.H2.R1.H1.lean) (6,890 lines, 383.7 KiB — kernel-verified, queued for PR upon `#153134` merge)
- Module `H2` (SMP Block-Packing & Cycle Supergraph Bridge): [`lean/arxiv-1807.06436.R1.H2.R1.H2.lean`](../lean/arxiv-1807.06436.R1.H2.R1.H2.lean) (2,070 lines, 98.9 KiB — kernel-verified, queued for PR upon `#153134` merge)

**Status Note (v1):** This Version 1 deposit unconditionally proves and kernel-verifies `OMA.R_arxiv_1807_06436_R1_H2_R1.main`, `H1`, and `H2`. Modules `H3` (High-$q$ Theorem 6.3) and `H4` (Pure Extremal Graph Theory Theorem $(\star)$) are actively in progress and will be released in Version 2 under the same Zenodo concept DOI.  
**Author / Credit:** `@devallibus`

---

## 1. Conjecture & Superadditive Saving Invariant $\sigma(G)$

For a simple graph $G$ on $n$ vertices, let $S(G)$ be the set of real symmetric $n \times n$ matrices with off-diagonal support $E(G)$, and let $q(G)$ be the minimum number of distinct eigenvalues attained over $S(G)$. Levene, Oblak, and Šmigoc ([arXiv:1807.06436](https://arxiv.org/abs/1807.06436), Conjecture 1.2) conjectured:

$$q(G) + q(G^c) \le n + 2 \iff G \notin \{P_4, P_5, P_5^c, T_{2,2}\}.$$

Define the elementary block-saving invariant $\sigma(G)$ as the maximum total weight $\sum_i w_G(B_i)$ over pairwise disjoint blocks $B_i \subseteq V(G)$ of two types:
1. **Dense block** ($|B| = m \ge 3$, $e(G^c[B]) \le m - 3$): weight $w_G(B) = m - 2$, realized with $q = 2$ and the **Strong Spectral Property (SSP)**.
2. **Cycle block** ($C_m \subseteq G[B]$, $m \ge 3$): weight $w_G(B) = \lfloor m / 2 \rfloor$, realized on $C_m$ with $q = \lceil m / 2 \rceil$ and the **Strong Multiplicity Property (SMP)**.

---

## 2. Unconditionally Verified Results in Version 1

1. **Reduction `OMA.R_arxiv_1807_06436_R1_H2_R1.main` (1,387 lines, CI `SUCCESS` on PR #153134):**
   - Proves induced dense-block SSP transport (`dense_elem_to_ssp` & `q_add_saving_le_card`) connecting `H1` + `H2` to $q(G) + \sigma(G) \le n$.
   - Proves unconditionally the **Universal Low-Saving 2-Vertex Deletion Theorem** (`two_del_of_not_saving_two` & `saving_compl_of_not_saving_two`): for every graph $G$ on $n \ge 8$ vertices with $\sigma(G) \le 1$, there exist two distinct vertices $u \ne v$ such that $e(G \setminus \{u, v\}) \le n - 5$, yielding a dense block of $G^c$ of size $n - 2$ saving $n - 4$ eigenvalues ($q(G^c) \le 4$) and completely resolving $\min(\sigma(G), \sigma(G^c)) \le 1$ modulo `H3`.
   - Reduces `OMA.R_arxiv_1807_06436_R1.H2` ($n \ge 8$) cleanly to `(H1, H2, H3, H4)`.

2. **Module `H1` — Dense-Block SSP (6,890 lines):**
   - Machine-checked Lean 4 proof of the SSP refinement of `arXiv:2411.12917`: explicit rational $n = 5$ SSP seeds, flat-space Cayley IFT edge-deletion and pendant reductions, stress-free $\mathbb{R}^{4+k}$ core Gram representations, and generic $\mathrm{SO}(T)$ Parseval frame completion.

3. **Module `H2` — SMP Block-Packing & Cycle Supergraph Bridge (2,070 lines):**
   - Machine-checked Lean 4 formalization of the supergraph and direct-sum SMP machinery (`arXiv:1511.06705`, Theorems 34, 36, and 48):
     - `hasSMP_fromBlocks`: pairwise coprime characteristic-polynomial shifting + Bézout / Cayley–Hamilton trace and commutator splitting.
     - `q_le_of_smp_subgraph`: Cayley-polynomial map $\Psi_A(k, c) = Q(k)\bigl(A + \sum_{r=0}^{n-1} c_r A^r\bigr)Q(k)^\top$ via `HasStrictFDerivAt.map_nhds_eq_of_surj`.
     - `flipCycleMat_hasSMP` & `flipCycleMat_roots_le`: Chebyshev polynomials and anti-diagonal propagation of $C X - X C = 0$.

---

## 3. Verification Summary

- **Lean / Mathlib:** Lean `v4.33.1`, pinned `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- **Independent Kernel Audit:** All three files independently compiled from source with `_root_`-qualified statement guards (`EXIT: 0`), zero `sorry`, zero `native_decide`, `tools/lint.py` `"ok": true`, and standard axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **Transparency:** Developed by `@devallibus` with AI assistance (Antigravity / Gemini 4 Carbon) and machine-checked by the Lean 4 kernel.
