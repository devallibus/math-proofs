# Complete Spectral Infrastructure & Reduction to a Single Pure Extremal Lemma for the Nordhaus–Gaddum Minimum Distinct Eigenvalues Conjecture (arXiv:1807.06436 — v2)

**Problem:** [arXiv:1807.06436](https://arxiv.org/abs/1807.06436) (`arxiv-1807.06436.R1.H2`, $n \ge 8$ regime of Conjecture 1.2)  
**Zenodo Preprint (v2):** [10.5281/zenodo.24711658](https://doi.org/10.5281/zenodo.24711658) *(concept DOI: [10.5281/zenodo.24683959](https://doi.org/10.5281/zenodo.24683959); supersedes v1 [24683960](https://doi.org/10.5281/zenodo.24683960))*  
**Formal Lean 4 Modules (16,833 kernel-verified lines total):**
- Reduction `R1.H2.R1`: [`lean/arxiv-1807.06436.R1.H2.R1.lean`](../lean/arxiv-1807.06436.R1.H2.R1.lean) (1,387 lines, 74.3 KiB — **CI `SUCCESS`** on [PR #153134](https://github.com/lefttosolve2/open-math-agents/pull/153134))
- Module `H1` (Dense-Block SSP): [`lean/arxiv-1807.06436.R1.H2.R1.H1.lean`](../lean/arxiv-1807.06436.R1.H2.R1.H1.lean) (6,890 lines, 383.7 KiB — audited PASS, queued for PR upon `#153134` merge)
- Module `H2` (SMP Block-Packing & Flipped-Cycle Supergraph Bridge): [`lean/arxiv-1807.06436.R1.H2.R1.H2.lean`](../lean/arxiv-1807.06436.R1.H2.R1.H2.lean) (2,070 lines, 98.9 KiB — audited PASS, queued for PR upon `#153134` merge)
- Module `H3` (High-$q$ Nordhaus–Gaddum Theorem 6.3, **NEW in v2**): [`lean/arxiv-1807.06436.R1.H2.R1.H3.lean`](../lean/arxiv-1807.06436.R1.H2.R1.H3.lean) (4,794 lines, 252.7 KiB — audited PASS, queued for PR upon `#153134` merge)
- Module `H4` Partial Reduction (Ore + Girth-$\ge 5$ + `OneSidedBound -> H4`, **NEW in v2**): [`lean/arxiv-1807.06436.R1.H2.R1.H4-partial.lean`](../lean/arxiv-1807.06436.R1.H2.R1.H4-partial.lean) (1,692 lines, 90.9 KiB — audited PASS)

**Scope Note (v2):** Every spectral, linear-algebraic, and analytic component of the $n \ge 8$ regime (`R1.H2.R1`, `H1`, `H2`, `H3`) is now **100% formally proved and independently kernel-audited in Lean 4**. Together with `H4Proof.h4_of_one_sided_bound`, the entire $n \ge 8$ conjecture is formally reduced in Lean 4 to a single pure finite-graph extremal inequality (`H4Proof.OneSidedBound`), which remains open for Version 3.  
**Author / Credit:** `@devallibus`

---

## 1. Conjecture & End-to-End Spectral Elimination

For a simple graph $G$ on $n$ vertices, let $S(G)$ denote the set of real symmetric $n \times n$ matrices with off-diagonal support $E(G)$, and let $q(G)$ be the minimum number of distinct real eigenvalues attained over $S(G)$. Levene, Oblak, and Šmigoc ([arXiv:1807.06436](https://arxiv.org/abs/1807.06436), Conjecture 1.2) conjectured:

$$q(G) + q(G^c) \le n + 2 \iff G \notin \{P_4, P_5, P_5^c, T_{2,2}\}.$$

Define the superadditive elementary block-saving invariant $\sigma(G)$ as the maximum total weight $\sum_i w_G(B_i)$ over pairwise disjoint vertex subsets $B_i \subseteq V(G)$ of two types:
1. **Dense block** ($|B| = m \ge 3$, $e(G^c[B]) \le m - 3$): weight $w_G(B) = m - 2$, realized with $q = 2$ and the **Strong Spectral Property (SSP)**.
2. **Cycle block** ($C_m \subseteq G[B]$, $m \ge 3$): weight $w_G(B) = \lfloor m / 2 \rfloor$, realized on $C_m$ with $q = \lceil m / 2 \rceil$ and the **Strong Multiplicity Property (SMP)**.

Combining our five audited Lean 4 modules (`R1.H2.R1`, `H1`, `H2`, `H3`, and `H4Proof.h4_of_one_sided_bound`), the entire $n \ge 8$ regime of Conjecture 1.2 follows formally in Lean 4 from the single pure combinatorial inequality (zero matrix, eigenvalue, or spectral imports):

$$\mathrm{OneSidedBound}: \quad \forall n \ge 8,\ \forall s \ge 2,\ 2s + 3 \le n,\ \sigma(G) = s \implies \sigma(G^c) \ge n - 2 - s.$$

---

## 2. New Kernel-Verified Modules in Version 2

### 2.1 Module `H3` — High-$q$ Nordhaus–Gaddum Theorem (4,794 lines, Complete)
- Formalizes Theorem 6.3 of [arXiv:1807.06436](https://arxiv.org/abs/1807.06436): for every graph $G$ on $n \ge 8$ vertices with $q(G) \ge n - 1$, we have $q(G) + q(G^c) \le n + 2$.
- Proves Cayley SMP/SSP supergraph perturbation theorems, explicit integer SSP witnesses for the campstool ($5 \times 5$) and 3-sun ($6 \times 6$), an explicit $\mathbb{Z}[\sqrt{6}]$ orthogonal SSP witness `matP6c` for $(P_6)^c$ lifted to all $(P_m)^c$ ($m \ge 6$) via vertex-duplication SSP (Theorem 4.5 of arXiv:1807.06436), linear-forest embedding into $P_m$, and block-nullity cutset bounds across both acyclic and unicyclic regimes.

### 2.2 Module `H4` Partial Formalization — Reduction to `OneSidedBound` (1,692 lines)
- Formally proves in Lean 4 with zero matrix or analysis imports:
  1. Bidirectional subset-to-`Fin` `HasSaving` transport (`hasSavingOn_iff_hasSaving_induce`).
  2. Almost-universal vertex absorption (`hasSavingOn_insert_of_boostable_mem`): a vertex $x$ with $\deg_K(x) \le 1$ lifts any dense block or odd cycle in $K^c$ by $+1$, and $\deg_K(x) = 0$ upgrades $C_4$ to $D_5$.
  3. **Ore's Hamiltonian Cycle Theorem** (`exists_ham_cycle_of_ore`, `hasSaving_of_ore`): any graph on $m \ge 3$ vertices with $\deg(u) + \deg(v) \ge m$ for all non-adjacent $u \ne v$ admits a Hamiltonian cycle and hence $\sigma(H) \ge \lfloor m / 2 \rfloor$.
  4. **Girth-$\ge 5$ Complement Theorem** (`hasSaving_of_compl_girth_ge_five`): if $H^c$ is $\{K_3, C_4\}$-free on $m \ge 6$ vertices, then $\sigma(H) \ge \lfloor (m - 1) / 2 \rfloor$.
  5. **Symmetric Reduction** (`H4Proof.h4_of_one_sided_bound : OneSidedBound -> H4`): reduces the two-sided `H4` bound $\sigma(G) + \sigma(G^c) \ge n - 2$ to the one-sided regime $s = \sigma(G) \ge 2$, $2s + 3 \le n$.

---

## 3. Previously Verified Spectral Modules (Included in v2)

1. **Reduction `OMA.R_arxiv_1807_06436_R1_H2_R1.main` (1,387 lines, CI `SUCCESS` on PR #153134):** Induced dense-block SSP transport, unconditional Universal Low-Saving 2-Vertex Deletion Theorem ($\sigma(G) \le 1 \implies \sigma(G^c) \ge n - 4$), and reduction of $n \ge 8$ to `(H1, H2, H3, H4)`.
2. **Module `H1` — Dense-Block SSP (6,890 lines):** SSP refinement of [arXiv:2411.12917](https://arxiv.org/abs/2411.12917).
3. **Module `H2` — SMP Block-Packing & Flipped-Cycle Bridge (2,070 lines):** Formalization of Theorems 34, 36, and 48 of [arXiv:1511.06705](https://arxiv.org/abs/1511.06705).

---

## 4. Independent Verification & Audit Summary

- **Lean / Mathlib:** Lean `v4.33.1`, pinned `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- **Independent Audit Gate (PASS):** All five Lean 4 modules (16,833 lines total) were independently compiled from source with `_root_`-qualified statement guards, zero `sorry`, zero `admit`, zero `native_decide`, `tools/lint.py` `"ok": true` for all upstream submission files (`R1.H2.R1`, `H1`, `H2`, `H3`), and standard axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **Transparency:** Developed by `@devallibus` with AI assistance (Antigravity / Gemini 4 Carbon) and machine-checked end-to-end by the Lean 4 kernel.
