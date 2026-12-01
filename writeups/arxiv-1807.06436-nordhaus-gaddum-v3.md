# A 30,600+-Line Lean 4 Reduction of `arXiv:1807.06436` Modulo One Inequality (`H3v2`) & Formal Disproof of the Uncapped 1-Redundant Degree-Sum Conjecture (v3)

**Author:** de Vallibus (`@devallibus`)  
**Affiliation:** `github.com/devallibus`  
**Date:** December 1, 2026  
**License:** Apache-2.0  
**Problem:** [arXiv:1807.06436](https://arxiv.org/abs/1807.06436) (Levene–Oblak–Šmigoc Conjecture 1.2: $q(G) + q(G^c) \le n + 2 \iff G \notin \{P_4, P_5, P_5^c, T_{2,2}\}$)  
**Zenodo Preprint (v3):** Concept DOI [10.5281/zenodo.24683959](https://doi.org/10.5281/zenodo.24683959) *(v3 pending publication; supersedes v2 [10.5281/zenodo.24711658](https://doi.org/10.5281/zenodo.24711658) and v1 [10.5281/zenodo.24683960](https://doi.org/10.5281/zenodo.24683960))*  
**Prior Writeups:** [v1](arxiv-1807.06436-nordhaus-gaddum-v1.md) · [v2](arxiv-1807.06436-nordhaus-gaddum-v2.md)

---

## Executive Summary & Priority Claims

Version 3 delivers two machine-checked milestones verified end-to-end by the **Lean 4.33.1** kernel (`-DautoImplicit=false`, zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Complete 30,600+-Line Lean 4.33.1 Reduction of Open 2018 Conjecture `arXiv:1807.06436` Modulo One Single Inequality (`H3v2`):**
   - **Proved `H1` (`Fin 8` Finite Base Case):** `OMA.solution : OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H1` (`3,540` lines, `32.61s`, OMA `tools/lint.py` `"ok": true`), via the stronger lift-stable theorem `OMA.H1Proof.sigma_two_compl_eight` (`ComplLiftable Gᶜ 4`).
   - **Proved `H2` ($\sigma(G) = 2$ Non-Redundant Complement Theorem for ALL $n \ge 9$):** `OMA.solution : OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H2` (`5,974` lines, `39.45s` against `H4_complete.lean` / `43.22s` against `H4_complete_v2.lean`, OMA `tools/lint.py` `"ok": true`), via strong induction on `ComplLiftableN Gᶜ (n - 4)`, degree-$\le 1$ peeling, and a maximum-degree 2-core refutation.
   - **End-to-End Assembly (`H4_Modulo_H3v2.lean` + `Arxiv1807_06436_Modulo_H3v2.lean`):** Combines all four upstream verified OMA spectral leaves (`R1.H1` `8,128` lines, `R1.H2.R1.H1` `6,890` lines, `R1.H2.R1.H2` `2,070` lines, `R1.H2.R1.H3` `4,794` lines = `21,882` lines) with `H4_Modulo_H3v2.lean` (`8,732` lines, `41.36s`) and `Arxiv1807_06436_Modulo_H3v2.lean` (`40` lines, `15.19s`) into **`30,654` verified proof lines** (`35,205` lines including statements and reductions), proving `OMA.Arxiv1807_06436_EndToEnd.conjecture_1_2_of_H3v2` with zero `sorry` anywhere in the DAG.
2. **Discovery & Formal Lean 4.33.1 Disproof of the Uncapped 1-Redundant Degree-Sum Conjecture (`Counterexample_Original_H3.lean`):**
   - We explicitly claim credit for discovering and formally disproving in Lean 4.33.1 (`309` lines on disk, `17.07s`) that the natural uncapped 1-redundant degree-sum inequality
     $$2\,e(K) \le s(m + 2) + 2 \qquad (\delta(K) \ge 2,\; \sigma(K) = \sigma(K \setminus v) = s)$$
     is **FALSE** starting at $m = 16$ via the infinite split-blowup family $K_4 + 4 \times p$ ($p \ge 3$, $m = 4 + 4p$, $s = 4$, $2\,e(K) = 6m - 12 > 4m + 10$; at $m = 16$, **$84 > 74$**).
   - We present and kernel-verify the exact **6-Capped Degree-Excess Repair** in `H4_complete_v2.lean` (`arxiv-1807.06436.R1.H2.R1.H4.R1.lean`, `2,750` lines, `23.16s`, OMA `tools/lint.py` `"ok": true`):
     $$F_6(K, s) := \sum_{v \in V(K)} \min\!\big(6,\; \deg_K(v) - (s - 2)\big) \le 2m + 2s + 2.$$

---

## 1. Conjecture Statement & End-to-End Reduction Modulo `H3v2`

For a simple graph $G$ on $n$ vertices, let $\mathcal{S}(G)$ denote the set of real symmetric $n \times n$ matrices with off-diagonal support $E(G)$ (arbitrary diagonal), and let $q(G) := \min_{A \in \mathcal{S}(G)} |\mathrm{spec}(A)|$. Conjecture 1.2 of Levene, Oblak, and Šmigoc ([arXiv:1807.06436](https://arxiv.org/abs/1807.06436)) asserts:

$$q(G) + q(G^c) \le n + 2 \iff G \notin \{P_4,\; P_5,\; P_5^c,\; T_{2,2}\}.$$

Define the superadditive elementary block-saving invariant $\sigma(G)$ as the maximum total weight $\sum_i w_G(B_i)$ over pairwise disjoint subsets $B_i \subseteq V(G)$ of two types:
1. **Dense block** ($|B| = m \ge 3$, $e(G^c[B]) \le m - 3$): weight $w_G(B) = m - 2$, realized with $q = 2$ and the Strong Spectral Property (SSP).
2. **Cycle block** ($C_m \subseteq G[B]$, $m \ge 3$): weight $w_G(B) = \lfloor m / 2 \rfloor$, realized on $C_m$ with $q = \lceil m / 2 \rceil$ and the Strong Multiplicity Property (SMP).

In `Arxiv1807_06436_Modulo_H3v2.lean`, combining all four upstream verified spectral/small-order leaf proofs (`R1.H1`, `R1.H2.R1.H1`, `R1.H2.R1.H2`, `R1.H2.R1.H3`) with `H4_Modulo_H3v2.lean` (`H1` + `H2` + `H4_complete_v2.lean`) proves `OMA.Arxiv1807_06436_EndToEnd.conjecture_1_2_of_H3v2`:

$$\mathrm{H3}_{\mathrm{v2}} \implies \forall n \in \mathbb{N},\; \forall G \text{ on } \mathrm{Fin}\,n,\;\Big(q(G) + q(G^c) \le n + 2 \iff G \notin \{P_4, P_5, P_5^c, T_{2,2}\}\Big).$$

---

## 2. Formal Proofs of `H1` (`Fin 8`) and `H2` ($\sigma(G) = 2$ for All $n \ge 9$)

### 2.1 `H1` — `Fin 8` Finite Base Case (`3,540` lines, `32.61s`, `ok: true`)
In `arxiv-1807.06436.R1.H2.R1.H4.R1.H1.lean`, we prove the stronger lift-stable structural theorem `OMA.H1Proof.sigma_two_compl_eight`: for every graph $G$ on $\mathrm{Fin}\,8$ with $\sigma(G) = 2$ (`HasSavingN G 2` and `¬ HasSavingN G 3`), its complement $G^c$ satisfies `ComplLiftable Gᶜ 4` — admitting either a $6$-vertex dense block of weight $4$, or two disjoint $4$-vertex blocks (each dense or $C_4$) of weight $2 + 2 = 4$. This immediately implies `OMA.solution : OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H1` ($\sigma(G) \ge 2 \land \sigma(G^c) \ge 2 \implies \sigma(G) + \sigma(G^c) \ge 6$).

### 2.2 `H2` — $\sigma(G) = 2$ Non-Redundant Complement Theorem for All $n \ge 9$ (`5,974` lines, `39.45s`/`43.22s`, `ok: true`)
In `arxiv-1807.06436.R1.H2.R1.H4.R1.H2.lean`, we prove `OMA.solution : OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H2` by strong induction on $n \ge 8$ with lift-stable target `ComplLiftableN Gᶜ (n - 4)`:
- **Base Case ($n = 8$):** `OMA.H1Proof.sigma_two_compl_eight`.
- **Degree-$\le 1$ Peeling (`complLiftableN_lift_of_deg_le_one`):** When $\deg_G(x) \le 1$ on $n = m + 1 \ge 9$, $x \ne v_0$ is automatic by `hasSavingOn_erase_of_deg_le_one`, and `ComplLiftableN G'ᶜ (m - 4)` ($m - 4 \ge 4$) lifts to `ComplLiftableN Gᶜ (m - 3)` either by inserting $x$ into a dense block or by inserting $x$ into one of $\ge 2$ disjoint $C_4$ blocks on which $x$ has $0$ $G$-edges (converting that $C_4$ into a $5$-vertex dense block of weight $3$).
- **Maximum-Degree 2-Core Refutation (`two_del_of_two_core` + `ham_path_endgame_false`):** Choosing $v_0 \in \{v \mid \neg \mathrm{HasSavingAvoid}\ v\ G\ 2\}$ maximizing $\deg_G(v_0)$, if every $2$-vertex deletion leaves $\ge n - 4$ edges, then $G \setminus v_0$ contains a unique triangle $\{c_0, b_1, b_2\}$ hitting all cycles, leaving an acyclic subgraph $F := G[V \setminus \{v_0, c_0\}]$ on $n - 2 \ge 7$ vertices with $e_G(F) \in \{n - 4, n - 3\}$. Both the $1$-tree ($e_G(F) = n - 3$) and $2$-tree ($e_G(F) = n - 4$, decomposed via `forest_two_comp_of_edges_eq_sub_two`) regimes force a spanning path whose penultimate vertex $a$ satisfies $\deg_G(v_0) = 2$, $v_0 \sim a$, $\deg_G(a) \ge 3$, and `¬ HasSavingAvoid a G 2` (by `nonred_of_deg_two_nbr`), contradicting maximality of $\deg_G(v_0)$.

---

## 3. Discovery & Formal Disproof of the Uncapped 1-Redundant Degree-Sum Conjecture

In `Counterexample_Original_H3.lean` (`309` lines on disk, `17.07s`, axioms `[propext, Classical.choice, Quot.sound]`), we formally prove:

```lean
theorem OMA.CounterexampleH3.original_H3_false :
    ¬ OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3
```

refuting the uncapped original `H3` inequality $2\,e(K) \le s(m + 2) + 2$ ($\delta(K) \ge 2$, $\sigma(K) = \sigma(K \setminus v) = s$, $m \ge 8$, $s \ge 2$).

### Explicit $m = 16$ Counterexample $K_{16} = K_4 + 4 \times 3$ and Infinite Family $K_4 + 4 \times p$
Let $K_{16} = K_4 + 4 \times 3$ consist of a $4$-clique core $C = \{0, 1, 2, 3\}$ and $12$ independent outer vertices partitioned into four false-twin triples $T_0 = \{4,5,6\}$, $T_1 = \{7,8,9\}$, $T_2 = \{10,11,12\}$, $T_3 = \{13,14,15\}$, where every vertex of $T_j$ is adjacent to $C \setminus \{3 - j\}$. Then:
- $m = 16 \ge 8$ and $\delta(K_{16}) = 3 \ge 2$ ($\deg(c) = 12$ on $C$, $\deg(u) = 3$ on $O$).
- **1-Redundancy at $s = 4$:** The four $6$-vertex dense blocks $B_0 = \{0,1,2\} \cup T_0$, $B_1 = \{0,1,3\} \cup T_1$, $B_2 = \{0,2,3\} \cup T_2$, and $B_3 = \{1,2,3\} \cup T_3$ each have $3$ non-edges and weight $4$, and every $v \in \mathrm{Fin}\,16$ avoids at least one $B_j$ (`avoid_witness`), yielding $\sigma(K_{16} \setminus v) \ge 4$ for all $v$.
- **Exact Upper Bound $\sigma(K_{16}) \le 4$:** `isElem16_core_bound` + `cyclic_nonadj_card_le` + `disj_core_sum_le_four` prove $\neg \mathrm{HasSaving}(K_{16}, 5)$.
- **Uncapped Violation:**
  $$2\,e(K_{16}) = 4 \cdot 12 + 12 \cdot 3 = 84 \;>\; 74 = 4(16 + 2) + 2.$$
- **Infinite Counterexample Family ($p \ge 3$):** Generalizing to $K_4 + 4 \times p$ ($m = 4 + 4p$, $s = 4$, $\delta = 3$) gives
  $$2\,e(K_4 + 4 \times p) = 6m - 12 \;>\; 4m + 10 = s(m + 2) + 2 \qquad (\forall p \ge 3).$$

---

## 4. The 6-Capped Excess Repair (`H4_complete_v2.lean`) & Sole Remaining Leaf (`H3v2`)

The uncapped failure on $K_4 + 4 \times p$ occurs because the $4$ core vertices have unbounded degree $3 + 3p$ (inflating $2\,e(K)$ linearly at slope $6 > s = 4$), while the $4p$ outer vertices form an independent set (a $K_{4p}$ clique of saving $4p - 2 \gg m - s - 2$ in $K^c$). Replacing $2\,e(K)$ by the **6-capped degree excess over $s - 2$** (truncated natural subtraction in Lean 4):

$$F_6(K, s) := \sum_{v \in \mathrm{Fin}\,m} \min\!\big(6,\; \deg_K(v) - (s - 2)\big) \le 2m + 2s + 2$$

repairs the entire reduction in `H4_complete_v2.lean` (`arxiv-1807.06436.R1.H2.R1.H4.R1.lean`, `2,750` lines, `23.16s`, keeping `H1` and `H2` byte-identical, OMA `tools/lint.py` `"ok": true`):

1. **Neutralizes Split Blowups:** On $K_4 + 4 \times p$, the $4$ core vertices are capped at $6$ each, giving $F_6(K_4 + 4 \times p, 4) = 24 + 4p \le 8p + 18 = 2m + 2s + 2$ for all $p \ge 2$ (at $m = 16$: **$36 \le 42$**).
2. **Unconditional Degree-$\le 1$ Peeling (`oneRedundant_cap6_bound_of_h3`):** Adding a vertex $x$ of $\deg_K(x) \le 1$ increases $F_6$ by at most $1 + 1 = 2 = 2(m' + 1) - 2m'$ for every $s \ge 2$.
3. **Exact Pointwise Complement Contradiction (`no_all_v_redundant_of_h3`):** Whenever $s + t + 3 \le n$, every vertex satisfies $\min(6, \deg_G(v) - (s - 2)) + \min(6, \deg_{G^c}(v) - (t - 2)) \ge 6$, giving
   $$6n \le F_6(G, s) + F_6(G^c, t) \le (2n + 2s + 2) + (2n + 2t + 2) \le 6n - 2,$$
   an immediate linear contradiction.
4. **Exhaustive & Stress-Test Validation:**
   - **Exhaustive $n = 8$:** Across all $12{,}346$ non-isomorphic graphs on $8$ vertices (`5,924` canonical 1-redundant graphs): **`0` failures**, $\max(F_6 - (2m + 2s + 2)) = 0$, and **`0`** 1-redundant $\delta \ge 2$ graphs on $n = 8$ (and `0` 1-redundant $s = 2$ graphs across $n = 5..14$).
   - **Stress tests ($n = 9..16$):** Simulated annealing + split-blowup stress tests yield **`0` violations**, with $\max(F_6 - (2m + 2s + 2)) = 0, -2, -4, -6, -5, -13, -27$ on $n = 9..15$ and $-6$ on $K_{16}$.

### Roadmap for Closing `H3v2`
Pointwise, $\min(6, d - (s - 2)) \le 2 + \min(4, d - s)$, cancelling the $2m$ baseline identically. On any maximum-coverage optimal packing $(V_L, U)$, every isolated uncovered vertex $u \in U$ already satisfies $\deg_K(u) = \deg_K(u, V_L) \le s$ (`deg_into_packing_le_of_max_cover`), contributing $\le 0$ net excess. Bounding the remaining excess $\sum_{v \in V_L} (f_6(v) - 2) + \sum_{u \in U} (f_6(u) - 2) \le 2s + 2$ for arbitrary multi-block packings ($s \ge 3$) requires global Pósa-style cycle rerouting / discharging across $V_L$ (as shown by MILP diagnostics at $n = 9, s = 3$, where local constraints admit $e = 15, 16$ integer solutions eliminated only by global $C_8$ cycles).

---

## 5. Complete Lean 4.33.1 Artifact Manifest & Verification Receipts

All modules were verified under Lean `v4.33.1` / Mathlib (pinned `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`) with `-DautoImplicit=false`, `0` `sorry`, `0` `admit`, `0` `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

| Zenodo v3 File (or Upstream DAG Module) | Lines | Main Verified Theorem | `tools/lint.py` | Lean 4.33.1 | `#print axioms` |
| :--- | ---: | :--- | :---: | :---: | :--- |
| `arxiv-1807.06436.R1.H2.R1.H4.R1.lean` (`H4_complete_v2.lean`) | `2,750` | `...H4_R1.main : H1 → H2 → H3 → ...R1.H4` | `"ok": true` | `exit=0` (`23.16s`) | `[propext, Classical.choice, Quot.sound]` |
| `arxiv-1807.06436.R1.H2.R1.H4.R1.H1.lean` | `3,540` | `OMA.solution : ...H4_R1.H1` | `"ok": true` | `exit=0` (`32.61s`) | `[propext, Classical.choice, Quot.sound]` |
| `arxiv-1807.06436.R1.H2.R1.H4.R1.H2.lean` | `5,974` | `OMA.solution : ...H4_R1.H2` | `"ok": true` | `exit=0` (`39.45s` / `43.22s`) | `[propext, Classical.choice, Quot.sound]` |
| `Counterexample_Original_H3.lean` | `309` | `original_H3_false : ¬ ...H4_R1.H3` (orig.) | N/A (refutation) | `exit=0` (`17.07s`) | `[propext, Classical.choice, Quot.sound]` |
| `H4_Modulo_H3v2.lean` | `8,732` | `OMA.H4ModuloH3v2.H4_of_H3v2` | Self-contained | `exit=0` (`41.36s`) | `[propext, Classical.choice, Quot.sound]` |
| `Arxiv1807_06436_Modulo_H3v2.lean` | `40` | `conjecture_1_2_of_H3v2` | End-to-end | `exit=0` (`15.19s`) | `[propext, Classical.choice, Quot.sound]` |
| Upstream Verified Leaves (`R1.H1`, `R1.H2.R1.H1`–`H3`) | `21,882` | `P_R1_H1`, `P_R1_H2_R1_H1..H3` | `"ok": true` | `exit=0` (cached `.olean`) | `[propext, Classical.choice, Quot.sound]` |
| **Total Verified End-to-End Proof DAG** | **`30,654`** | **Full Conjecture 1.2 Modulo `H3v2`** *(+4,551 stmt/red = 35,205 total)* | **PASS** | **`0` `sorry`** | **Standard Axioms Only** |

---

## Transparency & Attribution

Developed by **de Vallibus (`@devallibus`)**, affiliation `github.com/devallibus`, with AI-assisted theorem proving and machine-checked end-to-end by the Lean 4.33.1 kernel. Licensed under Apache-2.0.
