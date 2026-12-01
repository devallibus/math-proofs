# Strict Separation of Bridged and 2-Connected Extremal Cubic Graphs Avoiding Cycles of Length 4, 8, and 16 (Erdős–Gyárfás Conjecture)

**Author:** de Vallibus (`@devallibus`)  
**Date:** December 1, 2026  
**Zenodo DOI:** [10.5281/zenodo.24719655](https://doi.org/10.5281/zenodo.24719655) *(concept DOI: [10.5281/zenodo.24719654](https://doi.org/10.5281/zenodo.24719654))*  
**Target:** Erdős–Gyárfás Conjecture (1995) / Erdős Problem #64 (every graph with $\delta(G) \ge 3$ contains a cycle of length $2^k$)  
**Formalization:** [`LeafBlockObstructions.lean`](../lean/LeafBlockObstructions.lean) (**1,281 lines**, Lean 4.33.1 / Mathlib, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only)  
**License:** Apache-2.0

---

## Main Results

Let $f(4)$ be the minimum order of a cubic graph avoiding cycles of lengths $4, 8,$ and $16$, and let $f_{\mathrm{bridged}}(4)$ be the minimum order of a **bridged** (1-edge-connected, not 2-connected) cubic graph avoiding $C_4, C_8,$ and $C_{16}$.

1. **Theorem 1 (Exact Exhaustive UNSAT to $m = 43$):** No 2-connected $(C_4, C_8, C_{16})$-free cubic leaf-block (Type I or Type II) exists on any odd order $m \le 43$ (`29,701,862` canonical search nodes at $m = 43$, validated under a 5-lock soundness audit with 0 discrepancies).
2. **Theorem 2 (Strict Separation of Bridged vs. 2-Connected $f(4)$):** Every bridged cubic graph contains at least two vertex-disjoint 2-connected cubic leaf-blocks (leaves of its bridge-block tree), each of odd order $\ge 45$. Therefore every bridged cubic $(C_4, C_8, C_{16})$-free graph — and hence every bridged cubic counterexample to Erdős–Gyárfás — has order at least $45 + 45 = \mathbf{90}$:
   $$f(4) \le 78 < \mathbf{90} \le f_{\mathrm{bridged}}(4).$$
   In particular, **every extremal cubic graph realizing $f(4)$ is necessarily 2-connected (bridgeless)**.
3. **Theorem 3 (Complete $(C_4, C_8)$-Free Leaf-Block Census through $m = 31$):** Zero 2-connected $(C_4, C_8)$-free cubic leaf-blocks exist for $m \le 21$. Across $m \in \{23, 25, 27, 29, 31\}$, there are **exactly 488,293** canonical rooted isomorphism classes (`4`, `109`, `1,904`, `26,558`, `459,718`), and **every single one contains at least 111 distinct 16-cycles** ($\min C_{16} = 111$ at $m=23$, $126$ at $m=25$, $124$ at $m=27$, $121$ at $m=29$, $138$ at $m=31$) — independently proving UNSAT across the entire $C_{32}$-free bridged frontier ($2m \le 62$) with incremental $C_{16}$ pruning disabled.
4. **Theorem 4 (Kernel-Verified Lean 4 Structural Obstructions):** [`LeafBlockObstructions.lean`](../lean/LeafBlockObstructions.lean) proves in Lean 4.33.1 / Mathlib:
   - `leafBlock_card_odd` (every cubic leaf-block has odd order),
   - `no_bipartite_leafBlock` (zero bipartite cubic leaf-blocks exist at *any* order, since $3|X| - 1 = 3|Y|$ is impossible mod 3),
   - `typeI_smoothing_regular` & `typeII_contraction_regular` (exact reduction of $C_4$-free Type-I and Type-II leaf-blocks to single-edge operations on cubic graphs of order $|V| - 1$ and $|V| - 3$),
   - `moore_girth9_leafBlock_bound` & `no_girth9_leafBlock_le_31` (girth $\ge 9 \implies |V| \ge 39$),
   - `bridged_leafBlocks_order_bound` ($|V| \ge 2M + 4$).

---

## Exact Exhaustive Tables

| Order $m$ | Bridged $2m$ | $C_4$-free (I / II / Tot) | $(C_4, C_8)$-free (I / II / Tot) | Min $C_{16}$ ($(C_4,C_8)$-free) | `C4C8C16` Nodes | Time (6T) | Status |
|---:|---:|---:|---:|---:|---:|---:|:---:|
| 15 | 30 | `480 / 64 / 544` | `0 / 0 / 0` | — (min `(0,3,0)`) | 199 | 0.000s | **EXACT UNSAT** |
| 17 | 34 | `5,708 / 605 / 6,313` | `0 / 0 / 0` | — | 474 | 0.000s | **EXACT UNSAT** |
| 19 | 38 | `79,051 / 6,972 / 86,023` | `0 / 0 / 0` | — | 1,263 | 0.001s | **EXACT UNSAT** |
| 21 | 42 | — | `0 / 0 / 0` | — | 3,263 | 0.003s | **EXACT UNSAT** |
| 23 | 46 | — | `2 / 2 / 4` | **111** | 8,137 | 0.006s | **EXACT UNSAT** |
| 25 | 50 | — | `101 / 8 / 109` | **126** | 19,610 | 0.016s | **EXACT UNSAT** |
| 27 | 54 | — | `1,721 / 183 / 1,904` | **124** | 45,237 | 0.045s | **EXACT UNSAT** |
| 29 | 58 | — | `23,682 / 2,876 / 26,558` | **121** | 102,584 | 0.124s | **EXACT UNSAT** |
| 31 | 62 | — | `417,450 / 42,268 / 459,718` | **138** | 232,657 | 0.279s | **EXACT UNSAT** |
| 33 | 66 | — | — | — | 527,285 | 0.674s | **EXACT UNSAT** |
| 35 | 70 | — | — | — | 1,192,136 | 1.822s | **EXACT UNSAT** |
| 37 | 74 | — | — | — | 2,661,200 | 8.581s | **EXACT UNSAT** |
| 39 | 78 | — | — | — | 5,908,853 | 30.718s | **EXACT UNSAT** |
| 41 | 82 | — | — | — | 13,208,104 | 81.743s | **EXACT UNSAT** |
| **43** | **86 (elim. $\le 88$)** | — | — | — | **29,701,862** | **250.164s** | **EXACT UNSAT** |

---

## Five-Lock Soundness Audit

1. **Prefix Canonicity OFF vs. ON:** Exact canonical graph-set match on $m = 7, 9, 11, 13, 15$ (`544 == 544`, 24× speedup) and $m = 23$ (`4 == 4`, 117× speedup).
2. **Edge-by-Edge Cycle Checks:** `edge_creates_c8` verified on 12,659 edges and zero-allocation stack `edge_creates_c16` verified on 13,191 edges against brute force — **0 discrepancies**.
3. **Positive & Independent Controls:** `C4C16 == C4Only` (`544 == 544`) at $m = 15$; full `C4C8` enumeration without `edge_creates_c16` verified $C_{16} \ge 111$ on all 488,293 graphs through $m = 31$.
4. **Independent `batsat` CDCL + CEGAR SAT Check:** Zero shared search/pruning code independently proved UNSAT at $m = 9, 11, 13$.
5. **Type-I/II Reduction & 2-Connectivity Check:** 0 discrepancies across 100% of canonical graphs through $m = 23$ and sample of $m = 25$.
