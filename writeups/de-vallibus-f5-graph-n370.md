# The de Vallibus $f(5)$-Graph ($N = 370$)

**Author:** de Vallibus (`@devallibus`)  
**Date:** December 1, 2026  
**Zenodo DOI:** [10.5281/zenodo.24726839](https://doi.org/10.5281/zenodo.24726839) (Concept DOI: [10.5281/zenodo.24726838](https://doi.org/10.5281/zenodo.24726838))  
**Lean 4.33.1 Kernel Certificate:** [`lean/DeVallibusF5_370.lean`](../lean/DeVallibusF5_370.lean) (4,813 lines, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)  
**Canonical Witness & Verifier:** [`notes/f5_n370_canonical_z5.g6`](../notes/f5_n370_canonical_z5.g6) · [`notes/verify_f5_hit.py`](../notes/verify_f5_hit.py)

---

## World Record Statement

Let $f(k)$ denote the minimum order of a finite simple 3-regular (cubic) graph containing no simple cycle of length $2^m$ for any $2 \le m \le k$ (Erdős–Gyárfás Conjecture, 1995). We lower the global $f(5)$ upper bound (avoiding $\{C_4, C_8, C_{16}, C_{32}\}$) from **Exoo (2014, `arXiv:1403.5636`)** and **Garcia (Sep 2026, `arXiv:2609.04686`, $N = 450$)** by **80 vertices ($-17.8\%$)** to:

$$f(5) \le 370.$$

## Closed-Form Periodic Construction

Start from the 30-vertex Tutte–Coxeter 8-cage $B_{30} = \mathrm{LCF}(30, [-13, -9, 7, -7, 9, 13], 5)$ with equivariant slot labeling at each vertex $u \in \{0, \dots, 29\}$ (slot 0: forward rim $(u, u+1)$; slot 1: backward rim $(u, u-1)$; slot 2: LCF chord $(u, u+s_u)$). Inflate $B_{30}$ with the period-3 pattern `[G15_2, G7_0, G15_0]^10` ($20\,G_{15} + 10\,G_7$):

- $u \equiv 0 \pmod 3$: $G_{15}$ with apex port $P_0$ at slot 2;
- $u \equiv 1 \pmod 3$: $G_7$ with apex port $P_0$ at slot 0;
- $u \equiv 2 \pmod 3$: $G_{15}$ with apex port $P_0$ at slot 0.

This yields a simple, connected, 3-connected ($\kappa = \lambda = 3$) cubic graph on **$N = 20 \times 15 + 10 \times 7 = 370$ vertices** and **$M = 555$ edges**, with explicit fixed-point-free $\mathbb{Z}_5$ cyclic shift automorphism $\sigma(u) = (u + 74) \bmod 370$ ($|\mathrm{Aut}(G_{370})| = 5$).

## Optimality & Formal Verification

1. **Exact Global Optimality on `Tutte8Cage_30`:** Exact symmetry-broken HiGHS binary MILP under the unconditional disjunctive multi-window formulation proves $N \le 369$ is strictly infeasible on $B_{30}$ across $\{G_1, G_3, G_7, G_{15}\}$.
2. **Lean 4.33.1 Kernel Verification (`DeVallibusF5_370.lean`):** Compiles with `EXIT_CODE=0` in `146.85s` (`0` errors, `0` warnings, `0 sorry`, `0 native_decide`), proving `cubic`, `card_edges` ($555$), `connected`, `no_C4`, `no_C8`, `no_C16`, `no_C32`, `no_C4_C8_C16_C32`, `has_C64`, and `aut_ge_5`.
3. **Standalone Python Verification:** Independent quotient proof (`30` blocks, $k_{\mathrm{needed}} = 10$, `162` base cycles, $\min = 33$) + direct $16+16$ meet-in-the-middle $C_{32}$ count confirm `C4 = C8 = C16 = C32 = 0` in `0.99s`.
