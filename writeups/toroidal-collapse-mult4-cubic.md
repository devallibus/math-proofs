# Cubic Graphs Avoiding Small Multiples of 4: Spherical $N = 168$, Toroidal Collapse to $N = 82$, and Lean 4 Suite

**Author:** de Vallibus (`@devallibus`)  
**Date:** December 1, 2026  
**Zenodo DOI:** [10.5281/zenodo.24727794](https://doi.org/10.5281/zenodo.24727794) (Concept DOI: [10.5281/zenodo.24727793](https://doi.org/10.5281/zenodo.24727793))  
**Lean 4.33.1 Certificates (7,349 lines total, 0 `sorry`, standard axioms only):**
- [`lean/DeVallibusToroidalMult4_16_N82.lean`](../lean/DeVallibusToroidalMult4_16_N82.lean) (1,999 lines, `17.39s`, `euler_torus: 82 - 123 + 41 = 0`)
- [`lean/DeVallibusPlanarMult4_16_N168.lean`](../lean/DeVallibusPlanarMult4_16_N168.lean) (3,023 lines, `44.59s`, `euler_sphere: 168 - 252 + 86 = 2`)
- [`lean/DeVallibusCubicMult4_20_N148.lean`](../lean/DeVallibusCubicMult4_20_N148.lean) (2,327 lines, `33.31s`, McGee 7-cage quotient)

---

## Summary

1. **Spherical Euler Tightness at $N = 168$:** Because $G_{15}$ contains internal $C_{12}$ cycles, planar $\{4, 8, 12, 16\}$-free recursive triangle blocks terminate at $G_7$, forcing $17(B/2 + 2) \le 10B \implies B \ge 24 \implies N = 168$ (`C24 * 24 G_7`, formally certified in Lean 4.33.1).
2. **51.2% Genus-1 Toroidal Collapse (`168 → 82`):** Inflating the toroidal Heawood graph as `Heawood * (4 G_3 + 10 G_7)` yields the 82-vertex **Toroidal de Vallibus Map** ($E = 123, F = 41, \chi = 0$, formally certified in Lean 4.33.1).
3. **General Multiples-of-4 Ladder & Dyadic-4 Surface Barrier:** Exhibits `N = 148` (`{4,8,12,16,20}`-free, Lean-verified) and `N = 206` (`{4..24}`-free), plus proves $2.5 V_Q \le -33 \chi \implies g \ge 2$ for face-simple $G_{15}$ maps avoiding $\{4,8,16,32\}$.
