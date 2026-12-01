# Lean 4 Kernel Verification of a 78-Vertex Tait-Uncolorable $(C_4, C_8, C_{16})$-Free Cubic Graph

**Author:** de Vallibus (`@devallibus`)  
**Date:** December 1, 2026  
**Zenodo DOI:** [10.5281/zenodo.24727711](https://doi.org/10.5281/zenodo.24727711) (Concept DOI: [10.5281/zenodo.24727710](https://doi.org/10.5281/zenodo.24727710))  
**Lean 4.33.1 Certificate:** [`lean/DeVallibusSnarkDyadic3_N78.lean`](../lean/DeVallibusSnarkDyadic3_N78.lean) (2,859 lines, `EXIT_CODE=0` in `14.05s`, `0 sorry`, `0 native_decide`, standard axioms only)  
**Witness & Verifier:** [`notes/tait_uncolorable_dyadic3_n78.g6`](../notes/tait_uncolorable_dyadic3_n78.g6) · [`notes/verify_hits.py`](../notes/verify_hits.py)

---

## Summary

We provide the first Lean 4.33.1 kernel-verified proof unifying Exoo's optimal $N = 78$ $(C_4, C_8, C_{16})$-free cubic construction (`Petersen * (9 G_7 + G_15)`, $M = 117, \kappa = 3$) with formal **Tait uncolorability** ($\chi'(G) = 4$) via the **3-Edge-Cut Color-Parity Quotient Theorem**: in any proper 3-edge-coloring with colors in $\mathbb{F}_2^2 \setminus \{0\}$, internal edges of every 3-edge-cut block cancel in pairs, forcing the three boundary edges to receive three distinct colors and transferring $\chi'(\text{Petersen}) = 4$ directly to the inflated graph (`deVallibusSnark78_tait_uncolorable`).
