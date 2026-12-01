# The 66-Vertex Strict de Vallibus Snark

**Author:** de Vallibus (`@devallibus`)  
**Date:** December 1, 2026  
**Zenodo DOI:** [10.5281/zenodo.24727687](https://doi.org/10.5281/zenodo.24727687) (Concept DOI: [10.5281/zenodo.24727686](https://doi.org/10.5281/zenodo.24727686))  
**Witness & Verifier:** [`notes/strict_snark_c4_c8_free_n66.g6`](../notes/strict_snark_c4_c8_free_n66.g6) · [`notes/verify_hits.py`](../notes/verify_hits.py)

---

## Summary

We construct a 66-vertex **strict snark** (cyclically 4-edge-connected non-3-edge-colorable cubic graph: $N = 66, M = 99$, girth $5$, $\kappa = 3$, $\kappa_c \ge 4$, $\chi'(G) = 4$) containing no simple cycle of length $4$ or $8$ ($C_3 = C_4 = C_8 = 0$). Whereas every classical strict snark family (Petersen $C_8 = 15$, Blanuša $C_8 = 12$, Isaacs' Flower snarks $J_{2k+1}$ with $C_8 = 3(2k+1) \ge 15$) contains $8$-cycles, and Kochol's girth-7 superposition snarks (*JCTB* 67, 1996) require $N \ge 118$, this witness sits $44.1\%$ below the girth-7 threshold (accompanied by a 42-vertex strict snark with $C_8 = 1$). Independently verified in Python/NetworkX in `2.66s`.
