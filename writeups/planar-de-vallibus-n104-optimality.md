# Global Optimality of the Planar de Vallibus Graph Across All 6,323 Planar Cubic Maps up to Order 18, Tower Termination, and the Quantum Squeeze Obstruction

**Author:** de Vallibus (`@devallibus`)  
**Date:** December 1, 2026  
**Zenodo DOI:** [10.5281/zenodo.24725818](https://doi.org/10.5281/zenodo.24725818) (Concept DOI: [10.5281/zenodo.24725816](https://doi.org/10.5281/zenodo.24725816))  
**Companion to:** *The Planar de Vallibus Graph ($N = 104$)* ([10.5281/zenodo.24723953](https://doi.org/10.5281/zenodo.24723953))

---

## Summary of Main Results

1. **Zero-Gap Exact Global Optimality ($n_0 \le 18$ & Classical Polyhedra):**
   Exact lossless spherical map enumeration + exact bitmask polynomial convolution + exact bridge-component factorization proves **no $\{G_1, G_3, G_7, G_{15}\}$ inflation of any of the $6{,}323$ connected simple planar cubic maps on $n_0 \le 18$ vertices** (`1, 1, 2, 6, 25, 129, 805, 5354`), nor of Dodecahedron $C_{20}$, Fullerene $C_{24}$, Markström-24, or $\mathrm{Prism}_{20}$, achieves a planar $(C_4, C_8, C_{16})$-free cubic graph of order $N < 104$ ($20.66\times$ upgrade over our earlier 306-map scan, with zero branch-and-bound node caps).

2. **Termination of the Dyadic Mersenne 3-Portal Gadget Tower ($m \le 47$):**
   Zero $(C_4, C_8, C_{16})$-free $\{G_1, G_3, G_7, G_{15}\}$-built 3-portal gadgets satisfy corner-minimum sum $S \ge 10$ anywhere in $m \in [17, 29]$. Across $m \in [31, 47]$, the unique $S \ge 15$ signature is $G_{45} = \mathrm{Tri}(G_{15}, G_{15}, G_{15})$ ($m = 45$, corner minimums $(7,7,7)$, $S = 21$), which also requires $N \ge 104$ on all $n_0 \le 8$ bases.

3. **4-Portal Edge-Patches ($k \in [12, 36]$) & $\kappa \in \{1, 2\}$ Sweeps:**
   Classification of $30$ planar 4-portal patches ($S_{\mathrm{cyc}} \ge 16$, peaking at $S_{\mathrm{cyc}} = 24$ for $k = 30$) across all $8$ dihedral $D_4$ splice orientations on $1{,}700$ host templates plus $\kappa = 1, 2$ block scans all yield $N \ge 104$.

4. **$>800$-Billion-Move Zero-Drift GPU Search & The Quantum Squeeze Principle:**
   Unconstrained spherical Whitehead-flip basin-hopping (up to $2.63\text{B}$ screened moves/sec, zero GPU-vs-CPU drift across $4{,}608$ audited walker histories) tightens the entire sub-104 Pareto frontier — including **$N = 96$ with $(C_4, C_8, C_{16}) = (0, 0, 2)$** and **$N = 90$ with $(0, 0, 3)$** — and reveals the **Quantum Squeeze Principle**: every champion at $N \in \{92, 94, 98, 100, 102\}$ already eliminates all facial $16$-cycles, yet residual non-facial $C_{16}$ counts quantize into exact multiples of $6$ ($6, 12, 18$).

## Independently Verified Sub-104 Pareto Frontier

All 9 certificates are in [`notes/sub104_pareto_frontier_9champions.g6`](../notes/sub104_pareto_frontier_9champions.g6) and verified by [`notes/verify_pareto_certificates.py`](../notes/verify_pareto_certificates.py):

| Order $N$ | $M$ | $F$ | $\kappa / \lambda$ | $\|\mathrm{Aut}\|$ | Best $(C_4, C_8, C_{16})$ | Exact Face-Degree Multiset |
|---:|---:|---:|:---:|---:|---:|---|
| $80$ | $120$ | $42$ | $3/3$ | $1$ | $(0, 0, 24)$ | $\{3^{22}, 5^{11}, 9^3, 14^2, 16^4\}$ |
| $88$ | $132$ | $46$ | $3/3$ | $4$ | $(0, 0, 6)$ | $\{3^{24}, 5^{12}, 9^4, 16^6\}$ |
| **$90$** | $135$ | $47$ | $3/3$ | $2$ | **$(0, 0, 3)$** | $\{3^{24}, 5^{12}, 9^6, 16^3, 18^2\}$ |
| $92$ | $138$ | $48$ | $3/3$ | $1$ | $(0, 0, 6)$ | $\{3^{25}, 5^{12}, 9^6, 17^3, 18^2\}$ |
| $94$ | $141$ | $49$ | $3/3$ | $1$ | $(0, 0, 12)$ | $\{3^{26}, 5^{12}, 9^6, 17^3, 19^1, 20^1\}$ |
| **$96$** | $144$ | $50$ | $3/3$ | $1$ | **$(0, 0, 2)$** | $\{3^{26}, 5^{13}, 9^5, 16^2, 17^4\}$ |
| $98$ | $147$ | $51$ | $3/3$ | $1$ | $(0, 0, 6)$ | $\{3^{27}, 5^{13}, 9^5, 17^5, 18^1\}$ |
| $100$ | $150$ | $52$ | $3/3$ | $1$ | $(0, 0, 12)$ | $\{3^{28}, 5^{13}, 9^5, 17^3, 18^2, 19^1\}$ |
| $102$ | $153$ | $53$ | $3/3$ | $1$ | $(0, 0, 18)$ | $\{3^{29}, 5^{13}, 9^5, 17^2, 18^1, 19^3\}$ |
| **$104$** | $156$ | $54$ | $3/3$ | $4$ | **$(0, 0, 0)$ [OPTIMAL]** | $\{3^{28}, 5^{14}, 9^6, 17^4, 18^2\}$ |
