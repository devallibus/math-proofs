# The de Vallibus $f(6)$-Graph ($N = 21{,}520$)

**Author:** de Vallibus (`@devallibus`)  
**Date:** December 1, 2026  
**Zenodo DOI:** [10.5281/zenodo.24726973](https://doi.org/10.5281/zenodo.24726973) (Concept DOI: [10.5281/zenodo.24726972](https://doi.org/10.5281/zenodo.24726972))  
**Companion $f(5)$ Record:** *The de Vallibus $f(5)$-Graph ($N = 370$)* ([10.5281/zenodo.24726839](https://doi.org/10.5281/zenodo.24726839))  
**Standalone Verifier:** [`notes/verify_f5_hit.py`](../notes/verify_f5_hit.py) (full $N = 21{,}520$ JSON certificate archived on Zenodo)

---

## World Record Statement

We establish a new global upper bound for the Erdős–Gyárfás Conjecture (1995) at $k = 6$ (cubic graphs avoiding $\{C_4, C_8, C_{16}, C_{32}, C_{64}\}$), slashing **11,120 vertices ($-34.1\%$)** off the first explicit bound of **Garcia (Sep 2026, `arXiv:2609.04686`, $f(6) \le 15 \cdot n_3(17) = 32{,}640$)**:

$$f(6) \le 21{,}520.$$

## Key Ideas: Bipartite Girth-14 Threshold & Non-Abelian $A_4$ Voltage Lifting

1. **Mean-Step Phase Transition at Girth 14:** Because $G_{15}$ has corner minimums $(5, 3, 3)$, its mean step per base vertex is $\bar{d}(G_{15}) = 1 + \frac{11}{3} = \frac{14}{3} \approx 4.667$. Already at girth $14$, $14 \times \frac{14}{3} = 65.333 > 65$ — and a *bipartite* girth-14 base eliminates all odd cycles ($C_{15}, C_{17}, C_{19}, C_{21}$).
2. **Breaking the Abelian Commutator Obstruction via $A_4$:** Every abelian $\mathbb{Z}_m$ cover of the 126-vertex Tutte 12-cage ($m \le 12$) remains trapped at girth 12 by homologically trivial commutator 12-cycles. Lifting over the non-abelian alternating group $A_4$ ($|A_4| = 12$) annihilates all 1,512 twelve-cycles, yielding a 3-connected bipartite cubic base of order $n_0 = 126 \times 12 = 1{,}512$ and exact girth $14$.
3. **Mixed Dyadic Inflation:** Placing **$1{,}367$ copies of $G_{15}$** and **$145$ copies of $G_7$** yields $N = 1{,}367 \times 15 + 145 \times 7 = \mathbf{21{,}520}$ ($M = 32{,}280, \kappa = \lambda = 3$).

## Non-Abelian Voltage Cover Comparison Table

| Construction / Base | Girth $g$ | Bipartite | Base $n_0$ | Gadget Mix | Order $N$ | vs. Garcia (`32,640`) |
|---|---:|:---:|---:|---|---:|---:|
| Garcia (Sep 2026) | 17 | No | 2,176 | $2{,}176\,G_{15}$ | 32,640 | baseline |
| Cayley $\mathrm{PSL}(2,17)$ | 15 | No | 2,448 | $1{,}843\,G_{15} + 605\,G_7$ | 31,880 | $-760$ ($-2.3\%$) |
| $\mathrm{Tutte}_{12} \times_{\mathrm{AGL}(1,5)}$ | 14 | Yes | 2,520 | $1{,}652\,G_{15} + 868\,G_7$ | 30,856 | $-1{,}784$ ($-5.5\%$) |
| $\mathrm{Tutte}_{12} \times_{D_8}$ | 14 | Yes | 2,016 | $1{,}556\,G_{15} + 460\,G_7$ | 26,560 | $-6{,}080$ ($-18.6\%$) |
| $\mathrm{Tutte}_{12} \times_{D_7}$ | 14 | Yes | 1,764 | $1{,}499\,G_{15} + 265\,G_7$ | 24,340 | $-8{,}300$ ($-25.4\%$) |
| **de Vallibus $f(6)$-Graph ($\mathrm{Tutte}_{12} \times_{A_4}$)** | **14** | **Yes** | **1,512** | **$1{,}367\,G_{15} + 145\,G_7$** | **21,520** | **$-11{,}120$ ($-34.1\%$)** |

## Independent Verification Receipt

Independently verified by `verify_f5_hit.py` in `146.48s`: `N = 21,520, M = 32,280, cubic = True, connected = True, kappa = lambda = 3`, exact 3-edge-cut quotient proof across all `1,512` blocks and all `75,324` base cycles up to cutoff $k_{\mathrm{needed}} = 21$ (`min_lifted_cycle = 65`), certifying $C_4 = C_8 = C_{16} = C_{32} = C_{64} = 0$.
