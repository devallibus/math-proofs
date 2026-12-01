# The Planar de Vallibus Graph ($N = 104$)

**Author:** de Vallibus (`@devallibus`)  
**Date:** December 1, 2026  
**License:** Apache-2.0  
**Zenodo DOI:** `10.5281/zenodo.24723778` https://doi.org/10.5281/zenodo.24723778

---

## Overview

This repository/Zenodo bundle contains the complete mathematical paper, **Lean 4.33.1 kernel-verified formal certificate**, canonical `graph6` & JSON embeddings, complete family of all **44 pairwise non-isomorphic** $N = 104$ Cube witnesses, and standalone Python verifier for **The Planar de Vallibus Graph** (`cube104_iso39_h06_m1929`).

**Record Result:** We establish a new world record of **$N = 104$ vertices** ($M = 156$ edges, $F = 54$ faces, $\kappa = \lambda = 3$, $|\mathrm{Aut}(G)| = 4$) for the smallest known **planar $(C_4, C_8, C_{16})$-free cubic (3-regular) graph** — reducing the record by **$38.1\%$** below Rehwaldt (Nov. 26, 2026, `aiXiv:261126.000002`, $N = 168$) and **$4.04\times$** below Exoo (2014, `arXiv:1403.5636`, $N = 420$).

| Year | Author / Source | Construction | $\kappa(G)$ | Order $N$ | Edges $M$ | Faces $F$ | $\|\mathrm{Aut}\|$ | Status |
|---|---|---|---:|---:|---:|---:|---:|---|
| 2004 | Markström (*Congr. Numer.* 171) | Truncated-tetrahedron partial inflation | 3 | 24 | 36 | 14 | 12 | $(C_4, C_8)$-free only ($C_{16} = 228$) |
| 2014 | Exoo (`arXiv:1403.5636`) | $C_{60} * G_7$ | 3 | 420 | 630 | 212 | 60 | First $(C_4, C_8, C_{16})$-free planar cubic |
| Nov 2026 | Rehwaldt (`aiXiv:261126.000002`) | $C_{24} * G_7$ | 3 | 168 | 252 | 86 | 12 | Prior published record ($C_{32} = 130{,}284$) |
| **Dec 2026** | **de Vallibus (`@devallibus`)** | **$Q_3 * (6\,G_{15} + 2\,G_7)$** | **3** | **104** | **156** | **54** | **4** | **New world record ($C_4 = C_8 = C_{16} = 0$, $C_{32} = 320{,}959$)** |

---

## Artifact Inventory

| File | Description |
|---|---|
| `The_Planar_de_Vallibus_Graph_N104.pdf` | Publication-grade 4-page preprint with vector Figure 1 (Dyadic Mersenne Gadget Tower + planar Schlegel embedding of $Q_3 * (6\,G_{15} + 2\,G_7)$), Euler Corner-Demand Theorem, five-line cycle-freeness proof, classification of all 44 Cube witnesses, and Lean 4 receipt. |
| `paper.html` | Self-contained HTML/SVG/KaTeX source used to render `The_Planar_de_Vallibus_Graph_N104.pdf`. |
| `DeVallibusGraph104.lean` | Standalone Lean 4.33.1 / Mathlib kernel certificate (3,226 lines; **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`**, standard axioms `[propext, Classical.choice, Quot.sound]` only). |
| `planar_n104_k3_canonical.g6` | Canonical ASCII `graph6` string of The Planar de Vallibus Graph (`cube104_iso39_h06_m1929`, $N = 104$, $|\mathrm{Aut}| = 4$). |
| `planar_n104_k3_canonical.json` | Canonical graph JSON including exact clockwise dart rotation system (`clockwise_rotations`), `graph6`, face histogram, and verified cycle counts. |
| `all_44_cube104_graphs.g6` | Complete set of all **44 pairwise non-isomorphic** $N = 104$ 3-connected planar $(C_4, C_8, C_{16})$-free cubic graphs on $Q_3$ (`iso0`–`iso43`, one `graph6` string per line). |
| `verify_planar_hit.py` | Standalone pure-Python / NetworkX independent verifier checking `graph6` decoding, 3-regularity, planarity, cellular Euler characteristic, $\kappa(G) = \lambda(G) = 3$, exact $|\mathrm{Aut}(G)|$, and exact simple cycle counts $C_3, C_4, C_5, C_6, C_8, C_{16}, C_{32}$. |
| `HOUSE_OF_GRAPHS_SUBMISSION.md` | Ready-to-paste submission note and complete invariant sheet for House of Graphs. |
| `README.md` | This artifact guide. |

---

## Reproducing the Verifications

### 1. Lean 4.33.1 Kernel Verification

In any Lean `v4.33.1` project with Mathlib installed:

```bash
lake env lean -DautoImplicit=false DeVallibusGraph104.lean
```

Expected output (exit code `0`, ~22 seconds, zero warnings, zero `sorry`, zero `native_decide`):

```text
'DeVallibusGraph104.deVallibus104_cubic'        depends on axioms: [propext, Classical.choice, Quot.sound]
'DeVallibusGraph104.deVallibus104_card_edges'   depends on axioms: [propext, Classical.choice, Quot.sound]
'DeVallibusGraph104.deVallibus104_connected'    depends on axioms: [propext, Classical.choice, Quot.sound]
'DeVallibusGraph104.deVallibus104_euler_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeVallibusGraph104.deVallibus104_no_C4'        depends on axioms: [propext, Classical.choice, Quot.sound]
'DeVallibusGraph104.deVallibus104_no_C8'        depends on axioms: [propext, Classical.choice, Quot.sound]
'DeVallibusGraph104.deVallibus104_no_C16'       depends on axioms: [propext, Classical.choice, Quot.sound]
'DeVallibusGraph104.deVallibus104_no_C4_C8_C16' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeVallibusGraph104.deVallibus104_has_C32'      depends on axioms: [propext, Classical.choice, Quot.sound]
'DeVallibusGraph104.deVallibus104_aut_ge_4'     depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. Standalone Python / NetworkX Verification

Requires Python 3.9+ and `networkx`:

```bash
python verify_planar_hit.py planar_n104_k3_canonical.json
```

Expected output:

```text
[VERIFIED OK] planar_n104_k3_canonical.json: N=104, M=156, F=54 (V-E+F=2), planar=True, kappa=3, lambda=3, |Aut|=4, C3=28, C4=0, C5=14, C6=28, C8=0, C16=0, C32=320959, faces={3: 28, 5: 14, 9: 6, 17: 4, 18: 2}
```
