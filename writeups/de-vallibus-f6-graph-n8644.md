# Breaking the 10,000 Barrier for $f(6)$: The 8,644-Vertex de Vallibus $f(6)$-Graph

**Author:** de Vallibus (`@devallibus`)  
**Affiliation:** `github.com/devallibus`  
**Date:** December 1, 2026  
**License:** Apache-2.0  
**Zenodo DOI:** *(DOI #17 — pending minting)*  
**Prior $f(6)$ Record:** *The de Vallibus $f(6)$-Graph ($N = 21{,}520$)* ([10.5281/zenodo.24726973](https://doi.org/10.5281/zenodo.24726973))  
**Companion $f(7)$ Record:** *Universal Kempe-Color Identity & $f(7) \le 16{,}062{,}160$* ([`de-vallibus-f7-graph-n16062160.md`](de-vallibus-f7-graph-n16062160.md))  

---

## World Record Statement

For $k \ge 2$, let $f(k)$ denote the minimum number of vertices in a finite, simple, connected cubic ($3$-regular) graph containing no simple cycle of length $2^m$ for any $2 \le m \le k$ (the finite-horizon Erdős–Gyárfás Conjecture, Erdős Problem #64).

We smash the $10{,}000$-vertex barrier at $k = 6$ (cubic graphs avoiding $\{C_4, C_8, C_{16}, C_{32}, C_{64}\}$), establishing a new global world record:

$$f(6) \le 8{,}644 \qquad (M = 12{,}966,\; \min L_{\mathrm{lifted}} = 65).$$

This slashes **$23{,}996$ vertices ($-73.52\%$, $3.78\times$ smaller)** off the first published upper bound of Garcia (Sep. 2026, `arXiv:2609.04686`, $f(6) \le 15 \cdot n_3(17) = 32{,}640$) and **$12{,}876$ vertices ($-59.83\%$, $2.49\times$ smaller)** off our own prior $A_4$-cover world record ($N = 21{,}520$, DOI `10.5281/zenodo.24726973`).

---

## Full $f(6)$ Progression Table

| Construction / Base Graph $B$ | Base Order $n_0$ | Base Girth $g$ | Bip. | Gadget Mix | Order $N$ | Edges $M$ | vs. Garcia ($32{,}640$) |
| :--- | ---: | ---: | :---: | :--- | ---: | ---: | ---: |
| Garcia (Sep. 2026, `arXiv:2609.04686`) | $2{,}176$ | $17$ | No | $2{,}176\,G_{15}$ | $32{,}640$ | $48{,}960$ | baseline |
| de Vallibus $A_4$-cover (`DOI 24726973`) | $1{,}512$ | $14$ | Yes | $1{,}367\,G_{15} + 145\,G_7$ | $21{,}520$ | $32{,}280$ | $-34.07\%$ ($1.52\times$) |
| Hoare $\mathrm{AGL}(1, 37)$, $a=17$ ($\mathbb{F}_{37}$-equiv.) | $1{,}332$ | $14$ | No | $1{,}332\,G_{15}$ | $19{,}980$ | $29{,}970$ | $-38.79\%$ ($1.63\times$) |
| Exoo (2004) $\mathbb{Z}_2 \times \mathbb{Z}_{48}$ lift (`Exoo_960`) | $960$ | $16$ | Yes | $632\,G_{15} + 326\,G_7 + 2\,G_3$ | $11{,}768$ | $17{,}652$ | $-63.95\%$ ($2.77\times$) |
| Excised $S(31)$ ($k = 14$ edges bypassed) | $592$ | $14$ | No | $573\,G_{15} + 19\,G_7$ | $8{,}728$ | $13{,}092$ | $-73.26\%$ ($3.74\times$) |
| Excised $S(31)$ ($k = 10$ edges bypassed) | $600$ | $14$ | No | $560\,G_{15} + 40\,G_7$ | $8{,}680$ | $13{,}020$ | $-73.41\%$ ($3.76\times$) |
| **Biggs–Hoare sextet $S(31)$ (`BiggsHoare_S31_620`)** | **$620$** | **$15$** | **No** | **$538\,G_{15} + 82\,G_7$** | **$8{,}644$** | **$12{,}966$** | **$-73.52\%$ ($3.78\times$)** |

---

## Why Girth 15 Beats Girth 14 & Surgical Excision Trade-Off

In our dyadic Mersenne $3$-portal gadget tower $\{G_1, G_3, G_7, G_{15}\}$ ($G_3 = K_3$, $G_7 = \mathrm{Tri}(K_3, K_3)$, $G_{15} = \mathrm{Tri}(G_7, G_7)$), every gadget has zero internal power-of-two cycles ($G_7$: $\{3,5,6,7\}$; $G_{15}$: $\{3,5,6,7,9,\dots,15\}$) and contiguous port-to-port simple path intervals:

- **$G_7$ ($7$ vertices):** high corner opposite apex $P_0$ has $[3, 6]$ (step min $4$); two low corners have $[2, 6]$ (step min $3$); mean step $10/3$.
- **$G_{15}$ ($15$ vertices):** high corner opposite apex $P_0$ has $[5, 14]$ (step min $6$); two low corners have $[3, 14]$ (step min $4$); mean step $14/3$.

Under pure $G_{15}$ inflation, a base $\ell$-cycle with $h$ high corners has minimum lifted length $L_{\min}(C) = 4\ell + 2h$ (always even). Clearing $64$ requires $4\ell + 2h \ge 66$:

- **Girth $14$ ($\ell = 14$):** requires $h \ge 5$ out of $14$ corners (**$35.71\% > 1/3$**), exceeding the $33.33\%$ average high-corner supply of a uniform apex orientation. Every dense girth-$14$ cage hits a global deficit.
- **Girth $15$ ($\ell = 15$):** requires only $h \ge 3$ out of $15$ corners (**$20.00\% \ll 1/3$**), creating a massive $+13.33\%$ high-corner surplus! Starting from the $620$-vertex Biggs–Hoare girth-$15$ sextet graph $S(31)$ ($N_{15} = 992$, pure $G_{15}$ order $9{,}300$), we deflate **$82$ vertices from $G_{15}$ to $G_7$** (saving $82 \times 8 = 656$ vertices) to reach **$N = 8{,}644$** ($538\,G_{15} + 82\,G_7$).
- **Surgical Edge-Bypass Excision Law:** Bypassing $k$ pairwise-distant edges in $S(31)$ saves $30k$ raw $G_{15}$ vertices while dropping girth to $14$ ($k=10 \implies n_0=600, N=8{,}680$; $k=14 \implies n_0=592, N=8{,}728$). Beyond $k \ge 25$ (girth $13$, $n_0 \le 570$), the construction becomes infeasible because each bypassed edge creates $\sim 32$ tight $14$-cycles consuming $> 4$ $G_7$-deflations ($4 \times 8 = 32 > 30$). Thus unexcised girth-$15$ $S(31)$ sits at the exact global Pareto optimum.

---

## Complete Girth-14 Obstruction Audit & Garcia's $\mathrm{AGL}(1, p)$ Open Question

We audited every smallest known girth-$14$ cubic graph against Garcia's single-edge counting obstruction (Lemma 5.2 of `arXiv:2609.04686`: $\sum_{v} c_{\min}^{14}(v) > 9\,N_{14}(B)$) and exact HiGHS MILP:

| Base Graph Seed | Order $n_0$ | Bip. | $N_{14}$ | Lemma 5.2 Check ($\sum c_{\min}^{14}$ vs. $9\,N_{14}$) | Verdict |
| :--- | ---: | :---: | ---: | :--- | :--- |
| `ExooKolokolnikov_372` (`arXiv:2611.09000`) | $372$ | Yes | $2{,}304$ | **FAILS** ($21{,}120 > 20{,}736$; max supply $11{,}136 < 11{,}520$) | Globally **UNSAT** |
| `ExooKolokolnikov_380` (`arXiv:2611.09000`) | $380$ | Yes | $2{,}304$ | **FAILS** ($21{,}056 > 20{,}736$; max supply $11{,}200 < 11{,}520$) | Globally **UNSAT** |
| `Exoo_384` (Exoo 2002) | $384$ | Yes | $2{,}832$ | **FAILS** ($26{,}112 > 25{,}488$) | Globally **UNSAT** |
| `ExooKolokolnikov_380_diluted_n384` | $384$ | Yes | $2{,}265$ | Passes ($20{,}294 \le 20{,}385$) | Globally **UNSAT** (HiGHS MILP, $2.3\mathrm{s}$) |
| `ExooKolokolnikov_380_diluted_n386` | $386$ | Yes | $2{,}235$ | Passes ($19{,}940 \le 20{,}115$) | Globally **UNSAT** (HiGHS MILP, $2.5\mathrm{s}$) |
| `Hoare_406_a4` | $406$ | Yes | $1{,}914$ | **FAILS** ($17{,}864 > 17{,}226$) | Globally **UNSAT** |
| `AGL1_23_n506_a5` | $506$ | Yes | $1{,}771$ | **FAILS** ($16{,}192 > 15{,}939$, matching Garcia) | Globally **UNSAT** |
| `Affine_43x14_n602_a8` | $602$ | Yes | $1{,}806$ | Passes ($16{,}168 \le 16{,}254$) | $\mathbb{Z}_{43}$-equivariant MILP **UNSAT** |
| `AGL1_29_n812` ($a = 3, 8$) | $812$ | No | $1{,}624$ | Passes | Every $\mathbb{F}_{29}$-equivariant MILP **UNSAT** |
| `AGL1_31_n930` ($a = 7, 10, 11, 22$) | $930$ | No | $1{,}860$ | Passes | Every $\mathbb{F}_{31}$-equivariant MILP **UNSAT** |
| **`AGL1_37_n1332_a17`** | **$1{,}332$** | **No** | **$1{,}332$** | **Passes with slack** | **FEASIBLE** ($\mathbb{F}_{37}$-equiv., $N = 19{,}980$) |

This settles the translation-equivariant case of Garcia's open $\mathrm{AGL}(1, p)$ question: no $\mathbb{F}_p$-translation-equivariant valid orientation exists for $p = 29$ or $p = 31$, while $p = 37$ ($a = 17$) is feasible with $N = 19{,}980$ ($\min L_{\mathrm{lifted}} = 68$).

---

## Independent Verification Summary

Every witness in the Zenodo DOI #17 bundle (`f6_n8644_BiggsHoare_S31_620_small_lns.json`, `f6_n8644_BiggsHoare_S31_620.g6.gz`, `f6_n8680_S31_excised_g14_n600_lns.json`, `f6_n11768_Exoo_960_rust.json`, and `f6_n19980_AGL1_37_a17_Fp_equivariant.json`) is certified by the standalone zero-shared-code Python/NetworkX verifier `verify_f6_f7.py`:

- **`N = 8,644` (`BiggsHoare_S31_620`):** `M = 12,966`, cubic, connected, `base_n = 620`, `base_girth = 15`, cutoff `k_needed = 21`, `checked_critical_cycles_le_max_forbid = 0`, `min_lifted_cycle = 65`, direct full-graph `C3 = 2316, C4 = 0, C8 = 0`, and exact round-trip edge-set equivalence against `f6_n8644_BiggsHoare_S31_620.g6.gz`.
- **`N = 8,680` (`S31_excised_g14_n600`):** `M = 13,020`, `base_n = 600`, `base_girth = 14`, `k_needed = 21`, `min_lifted_cycle = 65`, `C3 = 2320, C4 = 0, C8 = 0`.
- **`N = 11,768` (`Exoo_960`):** `M = 17,652`, `base_n = 960`, `base_girth = 16`, bipartite, `k_needed = 22`, `min_lifted_cycle = 65`, `C3 = 3182, C4 = 0, C8 = 0`.
- **`N = 19,980` (`AGL1_37_a17`):** `M = 29,970`, `base_n = 1332`, `base_girth = 14`, `k_needed = 16`, `min_lifted_cycle = 68`, `C3 = 5328, C4 = 0, C8 = 0`.
