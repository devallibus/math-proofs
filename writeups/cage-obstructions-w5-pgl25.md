# Exact Structural Obstructions for $(6,7)$ Symplectic-Quadrangle Whole-Cluster Completions and $(3,13)$ $\mathrm{PGL}(2,5)\times\mathbb{Z}_2$ Involution Cayley Graphs

**Author:** de Vallibus (`@devallibus`)  
**Zenodo Preprint & Dataset:** [10.5281/zenodo.24740788](https://doi.org/10.5281/zenodo.24740788) *(concept DOI [10.5281/zenodo.24740787](https://doi.org/10.5281/zenodo.24740787))*  
**Standalone Verifier:** [`notes/cage_obstructions/verify_cage_obstructions.py`](../notes/cage_obstructions/verify_cage_obstructions.py)

> **End-to-End LLM Transparency:** Everything in this deposit—problem exploration, proof arguments, exact MILP/enumeration scripts, verification code, graph6 witnesses, and preprint PDF—was generated end-to-end by LLMs under human direction. Independent mathematical scrutiny is explicitly invited.

## Main Results

1. **Theorem 1 — Exact $N = 288$ Floor for Whole-Cluster $Q(4,5)\setminus Q^+(3,5)$ Completions:**  
   Let $B_0 = \mathrm{Levi}(Q(4,5))\setminus Q^+(3,5)$ be the 264-vertex, 720-edge girth-8 bipartite core dual to $\mathrm{Levi}(W(5))$ minus a $6\times 6$ dual grid (`144` degree-5 lines in `36` distance-6 $K_4$-clusters $C_{r,c}$ + `120` degree-6 points). Any two clusters $C_{r_1,c_1}, C_{r_2,c_2}$ have pairs at distance 2 in $B_0$ if and only if they are non-collinear ($r_1 \neq r_2$ and $c_1 \neq c_2$), in which case there are exactly 4 such pairs. Combining the resulting collinearity/straight-path decomposition of $H_{\mathrm{aux}}$ with **193 exact binary HiGHS MILPs** (`1` global maximum $m \le 16$, `12` full-line MILPs $m \le 15 < 16$ closing $h=3$ via the vertex-disjoint path bound $u \ge 32 > 20$, and `180` exhaustive 2-hub MILPs $m \le 14 < 15$), we prove that **every 6-regular girth-7 whole-cluster completion of $B_0$ has order $N \ge 288$**, attained with equality by Stubbe's November 2026 $(6,7)$-record $N = 288$.
2. **Theorem 2 — Exact Girth-12 Ceiling on $\mathrm{PGL}(2,5)\times\mathbb{Z}_2$ ($N = 240$):**  
   Every cubic involution Cayley graph on $\mathrm{PGL}(2,5)\times\mathbb{Z}_2 \cong S_5\times\mathbb{Z}_2$ has girth at most 12 (by pigeonhole on the $\mathbb{Z}_2$-coordinate + $\max_{g\in S_5}\mathrm{ord}(g) = 6$, and exhaustively verified across all $\binom{51}{3} = 20{,}825$ involution triples). Equality is attained by [`nearmiss_lift_k3_g13_n240_pen15.g6`](../notes/cage_obstructions/nearmiss_lift_k3_g13_n240_pen15.g6) ($N=240$, $k=3$, girth $12$, $C_{12}=300$).
3. **Verified Near-Misses & Local Obstructions:**
   - Exact Radius-0 UNSAT proofs on two distinct $(6,7)$ $N=287, C_6=4$ graphs ([`nearmiss_k6_g7_n287_pen4.g6`](../notes/cage_obstructions/nearmiss_k6_g7_n287_pen4.g6), [`nearmiss_frozen_k6_g7_n287_pen4.g6`](../notes/cage_obstructions/nearmiss_frozen_k6_g7_n287_pen4.g6)).
   - Open constructive lead for $(4,9) < 270$: [`nearmiss_lift_k4_g9_n252_pen8.g6`](../notes/cage_obstructions/nearmiss_lift_k4_g9_n252_pen8.g6) ($N = 252$, 18 vertices below the 2026 record $N=270$, exact girth 8, $C_8 = 126$ forming a single $\mathbb{Z}_7\rtimes_2\mathbb{Z}_{18}$ orbit).

## Reproducibility

```bash
python notes/cage_obstructions/verify_cage_obstructions.py
```

Requires only `numpy`, `scipy`, and `networkx`. Reconstructs $B_0$ algebraically over $\mathbb{F}_5$, verifies all 193 HiGHS MILPs, all 20,825 involution triples, all four `.g6` certificates, and both Radius-0 UNSAT proofs.
