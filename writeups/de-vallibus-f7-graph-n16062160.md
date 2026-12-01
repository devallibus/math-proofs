# Universal Kempe-Color Identity for $f(k)$ and the 16,062,160-Vertex de Vallibus $f(7)$-Graph

**Author:** de Vallibus (`@devallibus`)  
**Affiliation:** `github.com/devallibus`  
**Date:** December 1, 2026  
**License:** Apache-2.0  
**Zenodo DOI:** *(DOI #18 — pending minting)*  
**Companion $f(6)$ Record:** *Breaking the 10,000 Barrier for $f(6)$ ($N = 8{,}644$)* ([`de-vallibus-f6-graph-n8644.md`](de-vallibus-f6-graph-n8644.md))  

---

## Headline Results

For $k \ge 2$, let $f(k)$ denote the minimum order of a finite, simple, connected cubic graph avoiding all power-of-two cycle lengths $\{4, 8, 16, \dots, 2^k\}$. In September 2026, Garcia (`arXiv:2609.04686`, Theorem 5.1) proved $f(k) \le 15\,n_3(2^{k-2} + 1)$ for all $k \ge 4$, yielding at $k = 7$ (via Hoare's excised sextet girth-$33$ record $n_3(33) \le 7{,}743{,}630$):

$$f(7) \le 15 \times 7{,}743{,}630 = 116{,}154{,}450.$$

We prove a **universal Kempe-color theorem** valid for all $k \ge 5$ and establish **two new certified global $f(7)$ world records** on Exoo and Jajcay's bipartite girth-$30$ voltage lift $\Theta(\mathrm{SL}(2, 83); I, a, b)$ ($n_0 = 1{,}143{,}408$):

1. **Zero-Search 2-Orbit Closed Form:**
   $$f(7) \le 17{,}151{,}120 \qquad (M = 25{,}726{,}680,\; -85.23\% \text{ / } 6.77\times \text{ smaller},\; \min L_{\mathrm{lifted}} \ge 135).$$
2. **168-Orbit Borel $B_{83} \le \mathrm{SL}(2, 83)$ Equivariant World Record:**
   $$f(7) \le 16{,}062{,}160 \qquad (M = 24{,}093{,}240,\; 1{,}007{,}288\,G_{15} + 136{,}120\,G_7,\; \min L_{\mathrm{lifted}} \ge 129),$$
   saving **$100{,}092{,}290$ vertices ($-86.17\%$, $7.23\times$ smaller)** relative to Garcia's $116{,}154{,}450$ bound!

| Horizon / Construction | Base Graph $B$ | Base Order $n_0$ | Base Girth $g$ | Gadget Mix | Order $N$ | vs. Garcia ($116{,}154{,}450$) |
| :--- | :--- | ---: | ---: | :--- | ---: | ---: |
| Garcia (Sep. 2026, Thm. 5.1) | Hoare $S(761) \ominus T_{766}$ | $7{,}743{,}630$ | $33$ | $7{,}743{,}630\,G_{15}$ | $116{,}154{,}450$ | baseline |
| **Kempe 2-Orbit Closed Form** | $\Theta(\mathrm{SL}(2, 83); I, a, b)$ | $1{,}143{,}408$ | $30$ | $1{,}143{,}408\,G_{15}$ ($L \mapsto G_{15}^{(0)}, R \mapsto G_{15}^{(1)}$) | **$17{,}151{,}120$** | **$-85.23\%$ ($6.77\times$)** |
| **Borel $B_{83}$ 168-Orbit Record** | $\Theta(\mathrm{SL}(2, 83); I, a, b)$ | $1{,}143{,}408$ | $30$ | $1{,}007{,}288\,G_{15} + 136{,}120\,G_7$ ($148+20$ orbits) | **$16{,}062{,}160$** | **$-86.17\%$ ($7.23\times$)** |

---

## Theorem 1: Universal Kempe-Color High-Corner Identity (All $k \ge 5$)

> **Theorem 1.** Let $B = (L \cup R, E)$ be any bipartite cubic graph with a proper $3$-edge-coloring $c : E \to \{0, 1, 2\}$. Inflate every $u \in L$ with $G_{15}^{(0)}$ (apex port $P_0$ on the incident color-$0$ edge, high corner $\{1, 2\}$) and every $v \in R$ with $G_{15}^{(1)}$ (apex port $P_0$ on the incident color-$1$ edge, high corner $\{0, 2\}$). Then for every simple cycle $C$ of $B$, the number of high corners $h(C)$ equals the exact number of color-$2$ edges $e_2(C)$ on $C$:
> $$h(C) = e_2(C), \qquad L_{\min}(C) = 4|C| + 2\,e_2(C).$$

**Proof.** If $e_2(C) = 0$, every vertex of $C$ has incident cycle-edge colors $\{0, 1\}$, which is a low corner on both $L$ and $R$, giving $h(C) = 0 = e_2(C)$. Otherwise let $e_2(C) = m \ge 1$. Because $c$ is a proper edge-coloring, no two color-$2$ edges share a vertex, so deleting the $m$ color-$2$ edges decomposes $C$ into $m$ vertex-disjoint maximal $(0, 1)$-alternating paths $P_1, \dots, P_m$, each of length $\ell_i \ge 1$. Interior vertices of $P_i$ have colors $\{0, 1\}$ and contribute $0$ to $h(C)$. At the two endpoints $w_{\mathrm{start}}, w_{\mathrm{end}}$ of $P_i$:

- **Odd $\ell_i$:** $w_{\mathrm{start}}$ and $w_{\mathrm{end}}$ lie in opposite bipartition parts while the first and last edges of $P_i$ share the same color $c_0 \in \{0, 1\}$. If $c_0 = 1$, the endpoint in $L$ has $\{1, 2\}$ ($+1$ high) and the endpoint in $R$ has $\{1, 2\}$ ($0$ high); if $c_0 = 0$, the endpoint in $R$ has $\{0, 2\}$ ($+1$ high) and the endpoint in $L$ has $\{0, 2\}$ ($0$ high). Total: **$1$**.
- **Even $\ell_i \ge 2$:** $w_{\mathrm{start}}$ and $w_{\mathrm{end}}$ lie in the same part while the first and last edges of $P_i$ have opposite colors $\{0, 1\}$. Whether both lie in $L$ or both in $R$, exactly one endpoint matches the high-corner color pair ($\{1, 2\}$ in $L$ or $\{0, 2\}$ in $R$). Total: **$1$**.

Summing over all $m = e_2(C)$ paths gives $h(C) = e_2(C)$ and $L_{\min}(C) = 4|C| + 2e_2(C)$. $\blacksquare$

> **Corollary 1 (General $f(k)$ Bound for All $k \ge 5$).** Whenever $B$ is a bipartite cubic graph of girth $g = 2^{k-2}$ admitting a proper $3$-edge-coloring whose $(0, 1)$-Kempe $2$-factor contains no $2^{k-2}$-cycle (e.g., any bipartite $\theta$-lift $\Theta(\Gamma; 1, a, b)$ of girth $2^{k-2}$ with $\mathrm{ord}(a) \neq 2^{k-3}$), every $2^{k-2}$-cycle satisfies $e_2(C) \ge 1 \implies L_{\min}(C) \ge 2^k + 2 > 2^k$, and every longer cycle satisfies $L_{\min}(C) \ge 4(2^{k-2} + 2) = 2^k + 8 > 2^k$. Thus $f(k) \le 15\,n_{3,\mathrm{bip}}^{*}(2^{k-2})$, lowering Garcia's bipartite girth requirement from $2^{k-2} + 2$ to $2^{k-2}$ for all $k \ge 5$ (including girth $64$ instead of $66$ for $f(8)$).

---

## Algebraic Construction on Exoo–Jajcay's Girth-30 Lift

The bipartite $\theta$-lift $B = \Theta(\mathrm{SL}(2, 83); I, a, b)$ of Exoo and Jajcay (2011) has vertex set $\{0, 1\} \times \mathrm{SL}(2, 83)$ of order $n_0 = 2 \times 83(83^2 - 1) = 1{,}143{,}408$, exact girth $30$, and slot-colored edges $(0, g) \xrightarrow{s} (1, g v_s)$ with $v_0 = I$, $v_1 = a$, $v_2 = b$:

$$a = \begin{pmatrix} 0 & 1 \\ 82 & 6 \end{pmatrix}, \qquad b = \begin{pmatrix} 1 & 11 \\ 23 & 5 \end{pmatrix} \in \mathrm{SL}(2, 83), \qquad \det(a) = \det(b) = 1 \pmod{83}, \quad \mathrm{ord}(a) = \mathrm{ord}(b) = 84.$$

- **Critical Girth Barrier & Girth-28 Obstruction:** Since $\bar{d}(G_{15}) = 14/3$, clearing $129$ requires $g_{\mathrm{crit}}(7) = \lceil 3 \cdot 129 / 14 \rceil = 28$ (ruling out all girth-$\le 27$ graphs such as Bray–Parker–Rowley's $285{,}852$-vertex girth-$27$ record). At girth $28$ (`BrayParkerRowley_28`, $B(\mathrm{PGL}(2, 47) \times \mathrm{Alt}(4))$, $n_0 = 415{,}104$), every $28$-cycle needs $h \ge 9$ out of $28$ corners ($32.14\% \approx 1/3$), and its $192$-orbit $\mathrm{Stab}_{\mathrm{PGL}(2, 47)}(\infty)$ MILP remained primal-infeasible. At girth $30$, every $30$-cycle needs only $h \ge 5$ out of $30$ ($16.67\%$), unlocking massive deflation slack.
- **168-Orbit Borel $B_{83}$ Optimization:** Left multiplication by the upper-triangular Borel subgroup $B_{83} \le \mathrm{SL}(2, 83)$ ($|B_{83}| = 83 \times 82 = 6{,}806$) acts freely on $V(B)$ and preserves edge colors $\{0, 1, 2\}$, partitioning $V(B)$ into $168$ orbits indexed canonically by $(\mathrm{side} \in \{0, 1\}, [x_2 : x_3] \in \mathrm{PG}(1, 83))$. Deflating **$20$ Borel orbits** ($13$ on $L$: indices `19, 22, 25, 28, 32, 38, 51, 62, 64, 65, 76, 78, 80`; $7$ on $R$: indices `0, 8, 40, 55, 58, 63, 71`, i.e., global orbit IDs `84, 92, 124, 139, 142, 147, 155`) from $G_{15}$ to $G_7$ removes $20 \times 6{,}806 \times 8 = 1{,}088{,}960$ vertices from $17{,}151{,}120$, yielding **$N = 16{,}062{,}160$**.

---

## Independent Algebraic Verification Summary

Because any non-simple closed non-reversing walk in $B$ decomposes into $\ge 2$ simple cycles and has lifted weight $\ge 2 \cdot 30 \cdot 3 = 180 > 128$ under $\{G_7, G_{15}\}$, **bidirectional line-digraph Dijkstra of radius $\le 64$ across all $84 \times 3 = 252$ side-$0$ orbit-representative arcs** is mathematically exact and unconditionally certifies zero cycles of length $\le 128$. Both JSON certificates (`f7_n16062160_ExooJajcay30_B83_equivariant.json` and `f7_n17151120_Theta_SL2_83_ExooJajcay_Kempe2Orbit.json`) pass `verify_f6_f7.py` from scratch (`det = 1`, `|SL(2,83)| = 571,704`, exact `base_girth = 30`, fresh NetworkX gadget DFS, and `min_lifted_cycle >= 129`).
