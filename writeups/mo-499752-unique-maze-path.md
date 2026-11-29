# Minimum Number of Blocks to Remove in an $n \times n$ Grid for a Unique Corner-to-Corner Path (MathOverflow #499752)

**Problem:** [MathOverflow #499752](https://mathoverflow.net/questions/499752) (`mo-499752`)  
**Zenodo Preprint:** [10.5281/zenodo.24662657](https://doi.org/10.5281/zenodo.24662657) *(concept DOI: [10.5281/zenodo.24662656](https://doi.org/10.5281/zenodo.24662656))*  
**Interactive Grid Explorer:** [Launch on GitHub Pages](https://devallibus.github.io/math-proofs/visualizations/mo-499752-maze.html)  
**Formal Lean 4 Proof:** [`lean/mo-499752.lean`](../lean/mo-499752.lean) (3,388 lines, 171.19 KiB)  
**Upstream PR:** [lefttosolve2/open-math-agents#114424](https://github.com/lefttosolve2/open-math-agents/pull/114424) *(only proof PR; locally kernel-verified)*  
**Author / Credit:** `@devallibus`

[![Optimal Unique-Path Grid Constructions](../visualizations/mo-499752-figure.png)](https://devallibus.github.io/math-proofs/visualizations/mo-499752-maze.html)

---

## 1. Theorem Statement

Let $G_n = P_n \square P_n$ be the $n \times n$ four-neighbor grid graph on $\{0, \dots, n-1\}^2$, with corner vertices $s = (0, 0)$ and $t = (n - 1, n - 1)$. A subset of removed cells $S \subseteq \{0, \dots, n-1\}^2 \setminus \{s, t\}$ satisfies `UniquePath n S s t` if there is **exactly one** simple (self-avoiding) path in $G_n \setminus S$ from $s$ to $t$ (paths may move in all four cardinal directions, not only monotone up/right).

Define
$$f(n) = \begin{cases} 1 & n = 2, \\ 2 & n = 3, \\ 4 & n = 4, \\ 2n - 5 & n \ge 5. \end{cases}$$

> **Theorem (`mo-499752`).** For every integer $n \ge 2$, the minimum cardinality $|S|$ of a subset $S \subseteq \{0, \dots, n-1\}^2 \setminus \{s, t\}$ yielding a unique simple $s$–$t$ path in $G_n \setminus S$ is **exactly $f(n)$**.

---

## 2. Proof Architecture

The Lean 4 proof (`3,388` lines, zero `sorry`, zero `native_decide`, only standard axioms `propext`, `Classical.choice`, `Quot.sound`) splits cleanly into three self-contained parts:

### Part 1: $\mathbb{Z}_2$ Winding Parity & Finite Handshaking (`Mo499752Part2.primal_to_cut_only`, $n \ge 4$)

Let $p$ be the unique simple $s$–$t$ path in $G_n \setminus S$. On the dual grid corners $\{0, \dots, n\}^2$, define the $\mathbb{Z}_2$ winding parity $\chi_p(r, c) \in \{\mathrm{false}, \mathrm{true}\}$ by XORing all horizontal crossings of $p$ strictly above $(r, c)$ with the left-boundary indicator $\mathbf{1}[c = 0 \land r > 0]$.

1. **Boundary & Cell Constancy:** $\chi_p$ is identically $\mathrm{false}$ on the upper-right border $U_0$, identically $\mathrm{true}$ on the lower-left border $L_0$, flips across an interior dual edge if and only if its dual primal edge belongs to $p$, and is **constant across all four corners of every cell not visited by $p$**—in particular every removed cell $q \in S$.
2. **8-Connected Border Components:** This partitions $S$ into disjoint upper-right and lower-left subsets, from which we extract the 8-connected components $K_U$ (touching $U_0$) and $K_L$ (touching $L_0$), satisfying $|K_U| + |K_L| \le |S|$.
3. **Bridge Splitting & Handshaking:** Along every interior column cut $1 \le c \le n - 1$ and every interior row cut $1 \le r \le n - 1$, a discrete Intermediate Value Theorem produces a $\chi_p$-flip whose primal edge $e_0 \in p$ is an $s$–$t$ bridge in $G_n \setminus S$. Letting $A$ be the $s$-component of $(G_n \setminus S) \setminus \{e_0\}$, the dual boundary graph $\partial A$ has all-even degrees, and the left corner edge $\{(0,0), (1,0)\}$ together with $e_0^* = \{w_U, w_L\}$ are the unique $\chi_p$-crossing boundary edges. Applying the finite handshaking lemma (`even_graph_two_odd_reaches`) proves $w_U \in U_0 \cup \square(K_U)$ and $w_L \in L_0 \cup \square(K_L)$, establishing the purely combinatorial cut-coverage instance `CutOnlyInst n KU KL`.

### Part 2: Border-Reach Decomposition & Strip Lemma (`Mo499752Part1.cut_only_theorem`, $n \ge 4$)

Splitting $K_U = K_{\mathrm{top}} \sqcup K_{\mathrm{right}}$ and $K_L = K_{\mathrm{bot}} \sqcup K_{\mathrm{left}}$ by reachability from the four borders with border extents $a \le |K_{\mathrm{left}}|$, $b \le |K_{\mathrm{right}}|$, $t \le |K_{\mathrm{top}}|$, $d \le |K_{\mathrm{bot}}|$:

- Either $(a + b) + (t + d) \ge 2n - 2$ (already stronger than $f(n)$), or one orientation leaves $M \ge 1$ consecutive interior cuts uncovered by the side components.
- On the resulting $R \times M$ strip ($R \ge 4$, $M \ge 1$), the inductive **Strip Lemma** (`strip_lemma`) proves
  $$|K_{\mathrm{top}}| + |K_{\mathrm{bot}}| \ge \psi(R, M) := \begin{cases} R - 1 & M \le 2, \\ R & M = 3, \\ R + M - 4 & M \ge 4. \end{cases}$$
  - **Base $R = 4$:** Combines `strip_r4_ge3` ($\ge 3$), `strip_r4_m3` ($\ge 4$ at $M = 3$), and `strip_r4_ge_M` ($\ge M$ by strong induction on $M$, splitting at an empty column or tracing the first 8-step reaching row $0$ or $3$ across adjacent weight-$1$ columns).
  - **Inductive step $R \ge 5 \to R - 1$:** Deletes row $R - 1$ from $K_{\mathrm{bot}}$ (clamping row $R - 2 \to R - 3$ in $K_{\mathrm{top}}$) whenever $K_{\mathrm{bot}} \ne \emptyset$, or deletes row $0$ from $K_{\mathrm{top}}$ and shifts rows down when $K_{\mathrm{bot}} = \emptyset$.
- Adding back $a + b$ (or $t + d$ after coordinate transposition) yields $|S| \ge |K_U| + |K_L| \ge 4$ for $n = 4$ and $|S| \ge 2n - 5$ for all $n \ge 5$.

### Part 3: Small Cases & Matching Upper Bound (`Mo499752Part3`, $n \ge 2$)

- For $n = 2$ and $n = 3$, explicit monotone simple paths establish $|S| \ge 1$ and $|S| \ge 2$.
- For every $n \ge 2$, an explicit removed-cell set $S_n$ of cardinality $f(n)$ ($1, 2, 4$, and $2n - 5$ for $n \ge 5$) forces the unique top-right boundary path (`trWalk`), verified via degree-$1$ leaf elimination (`walk_avoids_deg1`) and complement-exit analysis (`walk_avoids_ocean`).

---

## 3. Verification Summary

- **Lean / Mathlib:** Lean `v4.33.1`, `lefttosolve2/open-math-agents` statement `OMA.S_mo_499752.main`.
- **Static lint (`tools/lint.py`):** Passed (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- **Kernel verification (`safe_check.py`):** `ACCEPTED` with standard axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **Transparency:** Mathematical proof construction and Lean 4 formalization developed by `@devallibus` with AI assistance (Gemini 4 Carbon) and independently verified end-to-end by the Lean 4 kernel.
