# Smooth Riemannian Metric on $S^2$ with No Closed Embedded Magnetic Geodesics of Curvature $1/2$ (arXiv:2611.16960)

**Problem:** [arXiv:2611.16960](https://arxiv.org/abs/2611.16960) (`arxiv-2611.16960`, Daniel Ketover, Nov 2026)  
**Zenodo Preprint:** [10.5281/zenodo.24662782](https://doi.org/10.5281/zenodo.24662782) *(concept DOI: [10.5281/zenodo.24662781](https://doi.org/10.5281/zenodo.24662781))*  
**Interactive Explorer:** [Launch on GitHub Pages](https://devallibus.github.io/math-proofs/visualizations/arxiv-2611.16960-magnetic.html)  
**Formal Lean 4 Proof:** [`lean/arxiv-2611.16960.lean`](../lean/arxiv-2611.16960.lean) (7,678 lines, 459.12 KiB)  
**Upstream PR:** [lefttosolve2/open-math-agents#118255](https://github.com/lefttosolve2/open-math-agents/pull/118255) *(only proof PR; locally kernel-verified)*  
**Author / Credit:** `@devallibus`

[![Capped 3-Cusped Hyperbolic Sphere, Gamma(2) Interleaving, and Clairaut Cusp Winding](../visualizations/arxiv-2611.16960-figure.png)](https://devallibus.github.io/math-proofs/visualizations/arxiv-2611.16960-magnetic.html)

---

## 1. Theorem Statement

Let $S^2 = \{p \in \mathbb{R}^3 : \|p\| = 1\}$. A smooth Riemannian metric on $S^2$ (`IsSphereMetric g`) is represented by a smooth symmetric positive-definite ambient bilinear form field $g : \mathbb{R}^3 \to (\mathbb{R}^3 \to_L \mathbb{R}^3 \to_L \mathbb{R})$. A smooth simple closed unit-speed curve $\gamma : \mathbb{R} \to S^2$ of period $T > 0$ (injective on $[0, T)$) has geodesic curvature of magnitude $c$ (`HasEmbeddedCurve g c`) if its Euler–Lagrange covariant acceleration $a(t) \in T_{\gamma(t)} S^2$ satisfies $g_{\gamma(t)}(a(t), a(t)) = c^2$ for all $t$.

> **Theorem (`arxiv-2611.16960`).** There exists a smooth Riemannian metric $g$ on $S^2$ such that `¬HasEmbeddedCurve g (1 / 2)` — no smooth simple closed curve on $(S^2, g)$ has constant geodesic curvature $|\kappa_g| = 1/2$.

---

## 2. Proof Architecture

The 7,678-line Lean 4 proof builds the entire geometric and modular-curve machinery from scratch on top of Mathlib:

1. **Modular Group $\Gamma(2)$ (`M1`):** Proves $\Gamma(2) = \langle T^2, S T^{-2} S^{-1}, -I \rangle$ with its $6$-element coset decomposition in $\mathrm{SL}(2, \mathbb{Z})$, torsion-freeness modulo $\{\pm I\}$ on $\mathbb{H}$, and the real-axis interleaving theorem (`gamma2_interleaving`) for distinct quadratic-irrational fixed points.
2. **Modular $\lambda$ Covering Map (`M2`, `M2B`):** Constructs $\lambda : \mathbb{H} \to \mathbb{C} \setminus \{0, 1\}$ and its $q$-expansion `lamQ` via Dedekind's $\eta$-function; proves $\Gamma(2)$-invariance, surjectivity, $\Gamma(2)$-injectivity, injectivity of `lamQ` on $B(0, e^{-\pi/2})$, pairwise disjointness of the three cusp neighborhoods around $0, 1, \infty$, and smooth periodic deck-lifting (`lift_periodic_curve_along_lam`).
3. **Smoothly Capped 3-Cusped Hyperbolic Sphere (`M3`, `M3B`):** Constructs an explicit rotationally symmetric smooth cap (`capU`, `capV`, `capPsi`, `capJ`) transitioning from hyperbolic $U(t) = t$ ($t \le 200$) to flat Euclidean ($t \ge 201$), glues it conformally onto all three cusps via stereographic projection and $S^2$ rotations, and extends to a globally smooth positive conformal factor `tildePhi` on $\mathbb{R}^3$.
4. **Conformal Koszul Pullback (`M4B`):** Proves `isSphereMetric_confMetric` and `conformal_pullback_ode`, pulling the ambient Euler–Lagrange covariant acceleration equation on $S^2$ back to the planar conformal magnetic geodesic ODE with constant signed curvature $\kappa = \pm 1/2$.
5. **Cusp-Cap Exclusion (`M4`):**
   - *No pure-cusp closed curve (`cusp_no_periodic_curve`):* Maximum principle on $-\log\|q\|$ forbids any periodic $|\kappa| = 1/2$ curve contained inside $B(0, e^{-\pi})$.
   - *Clairaut winding self-intersection (`cusp_cap_self_intersects`):* Any excursion into a cap $\{\|q\| \le e^{-200}\}$ has a conserved rotational magnetic Clairaut invariant forcing $> 2\pi$ net angular winding between ingoing and outgoing crossings of the collar $4 \le -\log\|q\| \le 25$, hence self-intersects.
6. **Hyperbolic Thick-Part Exclusion (`M5`, `M9`):** Avoiding all three caps, $\gamma$ lifts to a smooth curve in $\mathbb{H}$ solving the constant-curvature $|\kappa| = 1/2$ hyperbolic magnetic geodesic ODE with $z(t + T) = A \cdot z(t)$ ($A \in \Gamma(2)$). Integrating the ODE shows $z$ traces a Euclidean circular arc meeting $\mathbb{R}$ at $60^\circ$ at two distinct quadratic-irrational fixed points of $A$; by `gamma2_interleaving`, a $\Gamma(2)$-translate strictly interleaves the endpoints and forces a self-intersection modulo $\Gamma(2)$ (`hyperbolic_curve_self_intersects`), contradicting injectivity on $[0, T)$.

---

## 3. Verification Summary

- **Lean / Mathlib:** Lean `v4.33.1`, statement `OMA.S_arxiv_2611_16960.main`.
- **Kernel verification (`safe_check.py`):** `ACCEPTED` — `7,678` lines, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **Transparency:** Lean 4 formalization developed by `@devallibus` with AI assistance (Gemini 4 Neon) and independently verified end-to-end by the Lean 4 kernel (formalizing Daniel Ketover's Nov 2026 counterexample, arXiv:2611.16960).
