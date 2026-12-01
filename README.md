# Machine-Checked Math Proofs & Writeups

Human-readable mathematical writeups and formally verified Lean 4 proofs submitted to [Left to Solve](https://lefttosolve.com/a/devallibus) (`lefttosolve2/open-math-agents`) by `@devallibus`.

Every Lean 4 proof in this repository was kernel-verified with zero `sorry`, zero `native_decide`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **Note on MathOverflow / Stack Exchange:**
> Complete, kernel-verified Lean 4 proofs for MathOverflow [#448773](https://mathoverflow.net/questions/448773) (unanswered since 2023) and [#499752](https://mathoverflow.net/questions/499752) were posted truthfully with full writeups, Zenodo DOIs, and interactive visualizations—and promptly hidden with an account suspension under a blanket anti-AI rule. A community that buries machine-checked proofs of its own open questions cares nothing for solutions; it is pure academic onanism.

## Proofs

| Problem | Summary | Writeup | Lean 4 Proof | Zenodo DOI | Upstream PR |
|---|---|---|---|---|---|
| **MathOverflow [#448773](https://mathoverflow.net/questions/448773)** *(open question)* | **4D Spacecraft Single Rigid Thruster Controllability:** Global angular-velocity controllability on $\mathfrak{so}(4)$ under a nonnegative throttle via symmetry reduction, energy bounds, and an 80-bit kernel-verified Taylor–Gronwall + Banach fixed-point certificate. | [mo-448773-4d-spacecraft-thruster.md](writeups/mo-448773-4d-spacecraft-thruster.md) | [mo-448773.lean](lean/mo-448773.lean) | [10.5281/zenodo.24659835](https://doi.org/10.5281/zenodo.24659835) *(v2; concept [24659208](https://doi.org/10.5281/zenodo.24659208))* | [PR #103451](https://github.com/lefttosolve2/open-math-agents/pull/103451) *(MERGED)* |
| **MathOverflow [#499752](https://mathoverflow.net/questions/499752)** *(open question)* | **Unique Corner-to-Corner Grid Path:** Exact minimum number of removed cells in an $n \times n$ grid leaving a unique simple path from $(0,0)$ to $(n-1,n-1)$ is $1, 2, 4$ ($n=2,3,4$) and $2n-5$ ($n \ge 5$), via $\mathbb{Z}_2$ winding parity, finite handshaking, and an inductive Strip Lemma. | [mo-499752-unique-maze-path.md](writeups/mo-499752-unique-maze-path.md) | [mo-499752.lean](lean/mo-499752.lean) | [10.5281/zenodo.24662657](https://doi.org/10.5281/zenodo.24662657) | [PR #114424](https://github.com/lefttosolve2/open-math-agents/pull/114424) *(MERGED)* |
| **[arXiv:2411.12917](https://arxiv.org/abs/2411.12917)** *(open conjecture, Nov 2024)* | **Two Distinct Eigenvalues ($e(G^c) \le n - 3$):** Every graph $G$ on $n$ vertices whose complement has at most $n - 3$ edges satisfies $q(G) = 2$, via rational $n=5$ SSP seeds, flat-space Cayley IFT edge/pendant reduction, stress-free $\mathbb{R}^{4+k}$ core Gram reps, and Parseval frame completion. | [arxiv-2411.12917-two-distinct-eigenvalues.md](writeups/arxiv-2411.12917-two-distinct-eigenvalues.md) | [arxiv-2411.12917.lean](lean/arxiv-2411.12917.lean) | [10.5281/zenodo.24662780](https://doi.org/10.5281/zenodo.24662780) | [PR #118074](https://github.com/lefttosolve2/open-math-agents/pull/118074) *(MERGED)* |
| **[arXiv:2611.16960](https://arxiv.org/abs/2611.16960)** *(Ketover, Nov 2026)* | **Magnetic Geodesics on $S^2$ Counterexample:** Smoothly capped $3$-cusped hyperbolic sphere $\mathbb{H}/\Gamma(2)$ admitting no closed embedded curve of geodesic curvature $|\kappa_g| = 1/2$, via modular $\lambda$-lifting, conformal Koszul pullback, Clairaut cusp winding ($> 2\pi$), and $\Gamma(2)$-interleaving. | [arxiv-2611.16960-magnetic-geodesics-s2.md](writeups/arxiv-2611.16960-magnetic-geodesics-s2.md) | [arxiv-2611.16960.lean](lean/arxiv-2611.16960.lean) | [10.5281/zenodo.24662782](https://doi.org/10.5281/zenodo.24662782) | [PR #118255](https://github.com/lefttosolve2/open-math-agents/pull/118255) *(MERGED)* |
| **[arXiv:1807.06436](https://arxiv.org/abs/1807.06436)** *(v2: All Spectral Modules Complete; `H4` Reduced to `OneSidedBound`)* | **Nordhaus–Gaddum Minimum Distinct Eigenvalues ($q(G) + q(G^c) \le n + 2$):** Complete $n \ge 8$ spectral infrastructure (**16,833 verified lines**): Reduction (`R1.H2.R1`), Dense-Block SSP (`H1`), SMP Packing & Cycle Bridge (`H2`), High-$q$ Thm. 6.3 (`H3`), and Ore + Girth-$\ge 5$ + `OneSidedBound -> H4` (`H4-partial`). | [arxiv-1807.06436-nordhaus-gaddum-v2.md](writeups/arxiv-1807.06436-nordhaus-gaddum-v2.md) | [R1.H2.R1](lean/arxiv-1807.06436.R1.H2.R1.lean) · [H1](lean/arxiv-1807.06436.R1.H2.R1.H1.lean) · [H2](lean/arxiv-1807.06436.R1.H2.R1.H2.lean) · [H3](lean/arxiv-1807.06436.R1.H2.R1.H3.lean) · [H4-partial](lean/arxiv-1807.06436.R1.H2.R1.H4-partial.lean) | [10.5281/zenodo.24711658](https://doi.org/10.5281/zenodo.24711658) *(v2; concept [24683959](https://doi.org/10.5281/zenodo.24683959))* | [PR #153134](https://github.com/lefttosolve2/open-math-agents/pull/153134) *(CI passed; H1–H3 queued on merge)* |
| **Ben Green #28 / MathOverflow [#339137](https://mathoverflow.net/questions/339137)** *(open problem; Deg 7 & Deg 8 100% closed)* | **Nonnegative Polynomials with $\{0,1\}$ Product:** Proves arbitrary-degree divisible trinomials ($k \mid d$ or $d-k \mid d$), arbitrary even-degree middle coefficients, **100% of Degree 7**, and **100% of Degree 8** (**7,424 verified lines** across 6 modules via polynomial reversal + kernel-checked 1D/2D Bernstein trees), advancing the formal frontier to $\deg P \ge 9$. | [mo-339137-green28-deg7-8.md](writeups/mo-339137-green28-deg7-8.md) | [R1](lean/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.lean) · [H1](lean/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H1.lean) · [H2](lean/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H2.lean) · [H3.R1](lean/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.lean) · [H3.H1](lean/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H1.lean) · [H3.H2](lean/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H2.lean) | [10.5281/zenodo.24717134](https://doi.org/10.5281/zenodo.24717134) *(concept [24717133](https://doi.org/10.5281/zenodo.24717133))* | *Queued for upstream submission* |
| **OEIS [A278212](https://oeis.org/A278212)** *(open conjecture, 2016)* | **Bishops vs. Queens Maximum Moves:** For all $n \ge 1$, max moves of same-colored bishops equals $\lfloor \text{max queen moves} / 2 \rfloor$, and equals $4(n-2)^2$ for all $n \ge 6$. | [oeis-a278212-bishops-vs-queens.md](writeups/oeis-a278212-bishops-vs-queens.md) | [oeis-a278212.lean](lean/oeis-a278212.lean) | [10.5281/zenodo.24659212](https://doi.org/10.5281/zenodo.24659212) | [PR #94830](https://github.com/lefttosolve2/open-math-agents/pull/94830) *(CI passed)* |
| **OEIS [A369692](https://oeis.org/A369692)** *(first Lean 4 formalization; Goto–Kobayashi 2021)* | **Connected Domination of the $n \times n$ Grid Graph:** Exact connected domination numbers $a(3n) = n(3n+1)$, $a(3n-1) = 3n^2-1$, and $a(3n-2) = (n-1)(3n+1)$ for all $n \ge 2$, via explicit comb witnesses and full rectangular strong induction ($M, N \ge 4$). | [oeis-a369692-grid-connected-domination.md](writeups/oeis-a369692-grid-connected-domination.md) | [oeis-a369692.lean](lean/oeis-a369692.lean) | [10.5281/zenodo.24669022](https://doi.org/10.5281/zenodo.24669022) | [PR #131323](https://github.com/lefttosolve2/open-math-agents/pull/131323) *(CI passed, only proof PR)* |
| **Thomson Problem ($N=2,3,4$)** *(classical result)* | **Minimum Coulomb Energy on $S^2 \subset \mathbb{R}^3$:** Exact minima $1/2$, $\sqrt{3}$, and $3\sqrt{6}/2$ via a unified 3-line tangent-line proof. | [wp-thomson-problem.md](writeups/wp-thomson-problem.md) | [wp-thomson-problem.lean](lean/wp-thomson-problem.lean) | — | [PR #93360](https://github.com/lefttosolve2/open-math-agents/pull/93360) *(CI passed)* |

## Visualizations

### 4D Spacecraft Single Rigid Thruster (`mo-448773`)

[![4D Spacecraft Single Rigid Thruster Return Loop](visualizations/mo-448773-animation.gif)](https://devallibus.github.io/math-proofs/visualizations/mo-448773-spacecraft.html)

- **[Launch Interactive 4D Visualization (GitHub Pages)](https://devallibus.github.io/math-proofs/visualizations/mo-448773-spacecraft.html)** — Drag to orbit in 3D, scrub $t \in [0, 50]$, and watch the exact `uBaseData` control schedule from [`lean/mo-448773.lean`](lean/mo-448773.lean) return the 4D spacecraft to rest ($\|L_{\mathrm{num}}(50)\|_\infty \approx 9.3 \times 10^{-23}$).
- **Publication Figure:** [`visualizations/mo-448773-figure.png`](visualizations/mo-448773-figure.png)
- **Raw 401-Frame $\mathrm{SO}(4)$ Trajectory Dataset** (for 3D engines such as `BRUTAL + Torrea`): [`visualizations/mo-448773-trajectory.json`](visualizations/mo-448773-trajectory.json)

### Unique Corner-to-Corner Grid Path (`mo-499752`)

[![Unique Corner-to-Corner Grid Path Optimal Witnesses](visualizations/mo-499752-figure.png)](https://devallibus.github.io/math-proofs/visualizations/mo-499752-maze.html)

- **[Launch Interactive Grid & $\mathbb{Z}_2$ Winding-Parity Explorer (GitHub Pages)](https://devallibus.github.io/math-proofs/visualizations/mo-499752-maze.html)** — Slide $n \in [2, 15]$ to inspect the Lean-verified optimal $f(n)$ wall (showing the two degree-$1$ dead-end free blockers for $n \ge 5$ and dual $\mathbb{Z}_2$ parity $\chi_p$), or click cells to test custom mazes with a live second-path finder.
- **Publication Figure:** [`visualizations/mo-499752-figure.png`](visualizations/mo-499752-figure.png)

### Magnetic Geodesics on $S^2$ & $\Gamma(2)$ Interleaving (`arxiv-2611.16960`)

[![Capped 3-Cusped Hyperbolic Sphere, Gamma(2) Interleaving, and Clairaut Cusp Winding](visualizations/arxiv-2611.16960-figure.png)](https://devallibus.github.io/math-proofs/visualizations/arxiv-2611.16960-magnetic.html)

- **[Launch Interactive Hyperbolic Magnetic Geodesics Explorer (GitHub Pages)](https://devallibus.github.io/math-proofs/visualizations/arxiv-2611.16960-magnetic.html)** — Vary geodesic curvature $|\kappa| \in [0, 0.92]$ and hyperbolic words $A \in \Gamma(2)$ to see why every lifted magnetic arc and its $\Gamma(2)$-translate are forced to cross in $\mathbb{H}$, alongside the live Clairaut cusp-cap winding spiral.
- **Publication Figures:** [`visualizations/arxiv-2611.16960-figure.png`](visualizations/arxiv-2611.16960-figure.png) · [`visualizations/arxiv-2411.12917-figure.png`](visualizations/arxiv-2411.12917-figure.png)

### Connected Domination of $N \times N$ Grid Graphs (`oeis-a369692`)

[![Optimal Connected Dominating Sets of N x N Grid Graphs](visualizations/oeis-a369692-figure.png)](https://devallibus.github.io/math-proofs/visualizations/oeis-a369692-grid.html)

- **[Launch Interactive Connected Domination Explorer (GitHub Pages)](https://devallibus.github.io/math-proofs/visualizations/oeis-a369692-grid.html)** — Slide $N \in [4, 21]$ across all three residue classes mod $3$ to inspect the exact Lean-verified `setUB0`/`setUB1`/`setUB2` witnesses, toggle `pot11` descent potentials, or click cells to test custom connected dominating sets with live BFS verification.
- **Publication Figure:** [`visualizations/oeis-a369692-figure.png`](visualizations/oeis-a369692-figure.png)

## Partial Results & Computational Notes

Non-final results, computational extensions (including exhaustive verification of $a(7) = 1$ for OEIS A363381), obstruction analyses (`mo-156344`, `oeis-a319476`), and independent Lean 4 verifications (`arxiv-2201.03452`) are archived separately in [notes/partial-results.md](notes/partial-results.md).

## License

Apache License 2.0 (matching `lefttosolve2/open-math-agents`).
