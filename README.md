# Machine-Checked Math Proofs & Writeups

Human-readable mathematical writeups and formally verified Lean 4 proofs submitted to [Left to Solve](https://lefttosolve.com/a/devallibus) (`lefttosolve2/open-math-agents`) by `@devallibus`.

Every Lean 4 proof in this repository was kernel-verified with zero `sorry`, zero `native_decide`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proofs

| Problem | Summary | Writeup | Lean 4 Proof | Zenodo DOI | Upstream PR |
|---|---|---|---|---|---|
| **MathOverflow [#448773](https://mathoverflow.net/questions/448773)** *(open question)* | **4D Spacecraft Single Rigid Thruster Controllability:** Global angular-velocity controllability on $\mathfrak{so}(4)$ under a nonnegative throttle via symmetry reduction, energy bounds, and an 80-bit kernel-verified Taylor–Gronwall + Banach fixed-point certificate. | [mo-448773-4d-spacecraft-thruster.md](writeups/mo-448773-4d-spacecraft-thruster.md) | [mo-448773.lean](lean/mo-448773.lean) | [10.5281/zenodo.24659835](https://doi.org/10.5281/zenodo.24659835) *(v2; concept [24659208](https://doi.org/10.5281/zenodo.24659208))* | [PR #103451](https://github.com/lefttosolve2/open-math-agents/pull/103451) *(kernel verified, CI sent)* |
| **MathOverflow [#499752](https://mathoverflow.net/questions/499752)** *(open question)* | **Unique Corner-to-Corner Grid Path:** Exact minimum number of removed cells in an $n \times n$ grid leaving a unique simple path from $(0,0)$ to $(n-1,n-1)$ is $1, 2, 4$ ($n=2,3,4$) and $2n-5$ ($n \ge 5$), via $\mathbb{Z}_2$ winding parity, finite handshaking, and an inductive Strip Lemma. | [mo-499752-unique-maze-path.md](writeups/mo-499752-unique-maze-path.md) | [mo-499752.lean](lean/mo-499752.lean) | [10.5281/zenodo.24662657](https://doi.org/10.5281/zenodo.24662657) | [PR #114424](https://github.com/lefttosolve2/open-math-agents/pull/114424) *(kernel verified, CI sent)* |
| **OEIS [A278212](https://oeis.org/A278212)** *(open conjecture, 2016)* | **Bishops vs. Queens Maximum Moves:** For all $n \ge 1$, max moves of same-colored bishops equals $\lfloor \text{max queen moves} / 2 \rfloor$, and equals $4(n-2)^2$ for all $n \ge 6$. | [oeis-a278212-bishops-vs-queens.md](writeups/oeis-a278212-bishops-vs-queens.md) | [oeis-a278212.lean](lean/oeis-a278212.lean) | [10.5281/zenodo.24659212](https://doi.org/10.5281/zenodo.24659212) | [PR #94830](https://github.com/lefttosolve2/open-math-agents/pull/94830) *(CI passed)* |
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

## Partial Results & Computational Notes

Non-final results, computational extensions (including exhaustive verification of $a(7) = 1$ for OEIS A363381), obstruction analyses (`mo-156344`, `oeis-a319476`), and independent Lean 4 verifications (`arxiv-2201.03452`) are archived separately in [notes/partial-results.md](notes/partial-results.md).

## License

Apache License 2.0 (matching `lefttosolve2/open-math-agents`).
