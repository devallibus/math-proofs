# Global Angular-Velocity Controllability of a 4D Spacecraft with a Single Rigid Nonnegative Thruster (MathOverflow #448773)

**Problem:** [MathOverflow #448773](https://mathoverflow.net/questions/448773) (`mo-448773`)  
**Zenodo Preprint (v2):** [10.5281/zenodo.24659835](https://doi.org/10.5281/zenodo.24659835) *(concept DOI: [10.5281/zenodo.24659208](https://doi.org/10.5281/zenodo.24659208))*  
**Interactive 4D Rendering:** [Launch on GitHub Pages](https://devallibus.github.io/math-proofs/visualizations/mo-448773-spacecraft.html) · [Trajectory JSON](../visualizations/mo-448773-trajectory.json)  
**Formal Lean 4 Proof:** [`lean/mo-448773.lean`](../lean/mo-448773.lean) (5,483 lines, 398.64 KiB)  
**Upstream PR:** [lefttosolve2/open-math-agents#103451](https://github.com/lefttosolve2/open-math-agents/pull/103451)  
**Author / Credit:** `@devallibus`

![4D Spacecraft Return Loop Animation](../visualizations/mo-448773-animation.gif)

---

## 1. Theorem Statement

Consider a four-dimensional rigid body with positive-definite symmetric mass/inertia tensor $M \in \mathbb{R}^{4 \times 4}$ and skew-symmetric body-frame angular velocity $\Omega(t) \in \mathfrak{so}(4)$ ($\Omega^\top = -\Omega$). Define the angular momentum matrix

$$L(t) = \mathrm{momentum}(M, \Omega(t)) = M \Omega(t) + \Omega(t) M \in \mathfrak{so}(4).$$

A **single fixed rigid thruster** applies force vector $f \in \mathbb{R}^4$ at lever arm $r \in \mathbb{R}^4$, generating the rank-$2$ skew-symmetric torque matrix

$$T = f r^\top - r f^\top \in \mathfrak{so}(4).$$

Because a rocket thruster can only push in one direction, its scalar throttle $u : [0, D] \to \mathbb{R}$ must be **nonnegative** ($u(t) \ge 0$) and integrable. The forced 4D Euler equation in integral form is

$$L(t) = L(0) + \int_0^t \Bigl(u(s)\, T - \bigl[\Omega(s), L(s)\bigr]\Bigr)\,ds, \qquad t \in [0, D],$$

where $[\Omega, L] = \Omega L - L \Omega$.

> **Theorem (`mo-448773`).** There exist a positive-definite inertia matrix $M \in \mathbb{R}^{4 \times 4}$ and vectors $f, r \in \mathbb{R}^4$ such that the forced 4D Euler system with nonnegative scalar throttle $u(t) \ge 0$ is **globally controllable** on $\mathfrak{so}(4)$: for *every* pair of skew-symmetric matrices $\Omega_0, \Omega_1 \in \mathfrak{so}(4)$, there exist $D > 0$, an integrable throttle $u(t) \ge 0$, and a continuous trajectory $\Omega : [0, D] \to \mathfrak{so}(4)$ steering $\Omega(0) = \Omega_0$ to $\Omega(D) = \Omega_1$.

In 3D, global attitude/angular-velocity controllability with a single *unidirectional* thruster is classical (via quadratic drift + Jurdjevic–Quinn / recurrence on compact energy shells). In 4D, $\dim \mathfrak{so}(4) = 6$, a single rigid thruster produces a **simple (rank-2)** bivector $T = f \wedge r$ rather than a generic skew matrix, and the throttle cannot be reversed ($u \ge 0$), making global controllability nontrivial.

---

## 2. Proof Architecture

The Lean 4 proof is completely self-contained (zero `sorry`, zero `native_decide`, only standard axioms `propext`, `Classical.choice`, `Quot.sound`) and combines four clean layers:

1. **Explicit Witness & Coordinates on $\mathfrak{so}(4) \cong \mathbb{R}^6$.**
2. **Exact Symmetry Reduction** from global controllability ($\Omega_0 \to \Omega_1$) to reaching an $\ell_\infty$-ball around $0$ starting from $0$.
3. **Global ODE Existence & Uniqueness** for piecewise-constant controls via an a priori kinetic-energy bound.
4. **Computer-Assisted Preconditioned Taylor–Gronwall Certificate + Banach Fixed-Point Theorem** verified directly inside the Lean 4 kernel (`by decide` on 80-bit pure-`Int` bounds).

---

## 3. Explicit Spacecraft & Forced Euler Equations in $\mathbb{R}^6$

We choose the strictly positive-definite diagonal inertia matrix and thruster vectors

$$M_0 = \mathrm{diag}\!\left(1,\; \frac{1}{2},\; \frac{1}{5},\; \frac{1}{20}\right), \qquad f_0 = \left(1,\; \frac{1}{4},\; -\frac{1}{20},\; 0\right), \qquad r_0 = \left(0,\; -\frac{1}{5},\; \frac{2}{5},\; 1\right).$$

Identifying any skew-symmetric matrix $L \in \mathfrak{so}(4)$ with its 6 upper-triangular coordinates $x = (L_{01}, L_{02}, L_{03}, L_{12}, L_{13}, L_{23}) \in \mathbb{R}^6$, the map $\Omega \mapsto L = M_0 \Omega + \Omega M_0$ is diagonal in coordinates:

$$L_{ij} = (m_i + m_j)\,\Omega_{ij}, \qquad \Omega_{ij} = \frac{L_{ij}}{m_i + m_j}.$$

The simple torque $T_0 = f_0 r_0^\top - r_0 f_0^\top$ corresponds to

$$T_{\mathrm{vec}} = \left(-\frac{1}{5},\; \frac{2}{5},\; 1,\; \frac{9}{100},\; \frac{1}{4},\; -\frac{1}{20}\right) \in \mathbb{R}^6, \qquad \|T_{\mathrm{vec}}\|_\infty = 1.$$

In momentum coordinates $x(t) \in \mathbb{R}^6$, the forced 4D Euler ODE becomes the quadratic system

$$\dot{x}(t) = F(x(t)) + u(t)\, T_{\mathrm{vec}}, \qquad F(x) = B(x, x),$$

where $B : \mathbb{R}^6 \times \mathbb{R}^6 \to \mathbb{R}^6$ is the explicit bilinear map (with common denominator $462$):

$$\begin{aligned}
B(a,b)_0 &= -\frac{275}{462} a_1 b_3 - \frac{400}{462} a_2 b_4, & B(a,b)_1 &= \frac{352}{462} a_0 b_3 - \frac{1408}{462} a_2 b_5, \\
B(a,b)_2 &= \frac{532}{462} a_0 b_4 + \frac{1463}{462} a_1 b_5, & B(a,b)_3 &= -\frac{77}{462} a_0 b_1 - \frac{1008}{462} a_4 b_5, \\
B(a,b)_4 &= -\frac{132}{462} a_0 b_2 + \frac{1188}{462} a_3 b_5, & B(a,b)_5 &= -\frac{55}{462} a_1 b_2 - \frac{180}{462} a_3 b_4.
\end{aligned}$$

Two immediate algebraic properties follow directly by polynomial identity (`ring`):
- **Casimir / $\ell_2$-momentum conservation under drift:** $\langle x, F(x) \rangle = \sum_{k=0}^5 x_k F(x)_k = 0$.
- **Quadratic bound:** $\|B(a, b)\|_\infty \le \frac{9}{2}\|a\|_\infty \|b\|_\infty$, and hence $\|F(x) - F(y)\|_\infty \le 9 \cdot \tfrac{1}{2}\|x+y\|_\infty \|x-y\|_\infty$.

---

## 4. Symmetry Reduction: Local Ball Around $0$ Implies Global Controllability

Write $\Omega_0 \leadsto \Omega_1$ for `CanReach M0 T0 Ω₀ Ω₁`. The forced Euler equation enjoys four exact symmetries that preserve **nonnegativity** of the throttle $u(t) \ge 0$:

1. **Identity (`canReach_zero_zero`):** $0 \leadsto 0$ with $D = 1$, $u \equiv 0$, $\Omega \equiv 0$.
2. **Concatenation (`canReach_trans`):** If $\Omega_0 \leadsto \Omega_1$ and $\Omega_1 \leadsto \Omega_2$, concatenating durations, throttles, and trajectories gives $\Omega_0 \leadsto \Omega_2$.
3. **Time-Reversal + Sign Flip (`canReach_neg_rev`):** If $\Omega(t)$ solves $\dot{L} = u(t) T_0 - [\Omega, L]$ on $[0, D]$ from $\Omega_0$ to $\Omega_1$, then $\widetilde{\Omega}(t) := -\Omega(D - t)$ with $\widetilde{u}(t) := u(D - t) \ge 0$ satisfies
   $$\frac{d}{dt}\bigl(-L(D-t)\bigr) = \dot{L}(D-t) = u(D-t) T_0 - \bigl[\Omega(D-t), L(D-t)\bigr] = \widetilde{u}(t) T_0 - \bigl[\widetilde{\Omega}(t), \widetilde{L}(t)\bigr],$$
   because $[-\Omega, -L] = [\Omega, L]$! Thus
   $$\Omega_0 \leadsto \Omega_1 \implies -\Omega_1 \leadsto -\Omega_0.$$
4. **Homogeneous Scaling (`canReach_smul`):** For any $\lambda > 0$, rescaling amplitude by $\lambda$, time by $1/\lambda$, and throttle by $\lambda^2$:
   $$\widetilde{\Omega}(t) := \lambda\,\Omega(\lambda t), \qquad \widetilde{u}(t) := \lambda^2\,u(\lambda t) \ge 0, \qquad \widetilde{D} := D / \lambda,$$
   preserves the ODE because both $\frac{d}{dt}(\lambda L(\lambda t))$ and $[\lambda \Omega, \lambda L]$ scale by $\lambda^2$. Thus
   $$\Omega_0 \leadsto \Omega_1 \implies \lambda \Omega_0 \leadsto \lambda \Omega_1 \qquad (\forall \lambda > 0).$$

**Consequence (`global_of_local_ball`).** Suppose there exists $\varepsilon > 0$ such that every $y \in \mathbb{R}^6$ with $\|y\|_\infty \le \varepsilon$ satisfies $0 \leadsto \Omega(y)$ (where $\Omega(y)$ is the angular velocity corresponding to momentum $y$). Then for *arbitrary* $\Omega_0, \Omega_1 \in \mathfrak{so}(4)$:
- Scale down $-\Omega_0$ by $\lambda_0 > 0$ so that $0 \leadsto -\lambda_0^{-1} \Omega_0$; by `canReach_smul` and `canReach_neg_rev`, we get $\Omega_0 \leadsto 0$.
- Scale down $\Omega_1$ by $\lambda_1 > 0$ so that $0 \leadsto \lambda_1^{-1} \Omega_1$; by `canReach_smul`, we get $0 \leadsto \Omega_1$.
- Concatenate via `canReach_trans` to obtain $\Omega_0 \leadsto \Omega_1$!

Thus the entire global controllability theorem reduces to showing that the reachable set from $0$ in fixed time $D = 50$ contains a small cube $[-\varepsilon, \varepsilon]^6$ around $0$ ($\varepsilon = 2^{-37}$).

---

## 5. Global ODE Existence & Uniqueness for Piecewise-Constant Controls

Because $\langle x, F(x) \rangle = 0$, differentiating the squared Euclidean norm $\|x(t)\|_2^2$ along any solution of $\dot{x} = F(x) + u T_{\mathrm{vec}}$ with constant $u$ gives

$$\frac{d}{dt} \|x(t)\|_2^2 = 2 u \langle x(t), T_{\mathrm{vec}} \rangle \le 2 |u| \sqrt{6} \|x(t)\|_2,$$

which yields an explicit **linear-in-time a priori bound** (`energy_bound_const`) preventing finite-time blowup! Together with local Lipschitzness of the quadratic field $F$, Picard–Lindelöf iteration (`exists_ode_const`, `unique_ode_const`) gives a unique global solution `trajL` on $[0, 50]$ for every 100-bin piecewise-constant nonnegative throttle schedule $u_0, \dots, u_{99} \ge 0$ (each bin of duration $0.5$), and `canReach_of_trajL` translates `trajL u 50 = y` directly into `CanReach M0 T0 0 (omegaOfL y)`.

---

## 6. Computer-Assisted Return Loop & Preconditioned Taylor–Gronwall Certificate

To cover a full 6-dimensional neighborhood $[-\varepsilon, \varepsilon]^6$ of the origin using **strictly nonnegative** controls, we construct:

1. **A 100-bin nominal return trajectory** on $[0, 50]$ (subdivided into $400$ integration steps of size $h = 1/8$) starting at $x(0) = 0$ with nonnegative bin throttles $u^* \in \mathbb{R}_{\ge 0}^{100}$ that loops back almost exactly to the origin:
   $$\|x_{\mathrm{num}}(50)\|_\infty \approx 9.3 \times 10^{-23}.$$
2. **Six strictly positive free control bins** $S = \{41, 45, 59, 63, 72, 95\}$. Perturbing the controls by $\delta \in \mathbb{R}^6$ on these six bins defines the endpoint map
   $$\Phi(\delta) := \mathrm{trajL}\!\bigl(u^* + E\delta\bigr)(50) \in \mathbb{R}^6,$$
   and as long as $\|\delta\|_\infty \le \rho$, every bin throttle $u^*_k + (E\delta)_k$ remains **strictly nonnegative** (`checkControlsNonneg`).
3. **Rigorous $C^0$ and $C^1$ Interval/Gronwall Enclosure (in Pure 80-bit Integer Arithmetic):**
   - Over the 400 steps ($h = 1/8$), we track both the nominal trajectory enclosure ($C^0$ defect bound $Z_n$) and the Fréchet derivative / Lipschitz sensitivity matrix $W_n \in \mathbb{R}^{6 \times 6}$ ($C^1$ error bound $L_{z,n}$) of $\Phi(\delta)$ around $\delta = 0$, using sparse linearized Euler Jacobians and backwards-propagated preconditioners to avoid the wrapping effect.
   - All numerical inequalities are encoded in **exact 80-bit scaled `Int` arithmetic** (`intLe` built on `Nat.ble`), grouped into **20 blocks** (8 early blocks + 12 late blocks) plus a handoff check at step 164 (`handoff_164_ok`) and final Banach check (`final_cert_ok`).
   - Every single block is verified **purely inside the Lean 4 kernel** via `by decide` (no floating point, no `native_decide`, no external oracle).
   - At the final step $n = 400$:
     - $C^0$ trajectory error bound: $Z_{400} \approx 9.1 \times 10^{-14}$.
     - $C^1$ derivative perturbation bound: $L_{z,400} \approx 4.8 \times 10^{-3}$.
4. **Banach Contraction Mapping Theorem (`banach_of_cert`):**
   Let $A \approx D\Phi(0)^{-1} \in \mathbb{R}^{6 \times 6}$ be the approximate inverse of the $6 \times 6$ endpoint Jacobian with respect to the 6 free bins. For any target $y \in \mathbb{R}^6$ with $\|y\|_\infty \le 2^{-37}$, define the Newton-like map on the closed cube $B_\rho(0) \subset \mathbb{R}^6$:
   $$G_y(\delta) := \delta - A\bigl(\Phi(\delta) - y\bigr).$$
   The kernel-checked final certificate `final_cert_ok` establishes:
   - **Contraction factor:** $\mathrm{Lip}(G_y) \le \kappa \approx 0.136 \le \frac{1}{2}$,
   - **Self-map margin:** $G_y(B_\rho(0)) \subseteq B_\rho(0)$ with a $2.25\times$ safety margin,
   - **Nonnegative controls:** $u^* + E\delta \ge 0$ everywhere on $B_\rho(0)$.

   By Banach's contraction mapping theorem, $G_y$ has a unique fixed point $\delta^* \in B_\rho(0)$, satisfying $A(\Phi(\delta^*) - y) = 0$. Invertibility of $A$ yields $\Phi(\delta^*) = y$, hence $0 \leadsto \Omega(y)$ for all $\|y\|_\infty \le 2^{-37}$.

Applying `global_of_local_ball` finishes `OMA.S_mo_448773.main`. $\blacksquare$

---

## 7. Formal Verification Summary

- **File:** [`lean/mo-448773.lean`](../lean/mo-448773.lean) (5,483 lines, 398.64 KiB)
- **Lean / Mathlib:** `v4.33.1` (`formal-conjectures` commit `9097e2f`)
- **Static lint (`tools/lint.py`):** `ok: true`, `errors: []`
- **Kernel verification (`safe_check.py`):** `ACCEPTED` in ~8m 31s (20 kernel `by decide` certificate blocks + analytic ODE/Banach proofs)
- **Axioms used:** `propext`, `Classical.choice`, `Quot.sound` only (no `sorry`, no `native_decide`, no custom axioms)
