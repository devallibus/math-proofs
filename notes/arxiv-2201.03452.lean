import OMAStatements.S_arxiv_2201_03452

-- Credit: @devallibus
/-!
# Proof of arXiv:2201.03452 (Lights Out grids of nullity 2)

Every `n × n` Lights Out grid over `GF(2)` whose toggle matrix `M n` has nullity `2`
satisfies `n % 6 = 5`.
-/

open scoped Polynomial
open Polynomial

namespace OMA.Proof_arxiv_2201_03452

/-! ## Section 1: Arithmetic over GF(2) and GF(2)[X] -/

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | 0 => .inl rfl
  | 1 => .inr rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 :=
  match a with
  | 0 => rfl
  | 1 => rfl

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  match a with
  | 0 => absurd rfl h
  | 1 => rfl

lemma poly_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  ext k
  simp [zmod2_add_self]

lemma poly_add_sq (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h2 : p * q + p * q = 0 := poly_add_self (p * q)
  calc (p + q) ^ 2 = p ^ 2 + (p * q + p * q) + q ^ 2 := by ring
    _ = p ^ 2 + q ^ 2 := by rw [h2, add_zero]

lemma poly_monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  unfold Polynomial.Monic
  exact zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)

lemma poly_eq_of_dvd_of_dvd {p q : (ZMod 2)[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h1 : p ∣ q) (h2 : q ∣ p) : p = q := by
  rcases h1 with ⟨c, rfl⟩
  have hc : c ≠ 0 := right_ne_zero_of_mul hq
  have hd1 : (p * c).natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd h2 hp
  have hd2 : (p * c).natDegree = p.natDegree + c.natDegree := Polynomial.natDegree_mul hp hc
  have hc0 : c.natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hc0] at hc ⊢
  have hc_coeff : c.coeff 0 ≠ 0 := by
    intro h0
    apply hc
    simp [h0]
  rw [zmod2_eq_one_of_ne_zero hc_coeff, map_one, mul_one]

/-! ## Section 2: Chebyshev-Fibonacci polynomials over GF(2) -/

noncomputable def f : ℕ → (ZMod 2)[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * f (n + 1) + f n

lemma f_step_pair (n : ℕ) :
    (f n ≠ 0 ∧ (f n).natDegree = n) ∧ (f (n + 1) ≠ 0 ∧ (f (n + 1)).natDegree = n + 1) := by
  induction n with
  | zero =>
    exact ⟨⟨one_ne_zero, Polynomial.natDegree_one⟩, ⟨Polynomial.X_ne_zero, Polynomial.natDegree_X⟩⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change X * f (n + 1) + f n ≠ 0 ∧ (X * f (n + 1) + f n).natDegree = n + 2
    have hmul_deg : (X * f (n + 1)).natDegree = n + 2 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero ih.2.1, Polynomial.natDegree_X, ih.2.2]
      omega
    have hdeg : (X * f (n + 1) + f n).natDegree = n + 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hmul_deg
      · omega
    refine ⟨?_, hdeg⟩
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega

lemma f_ne_zero (n : ℕ) : f n ≠ 0 := (f_step_pair n).1.1
lemma f_natDegree (n : ℕ) : (f n).natDegree = n := (f_step_pair n).1.2
lemma f_monic (n : ℕ) : (f n).Monic := poly_monic_of_ne_zero (f_ne_zero n)

lemma f_coeff_self (n : ℕ) : (f n).coeff n = 1 := by
  have h := (f_monic n).leadingCoeff
  unfold Polynomial.leadingCoeff at h
  rwa [f_natDegree n] at h

lemma f_dup (m : ℕ) :
    f (2 * m + 1) = X * (f m) ^ 2 ∧ f (2 * m + 2) = (f (m + 1) + f m) ^ 2 := by
  induction m with
  | zero =>
    constructor
    · simp [f]
    · change X * X + 1 = (X + 1) ^ 2
      rw [poly_add_sq]
      ring
  | succ m ih =>
    have h1 : f (2 * (m + 1) + 1) = X * f (2 * m + 2) + f (2 * m + 1) := rfl
    have h2 : f (2 * (m + 1) + 2) = X * f (2 * (m + 1) + 1) + f (2 * m + 2) := rfl
    have h_odd : f (2 * (m + 1) + 1) = X * (f (m + 1)) ^ 2 := by
      rw [h1, ih.2, ih.1, poly_add_sq]
      calc X * (f (m + 1) ^ 2 + f m ^ 2) + X * f m ^ 2
          = X * f (m + 1) ^ 2 + (X * f m ^ 2 + X * f m ^ 2) := by ring
        _ = X * f (m + 1) ^ 2 := by rw [poly_add_self, add_zero]
    refine ⟨h_odd, ?_⟩
    rw [h2, h_odd, ih.2]
    have hsq : X * (X * f (m + 1) ^ 2) = (X * f (m + 1)) ^ 2 := by ring
    rw [hsq, ← poly_add_sq]
    have hinner : X * f (m + 1) + (f (m + 1) + f m) = f (m + 2) + f (m + 1) := by
      change X * f (m + 1) + (f (m + 1) + f m) = (X * f (m + 1) + f m) + f (m + 1)
      ring
    rw [hinner]

lemma f_eval_zero_pair (n : ℕ) :
    (f n).eval 0 = (if n % 2 = 0 then 1 else 0) ∧
    (f (n + 1)).eval 0 = (if (n + 1) % 2 = 0 then 1 else 0) := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (X * f (n + 1) + f n).eval 0 = if (n + 2) % 2 = 0 then 1 else 0
    simp [ih.1]

lemma f_eval_one_step3 (n : ℕ) : (f (n + 3)).eval 1 = (f n).eval 1 := by
  have h3 : f (n + 3) = X * (X * f (n + 1) + f n) + f (n + 1) := rfl
  rw [h3]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, one_mul]
  calc (f (n + 1)).eval 1 + (f n).eval 1 + (f (n + 1)).eval 1
      = (f n).eval 1 + ((f (n + 1)).eval 1 + (f (n + 1)).eval 1) := by ring
    _ = (f n).eval 1 := by rw [zmod2_add_self, add_zero]

lemma f_eval_one_mod3_aux (r k : ℕ) : (f (r + 3 * k)).eval 1 = (f r).eval 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrew : r + 3 * (k + 1) = (r + 3 * k) + 3 := by omega
    rw [hrew, f_eval_one_step3, ih]

lemma f_eval_one_mod3 (n : ℕ) : (f n).eval 1 = (f (n % 3)).eval 1 := by
  conv_lhs => rw [← Nat.mod_add_div n 3]
  exact f_eval_one_mod3_aux (n % 3) (n / 3)

/-! ## Section 3: Shift involution and GCD degree-2 classification -/

noncomputable def shift (p : (ZMod 2)[X]) : (ZMod 2)[X] := p.comp (X + 1)

lemma shift_add (p q : (ZMod 2)[X]) : shift (p + q) = shift p + shift q := by
  unfold shift
  rw [Polynomial.add_comp]

lemma shift_mul (p q : (ZMod 2)[X]) : shift (p * q) = shift p * shift q := by
  unfold shift
  rw [Polynomial.mul_comp]

lemma shift_involutive (p : (ZMod 2)[X]) : shift (shift p) = p := by
  unfold shift
  rw [Polynomial.comp_assoc]
  have hx : (X + 1 : (ZMod 2)[X]).comp (X + 1) = X := by
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
    rw [add_assoc, poly_add_self, add_zero]
  rw [hx, Polynomial.comp_X]

lemma shift_dvd {p q : (ZMod 2)[X]} (h : p ∣ q) : shift p ∣ shift q := by
  rcases h with ⟨c, rfl⟩
  exact ⟨shift c, shift_mul p c⟩

lemma shift_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : shift p ≠ 0 := by
  intro h0
  apply hp
  rw [← shift_involutive p, h0]
  exact Polynomial.zero_comp

lemma deg2_decomp {g : (ZMod 2)[X]} (hg : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hg
    omega
  have hmon : g.Monic := poly_monic_of_ne_zero hg_ne
  have hc2 : g.coeff 2 = 1 := by
    have h := hmon.leadingCoeff
    unfold Polynomial.leadingCoeff at h
    rwa [hg] at h
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp [hc2]
  · have hlt : g.natDegree < k + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp

lemma deg2_shift_eq {g : (ZMod 2)[X]} (hg : g.natDegree = 2) (hs : shift g = g) :
    g = X * (X + 1) ∨ g = X ^ 2 + X + 1 := by
  have hdec := deg2_decomp hg
  have hev : (shift g).eval 0 = g.eval 1 := by
    unfold shift
    rw [Polynomial.eval_comp]
    simp
  rw [hs] at hev
  have hev0 : g.eval 0 = g.coeff 0 := by
    conv_lhs => rw [hdec]
    simp
  have hev1 : g.eval 1 = 1 + g.coeff 1 + g.coeff 0 := by
    conv_lhs => rw [hdec]
    simp
  rw [hev0, hev1] at hev
  have ha : g.coeff 1 = 1 := by
    rcases zmod2_cases (g.coeff 1) with h1 | h1 <;> rcases zmod2_cases (g.coeff 0) with h0 | h0
    · rw [h1, h0] at hev; exact absurd hev (by decide)
    · rw [h1, h0] at hev; exact absurd hev (by decide)
    · exact h1
    · exact h1
  rw [ha, map_one, one_mul] at hdec
  rcases zmod2_cases (g.coeff 0) with hb0 | hb1
  · left
    rw [hdec, hb0, map_zero, add_zero]
    ring
  · right
    rw [hdec, hb1, map_one]

noncomputable def q2 : (ZMod 2)[X] := X ^ 2 + X + 1

lemma q2_natDegree : q2.natDegree = 2 := by
  unfold q2
  compute_degree!

lemma q2_ne_zero : q2 ≠ 0 := by
  intro h0
  have h := q2_natDegree
  rw [h0, Polynomial.natDegree_zero] at h
  omega

lemma q2_monic : q2.Monic := poly_monic_of_ne_zero q2_ne_zero

lemma rem_q2_decomp (r : (ZMod 2)[X]) (hr : r.degree < q2.degree) :
    r = C (r.coeff 1) * X + C (r.coeff 0) := by
  have hqdeg : q2.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree q2_ne_zero, q2_natDegree]
    rfl
  rw [hqdeg] at hr
  ext k
  rcases k with _ | _ | k
  · simp
  · simp
  · have hlt : r.degree < (k + 2 : ℕ) := lt_of_lt_of_le hr (by exact_mod_cast (by omega : 2 ≤ k + 2))
    rw [Polynomial.coeff_eq_zero_of_degree_lt hlt]
    simp

lemma not_q2_dvd_small {p : (ZMod 2)[X]} (hp0 : p ≠ 0) (hpdeg : p.natDegree < 2) : ¬ (q2 ∣ p) := by
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hp0
  rw [q2_natDegree] at hle
  omega

lemma q2_dvd_of_dvd_X_mul {h : (ZMod 2)[X]} (hdvd : q2 ∣ X * h) : q2 ∣ h := by
  have hdiv := Polynomial.modByMonic_add_div h q2
  have hr_deg : (h %ₘ q2).degree < q2.degree := Polynomial.degree_modByMonic_lt h q2_monic
  have hr_eq := rem_q2_decomp (h %ₘ q2) hr_deg
  have hXr : q2 ∣ X * (h %ₘ q2) := by
    have h1 : X * h = X * (h %ₘ q2) + q2 * (X * (h /ₘ q2)) := by
      calc X * h = X * ((h %ₘ q2) + q2 * (h /ₘ q2)) := by rw [hdiv]
        _ = X * (h %ₘ q2) + q2 * (X * (h /ₘ q2)) := by ring
    rcases hdvd with ⟨c, hc⟩
    refine ⟨c + X * (h /ₘ q2), ?_⟩
    calc X * (h %ₘ q2)
        = X * (h %ₘ q2) + (q2 * (X * (h /ₘ q2)) + q2 * (X * (h /ₘ q2))) := by
            rw [poly_add_self, add_zero]
      _ = (X * (h %ₘ q2) + q2 * (X * (h /ₘ q2))) + q2 * (X * (h /ₘ q2)) := by ring
      _ = X * h + q2 * (X * (h /ₘ q2)) := by rw [← h1]
      _ = q2 * c + q2 * (X * (h /ₘ q2)) := by rw [hc]
      _ = q2 * (c + X * (h /ₘ q2)) := by ring
  have hr0 : h %ₘ q2 = 0 := by
    rw [hr_eq] at hXr ⊢
    rcases zmod2_cases ((h %ₘ q2).coeff 1) with ha | ha <;>
      rcases zmod2_cases ((h %ₘ q2).coeff 0) with hb | hb
    · rw [ha, hb]; simp
    · exfalso
      rw [ha, hb] at hXr
      simp only [map_zero, zero_mul, zero_add, map_one, mul_one] at hXr
      exact not_q2_dvd_small Polynomial.X_ne_zero (by rw [Polynomial.natDegree_X]; omega) hXr
    · exfalso
      rw [ha, hb] at hXr
      simp only [map_one, one_mul, map_zero, add_zero] at hXr
      have hsub : q2 ∣ (X + 1) := by
        rcases hXr with ⟨c, hc⟩
        refine ⟨c + 1, ?_⟩
        calc X + 1 = (X * X + X * X) + (X + 1) := by rw [poly_add_self, zero_add]
          _ = X * X + q2 := by unfold q2; ring
          _ = q2 * c + q2 := by rw [hc]
          _ = q2 * (c + 1) := by ring
      have hne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
        intro h0
        have := congr_arg (fun p : (ZMod 2)[X] => p.eval 0) h0
        simp at this
      exact not_q2_dvd_small hne (by compute_degree!) hsub
    · exfalso
      rw [ha, hb] at hXr
      simp only [map_one, one_mul] at hXr
      have hsub : q2 ∣ 1 := by
        rcases hXr with ⟨c, hc⟩
        refine ⟨c + 1, ?_⟩
        calc (1 : (ZMod 2)[X]) = (X * (X + 1) + X * (X + 1)) + 1 := by rw [poly_add_self, zero_add]
          _ = X * (X + 1) + q2 := by unfold q2; ring
          _ = q2 * c + q2 := by rw [hc]
          _ = q2 * (c + 1) := by ring
      exact not_q2_dvd_small one_ne_zero (by simp) hsub
  refine ⟨h /ₘ q2, ?_⟩
  conv_lhs => rw [← hdiv]
  rw [hr0, zero_add]

lemma q2_dvd_of_dvd_sq {h : (ZMod 2)[X]} (hdvd : q2 ∣ h ^ 2) : q2 ∣ h := by
  have hdiv := Polynomial.modByMonic_add_div h q2
  have hr_deg : (h %ₘ q2).degree < q2.degree := Polynomial.degree_modByMonic_lt h q2_monic
  have hr_eq := rem_q2_decomp (h %ₘ q2) hr_deg
  have hsq_r : q2 ∣ (h %ₘ q2) ^ 2 := by
    have h1 : h ^ 2 = (h %ₘ q2) ^ 2 + q2 * (q2 * (h /ₘ q2) ^ 2) := by
      calc h ^ 2 = ((h %ₘ q2) + q2 * (h /ₘ q2)) ^ 2 := by rw [hdiv]
        _ = (h %ₘ q2) ^ 2 + (q2 * (h /ₘ q2)) ^ 2 := poly_add_sq _ _
        _ = (h %ₘ q2) ^ 2 + q2 * (q2 * (h /ₘ q2) ^ 2) := by ring
    rcases hdvd with ⟨c, hc⟩
    refine ⟨c + q2 * (h /ₘ q2) ^ 2, ?_⟩
    calc (h %ₘ q2) ^ 2
        = (h %ₘ q2) ^ 2 + (q2 * (q2 * (h /ₘ q2) ^ 2) + q2 * (q2 * (h /ₘ q2) ^ 2)) := by
            rw [poly_add_self, add_zero]
      _ = ((h %ₘ q2) ^ 2 + q2 * (q2 * (h /ₘ q2) ^ 2)) + q2 * (q2 * (h /ₘ q2) ^ 2) := by ring
      _ = h ^ 2 + q2 * (q2 * (h /ₘ q2) ^ 2) := by rw [← h1]
      _ = q2 * c + q2 * (q2 * (h /ₘ q2) ^ 2) := by rw [hc]
      _ = q2 * (c + q2 * (h /ₘ q2) ^ 2) := by ring
  have hr0 : h %ₘ q2 = 0 := by
    rw [hr_eq] at hsq_r ⊢
    rcases zmod2_cases ((h %ₘ q2).coeff 1) with ha | ha <;>
      rcases zmod2_cases ((h %ₘ q2).coeff 0) with hb | hb
    · rw [ha, hb]; simp
    · exfalso
      rw [ha, hb] at hsq_r
      simp only [map_zero, zero_mul, zero_add, map_one, one_pow] at hsq_r
      exact not_q2_dvd_small one_ne_zero (by simp) hsq_r
    · exfalso
      rw [ha, hb] at hsq_r
      simp only [map_one, one_mul, map_zero, add_zero] at hsq_r
      have hXr : q2 ∣ X * X := by simpa [sq] using hsq_r
      exact not_q2_dvd_small Polynomial.X_ne_zero (by rw [Polynomial.natDegree_X]; omega) (q2_dvd_of_dvd_X_mul hXr)
    · exfalso
      rw [ha, hb] at hsq_r
      simp only [map_one, one_mul] at hsq_r
      have hsub : q2 ∣ X := by
        rcases hsq_r with ⟨c, hc⟩
        refine ⟨c + 1, ?_⟩
        calc (X : (ZMod 2)[X]) = ((X + 1) ^ 2 + (X + 1) ^ 2) + X := by rw [poly_add_self, zero_add]
          _ = (X + 1) ^ 2 + q2 := by rw [poly_add_sq, one_pow]; unfold q2; ring
          _ = q2 * c + q2 := by rw [hc]
          _ = q2 * (c + 1) := by ring
      exact not_q2_dvd_small Polynomial.X_ne_zero (by rw [Polynomial.natDegree_X]; omega) hsub
  refine ⟨h /ₘ q2, ?_⟩
  conv_lhs => rw [← hdiv]
  rw [hr0, zero_add]

lemma q2_sq_dvd_f_of_q2_dvd (n : ℕ) (h : q2 ∣ f n) : q2 ^ 2 ∣ f n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases m with _ | m
    · exfalso
      exact not_q2_dvd_small one_ne_zero (by simp) h
    · have hev : m + 1 + (m + 1) = 2 * m + 2 := by omega
      rw [hev, (f_dup m).2] at h ⊢
      exact pow_dvd_pow_of_dvd (q2_dvd_of_dvd_sq h) 2
  · rw [(f_dup m).1] at h ⊢
    have h1 : q2 ∣ (f m) ^ 2 := q2_dvd_of_dvd_X_mul h
    have h2 : q2 ∣ f m := q2_dvd_of_dvd_sq h1
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h2 2) X

lemma shift_q2 : shift q2 = q2 := by
  unfold shift q2
  simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
  rw [poly_add_sq, one_pow]
  calc X ^ 2 + 1 + (X + 1) + 1 = X ^ 2 + X + (1 + 1) + 1 := by ring
    _ = X ^ 2 + X + 1 := by rw [poly_add_self, add_zero]

lemma mod6_eq_5_of_gcd_deg2 (n : ℕ)
    (hdeg : (EuclideanDomain.gcd (f n) (shift (f n))).natDegree = 2) :
    n % 6 = 5 := by
  set g := EuclideanDomain.gcd (f n) (shift (f n))
  have hg_dvd_l : g ∣ f n := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvd_r : g ∣ shift (f n) := EuclideanDomain.gcd_dvd_right _ _
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hsg_dvd_g : shift g ∣ g := by
    apply EuclideanDomain.dvd_gcd
    · simpa [shift_involutive] using shift_dvd hg_dvd_r
    · exact shift_dvd hg_dvd_l
  have hg_dvd_sg : g ∣ shift g := by
    simpa [shift_involutive] using shift_dvd hsg_dvd_g
  have hsg_eq : shift g = g :=
    poly_eq_of_dvd_of_dvd (shift_ne_zero hg_ne) hg_ne hsg_dvd_g hg_dvd_sg
  rcases deg2_shift_eq hdeg hsg_eq with hg1 | hg2
  · rw [hg1] at hg_dvd_l
    rcases hg_dvd_l with ⟨c, hc⟩
    have hev0 : (f n).eval 0 = 0 := by
      rw [hc]
      simp
    have hev1 : (f n).eval 1 = 0 := by
      rw [hc]
      simp [zmod2_add_self]
    rw [(f_eval_zero_pair n).1] at hev0
    have hn2 : n % 2 = 1 := by
      split_ifs at hev0 with h2
      · exact absurd hev0 one_ne_zero
      · omega
    rw [f_eval_one_mod3] at hev1
    have hn3 : n % 3 = 2 := by
      have hlt : n % 3 < 3 := Nat.mod_lt n (by omega)
      interval_cases n % 3
      · exact absurd hev1 (by simp [f])
      · exact absurd hev1 (by simp [f])
      · rfl
    omega
  · exfalso
    have hq_dvd_f : q2 ∣ f n := by
      change X ^ 2 + X + 1 ∣ f n
      rw [← hg2]
      exact hg_dvd_l
    have hq2_dvd_f : q2 ^ 2 ∣ f n := q2_sq_dvd_f_of_q2_dvd n hq_dvd_f
    have hq2_dvd_sf : q2 ^ 2 ∣ shift (f n) := by
      have hs : shift (q2 ^ 2) = q2 ^ 2 := by
        rw [sq, shift_mul, shift_q2, ← sq]
      rw [← hs]
      exact shift_dvd hq2_dvd_f
    have hq2_dvd_g : q2 ^ 2 ∣ g := EuclideanDomain.dvd_gcd hq2_dvd_f hq2_dvd_sf
    have hle : (q2 ^ 2).natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hq2_dvd_g hg_ne
    have hq2_deg : (q2 ^ 2).natDegree = 4 := by
      rw [Polynomial.natDegree_pow, q2_natDegree]
    omega

/-! ## Section 4: Linear algebra of the Lights Out matrix M(n) -/

def neighborSum {α : Type*} [AddCommMonoid α] {n : ℕ} (g : Fin n → α) (i : Fin n) : α :=
  ∑ i' : Fin n, if i.val + 1 = i'.val ∨ i'.val + 1 = i.val then g i' else 0

lemma neighborSum_zero {α : Type*} [AddCommMonoid α] (m : ℕ) (g : Fin (m + 2) → α) :
    neighborSum g ⟨0, by omega⟩ = g ⟨1, by omega⟩ := by
  unfold neighborSum
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (m + 2))]
  · simp
  · intro b _ hb
    have hbv : b.val ≠ 1 := fun h => hb (Fin.ext h)
    have hcond : ¬ ((0 : ℕ) + 1 = b.val ∨ b.val + 1 = 0) := by omega
    exact if_neg hcond
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

lemma neighborSum_last {α : Type*} [AddCommMonoid α] (m : ℕ) (g : Fin (m + 2) → α) :
    neighborSum g ⟨m + 1, by omega⟩ = g ⟨m, by omega⟩ := by
  unfold neighborSum
  rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 2))]
  · have hcond : (m + 1) + 1 = m ∨ m + 1 = m + 1 := by omega
    exact if_pos hcond
  · intro b _ hb
    have hbv : b.val ≠ m := fun h => hb (Fin.ext h)
    have hblt : b.val < m + 2 := b.isLt
    have hcond : ¬ ((m + 1) + 1 = b.val ∨ b.val + 1 = m + 1) := by omega
    exact if_neg hcond
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

lemma neighborSum_mid {α : Type*} [AddCommMonoid α] {n : ℕ} (g : Fin n → α)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < n) :
    neighborSum g ⟨k, by omega⟩ = g ⟨k - 1, by omega⟩ + g ⟨k + 1, by omega⟩ := by
  unfold neighborSum
  rw [Fintype.sum_eq_add (⟨k - 1, by omega⟩ : Fin n) (⟨k + 1, by omega⟩ : Fin n)]
  · have hc1 : k + 1 = k - 1 ∨ (k - 1) + 1 = k := by omega
    have hc2 : k + 1 = k + 1 ∨ (k + 1) + 1 = k := by omega
    dsimp only
    rw [if_pos hc1, if_pos hc2]
  · intro heq
    have := congr_arg Fin.val heq
    dsimp at this
    omega
  · intro x ⟨hx1, hx2⟩
    have hxv1 : x.val ≠ k - 1 := fun h => hx1 (Fin.ext h)
    have hxv2 : x.val ≠ k + 1 := fun h => hx2 (Fin.ext h)
    have hcond : ¬ (k + 1 = x.val ∨ x.val + 1 = k) := by omega
    exact if_neg hcond

def B (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun u j := u j + neighborSum u j
  map_add' u v := by
    ext j
    simp only [Pi.add_apply, neighborSum]
    have hsum : (∑ i' : Fin n, if j.val + 1 = i'.val ∨ i'.val + 1 = j.val then u i' + v i' else 0) =
        (∑ i' : Fin n, if j.val + 1 = i'.val ∨ i'.val + 1 = j.val then u i' else 0) +
        (∑ i' : Fin n, if j.val + 1 = i'.val ∨ i'.val + 1 = j.val then v i' else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i' _ => ?_
      split_ifs <;> simp
    rw [hsum]
    ring
  map_smul' r u := by
    rcases zmod2_cases r with rfl | rfl
    · ext j; simp [neighborSum]
    · ext j; simp

lemma M_entry_split {n : ℕ} (v : Fin n × Fin n → ZMod 2) (i j i' j' : Fin n) :
    OMA.S_arxiv_2201_03452.M n (i, j) (i', j') * v (i', j') =
      (if i = i' ∧ j = j' then v (i', j') else 0) +
      (if i = i' ∧ (j.val + 1 = j'.val ∨ j'.val + 1 = j.val) then v (i', j') else 0) +
      (if j = j' ∧ (i.val + 1 = i'.val ∨ i'.val + 1 = i.val) then v (i', j') else 0) := by
  unfold OMA.S_arxiv_2201_03452.M
  dsimp only
  by_cases h1 : (i, j) = (i', j')
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    have h2 : ¬ (i = i ∧ (j.val + 1 = j.val ∨ j.val + 1 = j.val)) := by omega
    have h3 : ¬ (j = j ∧ (i.val + 1 = i.val ∨ i.val + 1 = i.val)) := by omega
    rw [if_pos (Or.inl rfl), if_pos ⟨rfl, rfl⟩, if_neg h2, if_neg h3]
    simp
  · have h1' : ¬ (i = i' ∧ j = j') := fun ⟨hi, hj⟩ => h1 (Prod.ext hi hj)
    rw [if_neg h1']
    by_cases h2 : i = i' ∧ (j.val + 1 = j'.val ∨ j'.val + 1 = j.val) <;>
      by_cases h3 : j = j' ∧ (i.val + 1 = i'.val ∨ i'.val + 1 = i.val)
    · exfalso; have := congr_arg Fin.val h2.1; omega
    · rw [if_pos (Or.inr (Or.inl h2)), if_pos h2, if_neg h3]; simp
    · rw [if_pos (Or.inr (Or.inr h3)), if_neg h2, if_pos h3]; simp
    · have hall : ¬ ((i, j) = (i', j') ∨ (i = i' ∧ (j.val + 1 = j'.val ∨ j'.val + 1 = j.val)) ∨
          (j = j' ∧ (i.val + 1 = i'.val ∨ i'.val + 1 = i.val))) := by tauto
      rw [if_neg hall, if_neg h2, if_neg h3]
      simp

lemma M_mulVecLin_apply (n : ℕ) (v : Fin n × Fin n → ZMod 2) (i j : Fin n) :
    (OMA.S_arxiv_2201_03452.M n).mulVecLin v (i, j) =
      B n (fun j' => v (i, j')) j + neighborSum (fun i' => v (i', j)) i := by
  change (∑ d : Fin n × Fin n, OMA.S_arxiv_2201_03452.M n (i, j) d * v d) = _
  rw [Fintype.sum_prod_type]
  simp_rw [M_entry_split v i j, Finset.sum_add_distrib]
  have hs1 : (∑ x : Fin n, ∑ y : Fin n, if i = x ∧ j = y then v (x, y) else 0) = v (i, j) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hx.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hs2 : (∑ x : Fin n, ∑ y : Fin n,
      if i = x ∧ (j.val + 1 = y.val ∨ y.val + 1 = j.val) then v (x, y) else 0) =
      neighborSum (fun j' => v (i, j')) j := by
    rw [Finset.sum_eq_single i]
    · simp [neighborSum]
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hx.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hs3 : (∑ x : Fin n, ∑ y : Fin n,
      if j = y ∧ (i.val + 1 = x.val ∨ x.val + 1 = i.val) then v (x, y) else 0) =
      neighborSum (fun i' => v (i', j)) i := by
    unfold neighborSum
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hs1, hs2, hs3]
  rfl

def wMap (n : ℕ) : ℕ → ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
  | 0 => LinearMap.id
  | 1 => B n
  | k + 2 => B n ∘ₗ wMap n (k + 1) + wMap n k

lemma row_eq_wMap (m : ℕ) (v : Fin (m + 2) × Fin (m + 2) → ZMod 2)
    (hv : (OMA.S_arxiv_2201_03452.M (m + 2)).mulVecLin v = 0) :
    ∀ k : ℕ, ∀ hk : k < m + 2,
      (fun j => v (⟨k, hk⟩, j)) = wMap (m + 2) k (fun j => v (⟨0, by omega⟩, j)) := by
  set u0 : Fin (m + 2) → ZMod 2 := fun j => v (⟨0, by omega⟩, j)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases k with _ | _ | k
    · rfl
    · ext j
      have h0 := congr_fun hv (⟨0, by omega⟩, j)
      rw [Pi.zero_apply, M_mulVecLin_apply, neighborSum_zero] at h0
      exact (zmod2_eq_of_add_eq_zero h0).symm
    · ext j
      have hmid := congr_fun hv (⟨k + 1, by omega⟩, j)
      rw [Pi.zero_apply, M_mulVecLin_apply,
        neighborSum_mid (fun i' => v (i', j)) (by omega : 0 < k + 1) (by omega : (k + 1) + 1 < m + 2)] at hmid
      have ih1 := ih (k + 1) (by omega) (by omega)
      have ih0 := ih k (by omega) (by omega)
      have hmid' : (B (m + 2) (wMap (m + 2) (k + 1) u0) j + wMap (m + 2) k u0 j) +
          v (⟨k + 2, hk⟩, j) = 0 := by
        have hstep : B (m + 2) (fun j' => v (⟨k + 1, by omega⟩, j')) j +
            (v (⟨k, by omega⟩, j) + v (⟨k + 2, hk⟩, j)) = 0 := hmid
        rw [ih1] at hstep
        have hk_val : v (⟨k, by omega⟩, j) = wMap (m + 2) k u0 j := congr_fun ih0 j
        rw [hk_val] at hstep
        calc (B (m + 2) (wMap (m + 2) (k + 1) u0) j + wMap (m + 2) k u0 j) + v (⟨k + 2, hk⟩, j)
            = B (m + 2) (wMap (m + 2) (k + 1) u0) j + (wMap (m + 2) k u0 j + v (⟨k + 2, hk⟩, j)) := by ring
          _ = 0 := hstep
      exact (zmod2_eq_of_add_eq_zero hmid').symm

lemma wMap_top_eq_zero (m : ℕ) (v : Fin (m + 2) × Fin (m + 2) → ZMod 2)
    (hv : (OMA.S_arxiv_2201_03452.M (m + 2)).mulVecLin v = 0) :
    wMap (m + 2) (m + 2) (fun j => v (⟨0, by omega⟩, j)) = 0 := by
  have hrows := row_eq_wMap m v hv
  ext j
  have hlast := congr_fun hv (⟨m + 1, by omega⟩, j)
  rw [Pi.zero_apply, M_mulVecLin_apply, neighborSum_last] at hlast
  rw [hrows (m + 1) (by omega)] at hlast
  have hm_val : v (⟨m, by omega⟩, j) = wMap (m + 2) m (fun j' => v (⟨0, by omega⟩, j')) j :=
    congr_fun (hrows m (by omega)) j
  rw [hm_val] at hlast
  exact hlast

lemma mulVecLin_build_eq_zero (m : ℕ) (u : Fin (m + 2) → ZMod 2)
    (hu : wMap (m + 2) (m + 2) u = 0) :
    (OMA.S_arxiv_2201_03452.M (m + 2)).mulVecLin (fun p => wMap (m + 2) p.1.val u p.2) = 0 := by
  ext ⟨i, j⟩
  rw [Pi.zero_apply, M_mulVecLin_apply]
  rcases i with ⟨k, hk⟩
  rcases k with _ | k
  · rw [neighborSum_zero]
    exact zmod2_add_self (B (m + 2) u j)
  · by_cases hlast : k = m
    · subst hlast
      rw [neighborSum_last]
      exact congr_fun hu j
    · rw [neighborSum_mid (fun i' : Fin (m + 2) => wMap (m + 2) i'.val u j)
          (by omega : 0 < k + 1) (by omega : (k + 1) + 1 < m + 2)]
      dsimp only
      have hrec : wMap (m + 2) (k + 2) u j = B (m + 2) (wMap (m + 2) (k + 1) u) j + wMap (m + 2) k u j := rfl
      have hsub : k + 1 - 1 = k := by omega
      simp only [hsub, hrec]
      calc B (m + 2) (wMap (m + 2) (k + 1) u) j +
            (wMap (m + 2) k u j + (B (m + 2) (wMap (m + 2) (k + 1) u) j + wMap (m + 2) k u j))
          = (B (m + 2) (wMap (m + 2) (k + 1) u) j + B (m + 2) (wMap (m + 2) (k + 1) u) j) +
            (wMap (m + 2) k u j + wMap (m + 2) k u j) := by ring
        _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

def kerEquivW (m : ℕ) :
    LinearMap.ker (OMA.S_arxiv_2201_03452.M (m + 2)).mulVecLin ≃ₗ[ZMod 2]
      LinearMap.ker (wMap (m + 2) (m + 2)) where
  toFun v := ⟨fun j => v.1 (⟨0, by omega⟩, j), wMap_top_eq_zero m v.1 v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨fun p => wMap (m + 2) p.1.val u.1 p.2, mulVecLin_build_eq_zero m u.1 u.2⟩
  left_inv v := by
    ext ⟨i, j⟩
    exact (congr_fun (row_eq_wMap m v.1 v.2 i.val i.isLt) j).symm
  right_inv u := by
    ext j
    rfl

/-! ## Section 5: Polynomial representation of ker (wMap (m + 2) (m + 2)) -/

def degBounded (d : ℕ) (p : (ZMod 2)[X]) : Prop :=
  ∀ k : ℕ, d ≤ k → p.coeff k = 0

lemma degBounded_zero (d : ℕ) : degBounded d 0 := fun _ _ => Polynomial.coeff_zero _

lemma degBounded_add {d : ℕ} {p q : (ZMod 2)[X]} (hp : degBounded d p) (hq : degBounded d q) :
    degBounded d (p + q) := by
  intro k hk
  simp [hp k hk, hq k hk]

lemma degBounded_iff (d : ℕ) (p : (ZMod 2)[X]) :
    degBounded d p ↔ p = 0 ∨ p.natDegree < d := by
  constructor
  · intro hp
    by_cases hp0 : p = 0
    · exact .inl hp0
    · right
      by_contra hge
      have hle : d ≤ p.natDegree := by omega
      have hc := hp p.natDegree hle
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hc
  · rintro (rfl | hlt) k hk
    · simp
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

noncomputable def P (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X] where
  toFun u := ∑ j : Fin n, C (u j) * f j.val
  map_add' u v := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r u := by
    rcases zmod2_cases r with rfl | rfl <;> simp

lemma P_degBounded (n : ℕ) (u : Fin n → ZMod 2) : degBounded n (P n u) := by
  intro k hk
  change (∑ j : Fin n, C (u j) * f j.val).coeff k = 0
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Polynomial.coeff_C_mul]
  have hlt : (f j.val).natDegree < k := by
    rw [f_natDegree]
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

lemma P_succ_eq (n : ℕ) (u : Fin (n + 1) → ZMod 2) :
    P (n + 1) u = P n (Fin.init u) + C (u (Fin.last n)) * f n := by
  change (∑ j : Fin (n + 1), C (u j) * f j.val) = _
  rw [Fin.sum_univ_castSucc]
  rfl

lemma P_injective (n : ℕ) : Function.Injective (P n) := by
  induction n with
  | zero =>
    intro u v _
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    intro u v huv
    have hdiff : P (n + 1) (u + v) = 0 := by
      rw [map_add, huv, poly_add_self]
    rw [P_succ_eq] at hdiff
    have hlast : (u + v) (Fin.last n) = 0 := by
      have hcn := congr_arg (fun p : (ZMod 2)[X] => p.coeff n) hdiff
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
        P_degBounded n (Fin.init (u + v)) n le_rfl, zero_add, f_coeff_self, mul_one] at hcn
      exact hcn
    rw [hlast, map_zero, zero_mul, add_zero] at hdiff
    have hinit : Fin.init (u + v) = 0 := ih (by rw [hdiff, map_zero])
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact zmod2_eq_of_add_eq_zero hlast
    · intro j
      exact zmod2_eq_of_add_eq_zero (congr_fun hinit j)

lemma P_surjective_degBounded (n : ℕ) (p : (ZMod 2)[X]) (hp : degBounded n p) :
    ∃ u : Fin n → ZMod 2, P n u = p := by
  induction n generalizing p with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rcases (degBounded_iff 0 p).mp hp with rfl | hlt
    · simp [P]
    · omega
  | succ n ih =>
    set c := p.coeff n
    set p' := p + C c * f n
    have hp' : degBounded n p' := by
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hgt
      · simp only [p', Polynomial.coeff_add, Polynomial.coeff_C_mul, f_coeff_self, mul_one]
        exact zmod2_add_self c
      · have hk1 : n + 1 ≤ k := by omega
        have hfk : (f n).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [f_natDegree]; omega)
        simp [p', hp k hk1, hfk]
    rcases ih p' hp' with ⟨u', hu'⟩
    let u : Fin (n + 1) → ZMod 2 := Fin.lastCases c u'
    refine ⟨u, ?_⟩
    rw [P_succ_eq]
    have hinit : Fin.init u = u' := by
      ext j
      change Fin.lastCases c u' j.castSucc = u' j
      exact Fin.lastCases_castSucc j
    have hlast : u (Fin.last n) = c := Fin.lastCases_last
    rw [hinit, hlast, hu']
    calc (p + C c * f n) + C c * f n = p + (C c * f n + C c * f n) := by ring
      _ = p := by rw [poly_add_self, add_zero]

lemma neighborSum_f (m : ℕ) (k : Fin (m + 2)) :
    neighborSum (fun j : Fin (m + 2) => f j.val) k =
      X * f k.val + if k.val = m + 1 then f (m + 2) else 0 := by
  rcases k with ⟨kv, hkv⟩
  rcases kv with _ | kv
  · rw [neighborSum_zero]
    simp [f]
  · by_cases htop : kv = m
    · subst htop
      rw [neighborSum_last]
      dsimp only
      simp only [↓reduceIte]
      change f kv = X * f (kv + 1) + (X * f (kv + 1) + f kv)
      calc f kv = (X * f (kv + 1) + X * f (kv + 1)) + f kv := by rw [poly_add_self, zero_add]
        _ = X * f (kv + 1) + (X * f (kv + 1) + f kv) := by ring
    · rw [neighborSum_mid (fun j : Fin (m + 2) => f j.val) (by omega : 0 < kv + 1) (by omega : (kv + 1) + 1 < m + 2)]
      have hne : ¬ (kv + 1 = m + 1) := by omega
      have hsub : kv + 1 - 1 = kv := by omega
      dsimp only
      simp only [hne, ↓reduceIte, add_zero, hsub]
      change f kv + (X * f (kv + 1) + f kv) = X * f (kv + 1)
      calc f kv + (X * f (kv + 1) + f kv) = X * f (kv + 1) + (f kv + f kv) := by ring
        _ = X * f (kv + 1) := by rw [poly_add_self, add_zero]

lemma P_apply_B (m : ℕ) (u : Fin (m + 2) → ZMod 2) :
    P (m + 2) (B (m + 2) u) =
      (X + 1) * P (m + 2) u + C (u ⟨m + 1, by omega⟩) * f (m + 2) := by
  have hB : B (m + 2) u = u + fun j => neighborSum u j := rfl
  rw [hB, map_add]
  have hsum : P (m + 2) (fun j => neighborSum u j) =
      X * P (m + 2) u + C (u ⟨m + 1, by omega⟩) * f (m + 2) := by
    change (∑ j : Fin (m + 2), C (neighborSum u j) * f j.val) = _
    have hinner : ∀ j : Fin (m + 2), C (neighborSum u j) * f j.val =
        ∑ k : Fin (m + 2), if j.val + 1 = k.val ∨ k.val + 1 = j.val then C (u k) * f j.val else 0 := by
      intro j
      unfold neighborSum
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have houter : ∀ k : Fin (m + 2),
        (∑ j : Fin (m + 2), if j.val + 1 = k.val ∨ k.val + 1 = j.val then C (u k) * f j.val else 0) =
        C (u k) * neighborSum (fun j : Fin (m + 2) => f j.val) k := by
      intro k
      unfold neighborSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : j.val + 1 = k.val ∨ k.val + 1 = j.val
      · rw [if_pos hadj, if_pos hadj.symm]
      · have hadj' : ¬ (k.val + 1 = j.val ∨ j.val + 1 = k.val) := fun h => hadj h.symm
        rw [if_neg hadj, if_neg hadj', mul_zero]
    simp_rw [houter, neighborSum_f, mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ k : Fin (m + 2), C (u k) * (X * f k.val)) = X * P (m + 2) u := by
      change _ = X * ∑ k : Fin (m + 2), C (u k) * f k.val
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hsecond : (∑ k : Fin (m + 2), C (u k) * if k.val = m + 1 then f (m + 2) else 0) =
        C (u ⟨m + 1, by omega⟩) * f (m + 2) := by
      rw [Finset.sum_eq_single (⟨m + 1, by omega⟩ : Fin (m + 2))]
      · simp
      · intro k _ hk
        have hkv : k.val ≠ m + 1 := fun h => hk (Fin.ext h)
        simp [hkv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hfirst, hsecond]
  rw [hsum]
  ring

lemma f_dvd_P_wMap_pair (m : ℕ) (u : Fin (m + 2) → ZMod 2) (k : ℕ) :
    (f (m + 2) ∣ P (m + 2) (wMap (m + 2) k u) + shift (f k) * P (m + 2) u) ∧
    (f (m + 2) ∣ P (m + 2) (wMap (m + 2) (k + 1) u) + shift (f (k + 1)) * P (m + 2) u) := by
  induction k with
  | zero =>
    constructor
    · have hs0 : shift (f 0) = 1 := Polynomial.one_comp
      change f (m + 2) ∣ P (m + 2) u + shift (f 0) * P (m + 2) u
      rw [hs0, one_mul, poly_add_self]
      exact dvd_zero _
    · have hs1 : shift (f 1) = X + 1 := Polynomial.X_comp
      change f (m + 2) ∣ P (m + 2) (B (m + 2) u) + shift (f 1) * P (m + 2) u
      rw [hs1, P_apply_B]
      refine ⟨C (u ⟨m + 1, by omega⟩), ?_⟩
      calc ((X + 1) * P (m + 2) u + C (u ⟨m + 1, by omega⟩) * f (m + 2)) + (X + 1) * P (m + 2) u
          = ((X + 1) * P (m + 2) u + (X + 1) * P (m + 2) u) + f (m + 2) * C (u ⟨m + 1, by omega⟩) := by ring
        _ = f (m + 2) * C (u ⟨m + 1, by omega⟩) := by rw [poly_add_self, zero_add]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    set w1 := wMap (m + 2) (k + 1) u
    set w0 := wMap (m + 2) k u
    have hw2 : P (m + 2) (wMap (m + 2) (k + 2) u) = P (m + 2) (B (m + 2) w1) + P (m + 2) w0 :=
      map_add (P (m + 2)) (B (m + 2) w1) w0
    have hsf2 : shift (f (k + 2)) = (X + 1) * shift (f (k + 1)) + shift (f k) := by
      change shift (X * f (k + 1) + f k) = _
      rw [shift_add, shift_mul]
      have hx : shift X = X + 1 := Polynomial.X_comp
      rw [hx]
    have hB1 : f (m + 2) ∣ P (m + 2) (B (m + 2) w1) + (X + 1) * P (m + 2) w1 := by
      rw [P_apply_B]
      refine ⟨C (w1 ⟨m + 1, by omega⟩), ?_⟩
      calc ((X + 1) * P (m + 2) w1 + C (w1 ⟨m + 1, by omega⟩) * f (m + 2)) + (X + 1) * P (m + 2) w1
          = ((X + 1) * P (m + 2) w1 + (X + 1) * P (m + 2) w1) + f (m + 2) * C (w1 ⟨m + 1, by omega⟩) := by ring
        _ = f (m + 2) * C (w1 ⟨m + 1, by omega⟩) := by rw [poly_add_self, zero_add]
    have hcomb : P (m + 2) (wMap (m + 2) (k + 2) u) + shift (f (k + 2)) * P (m + 2) u =
        (P (m + 2) (B (m + 2) w1) + (X + 1) * P (m + 2) w1) +
        (X + 1) * (P (m + 2) w1 + shift (f (k + 1)) * P (m + 2) u) +
        (P (m + 2) w0 + shift (f k) * P (m + 2) u) := by
      rw [hw2, hsf2]
      calc (P (m + 2) (B (m + 2) w1) + P (m + 2) w0) +
            ((X + 1) * shift (f (k + 1)) + shift (f k)) * P (m + 2) u
          = P (m + 2) (B (m + 2) w1) + ((X + 1) * P (m + 2) w1 + (X + 1) * P (m + 2) w1) +
            P (m + 2) w0 + ((X + 1) * shift (f (k + 1)) + shift (f k)) * P (m + 2) u := by
              rw [poly_add_self, add_zero]
        _ = (P (m + 2) (B (m + 2) w1) + (X + 1) * P (m + 2) w1) +
            (X + 1) * (P (m + 2) w1 + shift (f (k + 1)) * P (m + 2) u) +
            (P (m + 2) w0 + shift (f k) * P (m + 2) u) := by ring
    rw [hcomb]
    exact dvd_add (dvd_add hB1 (dvd_mul_of_dvd_right ih.2 (X + 1))) ih.1

lemma mem_ker_wMap_iff (m : ℕ) (u : Fin (m + 2) → ZMod 2) :
    u ∈ LinearMap.ker (wMap (m + 2) (m + 2)) ↔
      f (m + 2) ∣ shift (f (m + 2)) * P (m + 2) u := by
  have hdvd := (f_dvd_P_wMap_pair m u (m + 2)).1
  rw [LinearMap.mem_ker]
  constructor
  · intro hu
    rw [hu, map_zero, zero_add] at hdvd
    exact hdvd
  · intro hmul
    have hP : f (m + 2) ∣ P (m + 2) (wMap (m + 2) (m + 2) u) := by
      have hsum := dvd_add hdvd hmul
      have heq : (P (m + 2) (wMap (m + 2) (m + 2) u) + shift (f (m + 2)) * P (m + 2) u) +
          shift (f (m + 2)) * P (m + 2) u = P (m + 2) (wMap (m + 2) (m + 2) u) := by
        calc _ = P (m + 2) (wMap (m + 2) (m + 2) u) +
              (shift (f (m + 2)) * P (m + 2) u + shift (f (m + 2)) * P (m + 2) u) := by ring
          _ = P (m + 2) (wMap (m + 2) (m + 2) u) := by rw [poly_add_self, add_zero]
      rwa [heq] at hsum
    by_cases h0 : P (m + 2) (wMap (m + 2) (m + 2) u) = 0
    · exact P_injective (m + 2) (by rw [h0, map_zero])
    · exfalso
      have hdb := (degBounded_iff (m + 2) _).mp (P_degBounded (m + 2) (wMap (m + 2) (m + 2) u))
      rcases hdb with h0' | hlt
      · exact h0 h0'
      · have hle := Polynomial.natDegree_le_of_dvd hP h0
        rw [f_natDegree] at hle
        omega

/-! ## Section 6: Dimension of the polynomial kernel subspace -/

def targetSub (n : ℕ) : Submodule (ZMod 2) (ZMod 2)[X] where
  carrier := { p | degBounded n p ∧ f n ∣ shift (f n) * p }
  zero_mem' := ⟨degBounded_zero n, by simp⟩
  add_mem' hp hq := ⟨degBounded_add hp.1 hq.1, by rw [mul_add]; exact dvd_add hp.2 hq.2⟩
  smul_mem' r p hp := by
    rcases zmod2_cases r with rfl | rfl
    · simp [degBounded_zero]
    · simpa using hp

noncomputable def kerToTarget (m : ℕ) :
    LinearMap.ker (wMap (m + 2) (m + 2)) ≃ₗ[ZMod 2] targetSub (m + 2) :=
  LinearEquiv.ofBijective
    { toFun := fun u => ⟨P (m + 2) u.1, P_degBounded (m + 2) u.1, (mem_ker_wMap_iff m u.1).mp u.2⟩
      map_add' := fun u v => by ext : 1; exact map_add (P (m + 2)) u.1 v.1
      map_smul' := fun r u => by ext : 1; exact map_smul (P (m + 2)) r u.1 }
    ⟨fun u v huv => by
        apply Subtype.ext
        exact P_injective (m + 2) (congr_arg Subtype.val huv),
     fun p => by
        rcases P_surjective_degBounded (m + 2) p.1 p.2.1 with ⟨u, hu⟩
        have huker : u ∈ LinearMap.ker (wMap (m + 2) (m + 2)) := by
          rw [mem_ker_wMap_iff, hu]
          exact p.2.2
        exact ⟨⟨u, huker⟩, Subtype.ext hu⟩⟩

noncomputable def polyOfVec (d : ℕ) : (Fin d → ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X] where
  toFun c := ∑ i : Fin d, C (c i) * X ^ i.val
  map_add' u v := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r u := by rcases zmod2_cases r with rfl | rfl <;> simp

lemma polyOfVec_coeff_lt {d : ℕ} (c : Fin d → ZMod 2) {k : ℕ} (hk : k < d) :
    (polyOfVec d c).coeff k = c ⟨k, hk⟩ := by
  change (∑ i : Fin d, C (c i) * X ^ i.val).coeff k = _
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
  · simp
  · intro i _ hi
    have hiv : i.val ≠ k := fun h => hi (Fin.ext h)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hiv.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma polyOfVec_degBounded (d : ℕ) (c : Fin d → ZMod 2) : degBounded d (polyOfVec d c) := by
  intro k hk
  change (∑ i : Fin d, C (c i) * X ^ i.val).coeff k = 0
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hiv : k ≠ i.val := by omega
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hiv]

lemma polyOfVec_injective (d : ℕ) : Function.Injective (polyOfVec d) := by
  intro u v huv
  ext i
  have h1 := polyOfVec_coeff_lt u i.isLt
  have h2 := polyOfVec_coeff_lt v i.isLt
  rw [huv] at h1
  exact h1.symm.trans h2

lemma polyOfVec_surjective_degBounded (d : ℕ) (q : (ZMod 2)[X]) (hq : degBounded d q) :
    ∃ c : Fin d → ZMod 2, polyOfVec d c = q := by
  refine ⟨fun i => q.coeff i.val, ?_⟩
  ext k
  by_cases hk : k < d
  · exact polyOfVec_coeff_lt _ hk
  · rw [polyOfVec_degBounded d _ k (by omega), hq k (by omega)]

noncomputable def vecToTarget (n : ℕ) :
    (Fin (EuclideanDomain.gcd (f n) (shift (f n))).natDegree → ZMod 2) ≃ₗ[ZMod 2] targetSub n := by
  set g := EuclideanDomain.gcd (f n) (shift (f n))
  set d := g.natDegree
  set uA := EuclideanDomain.gcdA (f n) (shift (f n))
  set uB := EuclideanDomain.gcdB (f n) (shift (f n))
  have hfn_ne : f n ≠ 0 := f_ne_zero n
  have hg_dvd_l : g ∣ f n := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvd_r : g ∣ shift (f n) := EuclideanDomain.gcd_dvd_right _ _
  have ha_ex : ∃ a, f n = g * a := hg_dvd_l
  let a := Classical.choose ha_ex
  have ha_eq : f n = g * a := Classical.choose_spec ha_ex
  have hb_ex : ∃ b, shift (f n) = g * b := hg_dvd_r
  let b := Classical.choose hb_ex
  have hb_eq : shift (f n) = g * b := Classical.choose_spec hb_ex
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (ha_eq ▸ hfn_ne)
  have ha_ne : a ≠ 0 := right_ne_zero_of_mul (ha_eq ▸ hfn_ne)
  have hdeg_sum : d + a.natDegree = n := by
    have h1 := f_natDegree n
    rw [ha_eq, Polynomial.natDegree_mul hg_ne ha_ne] at h1
    exact h1
  have hbezout : a * uA + b * uB = 1 := by
    have hgab : g = f n * uA + shift (f n) * uB := EuclideanDomain.gcd_eq_gcd_ab (f n) (shift (f n))
    rw [hb_eq, ha_eq] at hgab
    have hmul : g * (a * uA + b * uB) = g * 1 := by
      calc g * (a * uA + b * uB) = g * a * uA + g * b * uB := by ring
        _ = g := hgab.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  have hdvd_iff : ∀ p : (ZMod 2)[X], f n ∣ shift (f n) * p ↔ a ∣ p := by
    intro p
    constructor
    · rintro ⟨c, hc⟩
      rw [hb_eq, ha_eq] at hc
      have hbp : b * p = a * c := mul_left_cancel₀ hg_ne (by linear_combination hc)
      refine ⟨uA * p + c * uB, ?_⟩
      calc p = 1 * p := (one_mul p).symm
        _ = (a * uA + b * uB) * p := by rw [hbezout]
        _ = a * (uA * p) + (b * p) * uB := by ring
        _ = a * (uA * p + c * uB) := by rw [hbp]; ring
    · rintro ⟨q, rfl⟩
      refine ⟨b * q, ?_⟩
      rw [hb_eq, ha_eq]
      ring
  have hmem_mul : ∀ q : (ZMod 2)[X], degBounded d q → degBounded n (a * q) := by
    intro q hq
    rw [degBounded_iff] at hq ⊢
    rcases hq with rfl | hlt
    · left; exact mul_zero a
    · by_cases hq0 : q = 0
      · left; rw [hq0, mul_zero]
      · right
        rw [Polynomial.natDegree_mul ha_ne hq0]
        omega
  exact LinearEquiv.ofBijective
    { toFun := fun c => ⟨a * polyOfVec d c, hmem_mul _ (polyOfVec_degBounded d c),
          (hdvd_iff _).mpr ⟨polyOfVec d c, rfl⟩⟩
      map_add' := fun u v => by ext : 1; simp [mul_add]
      map_smul' := fun r u => by
        rcases zmod2_cases r with rfl | rfl <;> (ext : 1; simp) }
    ⟨fun u v huv => by
        have hmul : a * polyOfVec d u = a * polyOfVec d v := congr_arg Subtype.val huv
        exact polyOfVec_injective d (mul_left_cancel₀ ha_ne hmul),
     fun p => by
        rcases (hdvd_iff p.1).mp p.2.2 with ⟨q, hq_eq⟩
        have hq_db : degBounded d q := by
          rw [degBounded_iff]
          by_cases hq0 : q = 0
          · exact .inl hq0
          · right
            have hp_db := (degBounded_iff n p.1).mp p.2.1
            rcases hp_db with hp0 | hplt
            · exfalso; exact mul_ne_zero ha_ne hq0 (hq_eq ▸ hp0)
            · rw [hq_eq, Polynomial.natDegree_mul ha_ne hq0] at hplt
              omega
        rcases polyOfVec_surjective_degBounded d q hq_db with ⟨c, hc⟩
        exact ⟨c, Subtype.ext (by dsimp; rw [hc, ← hq_eq])⟩⟩

lemma finrank_ker_eq_gcd_natDegree (m : ℕ) :
    Module.finrank (ZMod 2) (LinearMap.ker (OMA.S_arxiv_2201_03452.M (m + 2)).mulVecLin) =
      (EuclideanDomain.gcd (f (m + 2)) (shift (f (m + 2)))).natDegree := by
  have e1 := kerEquivW m
  have e2 := kerToTarget m
  have e3 := vecToTarget (m + 2)
  have e := (e1.trans e2).trans e3.symm
  rw [e.finrank_eq, Module.finrank_fin_fun]

end OMA.Proof_arxiv_2201_03452

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_03452.main := by
  intro n hn
  rcases n with _ | _ | m
  · simp at hn
  · omega
  · change (m + 2) ^ 2 - (OMA.S_arxiv_2201_03452.M (m + 2)).rank = 2 at hn
    have hrk : (OMA.S_arxiv_2201_03452.M (m + 2)).rank =
        Module.finrank (ZMod 2) (LinearMap.range (OMA.S_arxiv_2201_03452.M (m + 2)).mulVecLin) := rfl
    have h1 := LinearMap.finrank_range_add_finrank_ker (OMA.S_arxiv_2201_03452.M (m + 2)).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, ← sq, ← hrk] at h1
    have hker : Module.finrank (ZMod 2)
        (LinearMap.ker (OMA.S_arxiv_2201_03452.M (m + 2)).mulVecLin) = 2 := by omega
    rw [OMA.Proof_arxiv_2201_03452.finrank_ker_eq_gcd_natDegree m] at hker
    exact OMA.Proof_arxiv_2201_03452.mod6_eq_5_of_gcd_deg2 (m + 2) hker
