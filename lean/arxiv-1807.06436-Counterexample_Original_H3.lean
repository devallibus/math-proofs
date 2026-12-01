import OMAReductions.R_arxiv_1807_06436_R1_H2_R1_H4_R1

-- Credit: @devallibus

/-!
# Formal Disproof of Original `OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3` at `m = 16` (`K_4 + 4 × 3`)

We construct the 16-vertex split-blowup graph `K16` (`K_4` on `{0, 1, 2, 3}` plus `3` false twins
for each of the `4` 3-element subsets of `{0, 1, 2, 3}`) and prove unconditionally in Lean 4 that
`K16` satisfies every hypothesis of `OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3` at `(m = 16, s = 4)`
(`δ(K16) = 3 ≥ 2`, `HasSaving K16 4`, `¬ HasSaving K16 5`, and `∀ v, HasSavingAvoid v K16 4`) while
violating `2 * e(K16) ≤ s * (m + 2) + 2` (`84 > 74`).

See `H4_complete_v2.lean` for the repaired reduction replacing `2 * e(K) ≤ s * (m + 2) + 2` with
the 6-capped degree-excess bound `∑ v, min 6 (deg_K(v) - (s - 2)) ≤ 2 * m + 2 * s + 2`.
-/

namespace OMA.CounterexampleH3

open SimpleGraph OMA.R_arxiv_1807_06436_R1_H2_R1 OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1

def adj16Bool (x y : Fin 16) : Bool :=
  (x.1 != y.1) &&
  ((decide (x.1 < 4) && decide (y.1 < 4)) ||
   (decide (x.1 < 4) && decide (4 ≤ y.1) && (x.1 != 3 - (y.1 - 4) / 3)) ||
   (decide (y.1 < 4) && decide (4 ≤ x.1) && (y.1 != 3 - (x.1 - 4) / 3)))

lemma adj16Bool_irrefl : ∀ x : Fin 16, adj16Bool x x = false := by decide

lemma adj16Bool_symm : ∀ x y : Fin 16, adj16Bool x y = adj16Bool y x := by decide

def K16 : SimpleGraph (Fin 16) where
  Adj x y := adj16Bool x y = true
  symm := ⟨fun x y h => by rwa [adj16Bool_symm] at h⟩
  loopless := ⟨fun x h => by rw [adj16Bool_irrefl] at h; cases h⟩

instance instDecK16 : DecidableRel K16.Adj :=
  fun x y => inferInstanceAs (Decidable (adj16Bool x y = true))

lemma k16_min_deg : ∀ x : Fin 16, 2 ≤ (Finset.univ.filter (K16.Adj x)).card := by decide

lemma k16_edges_gt :
    ¬ (2 * (((Finset.univ : Finset (Fin 16)) ×ˢ Finset.univ).filter
        (fun p => p.1 < p.2 ∧ K16.Adj p.1 p.2)).card ≤ 4 * (16 + 2) + 2) := by decide

lemma k16_outer_indep : ∀ x y : Fin 16, 4 ≤ x.1 → 4 ≤ y.1 → ¬ K16.Adj x y := by decide

lemma k16_outer_miss : ∀ u : Fin 16, 4 ≤ u.1 →
    ¬ K16.Adj ⟨3 - (u.1 - 4) / 3, by omega⟩ u := by decide

def B0 : Finset (Fin 16) := {0, 1, 2, 4, 5, 6}
def F0 : Finset (Sym2 (Fin 16)) := {s(4, 5), s(4, 6), s(5, 6)}

def B1 : Finset (Fin 16) := {0, 1, 3, 7, 8, 9}
def F1 : Finset (Sym2 (Fin 16)) := {s(7, 8), s(7, 9), s(8, 9)}

def B2 : Finset (Fin 16) := {0, 2, 3, 10, 11, 12}
def F2 : Finset (Sym2 (Fin 16)) := {s(10, 11), s(10, 12), s(11, 12)}

def B3 : Finset (Fin 16) := {1, 2, 3, 13, 14, 15}
def F3 : Finset (Sym2 (Fin 16)) := {s(13, 14), s(13, 15), s(14, 15)}

lemma B0_cov : ∀ u ∈ B0, ∀ v ∈ B0, u ≠ v → ¬ K16.Adj u v → s(u, v) ∈ F0 := by decide
lemma B1_cov : ∀ u ∈ B1, ∀ v ∈ B1, u ≠ v → ¬ K16.Adj u v → s(u, v) ∈ F1 := by decide
lemma B2_cov : ∀ u ∈ B2, ∀ v ∈ B2, u ≠ v → ¬ K16.Adj u v → s(u, v) ∈ F2 := by decide
lemma B3_cov : ∀ u ∈ B3, ∀ v ∈ B3, u ≠ v → ¬ K16.Adj u v → s(u, v) ∈ F3 := by decide

lemma B0_cards : 3 ≤ B0.card ∧ 4 + 2 = B0.card ∧ F0.card + 3 ≤ B0.card := by decide
lemma B1_cards : 3 ≤ B1.card ∧ 4 + 2 = B1.card ∧ F1.card + 3 ≤ B1.card := by decide
lemma B2_cards : 3 ≤ B2.card ∧ 4 + 2 = B2.card ∧ F2.card + 3 ≤ B2.card := by decide
lemma B3_cards : 3 ≤ B3.card ∧ 4 + 2 = B3.card ∧ F3.card + 3 ≤ B3.card := by decide

lemma avoid_witness : ∀ v : Fin 16,
    v ∉ B0 ∨ v ∉ B1 ∨ v ∉ B2 ∨ v ∉ B3 := by decide

abbrev IsElem16 (B : Finset (Fin 16)) (w : ℕ) : Prop :=
  (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin 16)), F.card + 3 ≤ B.card ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K16.Adj u v → s(u, v) ∈ F) ∨
  ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin 16), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
    ∀ i : Fin (k + 3), K16.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)

lemma k16_hasSaving4 :
    ∃ L : List (Finset (Fin 16) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem16 p.1 p.2) ∧ 4 ≤ (L.map Prod.snd).sum := by
  refine ⟨[(B0, 4)], List.pairwise_singleton _ _, ?_, by simp⟩
  intro p hp
  rw [List.mem_singleton] at hp; subst hp
  exact Or.inl ⟨B0_cards.1, B0_cards.2.1, F0, B0_cards.2.2, B0_cov⟩

lemma k16_oneRedundant4 :
    ∀ v : Fin 16, ∃ L : List (Finset (Fin 16) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, v ∉ p.1 ∧ IsElem16 p.1 p.2) ∧ 4 ≤ (L.map Prod.snd).sum := by
  intro v
  rcases avoid_witness v with h0 | h1 | h2 | h3
  · refine ⟨[(B0, 4)], List.pairwise_singleton _ _, ?_, by simp⟩
    intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨h0, Or.inl ⟨B0_cards.1, B0_cards.2.1, F0, B0_cards.2.2, B0_cov⟩⟩
  · refine ⟨[(B1, 4)], List.pairwise_singleton _ _, ?_, by simp⟩
    intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨h1, Or.inl ⟨B1_cards.1, B1_cards.2.1, F1, B1_cards.2.2, B1_cov⟩⟩
  · refine ⟨[(B2, 4)], List.pairwise_singleton _ _, ?_, by simp⟩
    intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨h2, Or.inl ⟨B2_cards.1, B2_cards.2.1, F2, B2_cards.2.2, B2_cov⟩⟩
  · refine ⟨[(B3, 4)], List.pairwise_singleton _ _, ?_, by simp⟩
    intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨h3, Or.inl ⟨B3_cards.1, B3_cards.2.1, F3, B3_cards.2.2, B3_cov⟩⟩

def Core16 : Finset (Fin 16) := {0, 1, 2, 3}

lemma core16_mem_iff (x : Fin 16) : x ∈ Core16 ↔ x.1 < 4 := by
  revert x; decide

lemma core16_card : Core16.card = 4 := by decide

lemma isElem16_core_bound {B : Finset (Fin 16)} {w : ℕ} (h : IsElem16 B w) :
    2 ≤ (B ∩ Core16).card ∧ (w ≤ (B ∩ Core16).card ∨ ((B ∩ Core16).card = 3 ∧ w = 4)) := by
  classical
  rcases h with ⟨hB3, hw, F, hFcard, hFcov⟩ | ⟨k, f, hfB, hw, hadj⟩
  · set BC := B ∩ Core16
    set BO := B \ Core16
    have hpart : BC.card + BO.card = B.card := by
      have hd : Disjoint BC BO := Finset.disjoint_left.mpr
        (fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
      have hu : BC ∪ BO = B := by
        ext x
        simp only [BC, BO, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hx : x ∈ Core16 <;> simp [hx]
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hBC_le4 : BC.card ≤ 4 :=
      core16_card ▸ Finset.card_le_card Finset.inter_subset_right
    let P_non := (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ ¬ K16.Adj p.1 p.2)
    have hP_le_F : P_non.card ≤ F.card := by
      have hinj : Set.InjOn (fun p : Fin 16 × Fin 16 => (s(p.1, p.2) : Sym2 (Fin 16))) P_non := by
        intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨a, b⟩ := sym2_pair_lt_inj (Finset.mem_filter.mp hp₁).2.1 (Finset.mem_filter.mp hp₂).2.1 heq
        exact Prod.ext a b
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card (fun e he => ?_)
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨huvB, hlt, hnadj⟩ := Finset.mem_filter.mp hp
      exact hFcov u (Finset.mem_product.mp huvB).1 v (Finset.mem_product.mp huvB).2 (ne_of_lt hlt) hnadj
    let P_oo := (BO ×ˢ BO).filter (fun p => p.1 < p.2)
    have hPoo_card : 2 * P_oo.card = BO.card * (BO.card - 1) := by
      have htot := two_mul_edges_add_compl_eq (⊥ : SimpleGraph (Fin 16)) BO
      have hemp : ((BO ×ˢ BO).filter (fun p => p.1 < p.2 ∧ (⊥ : SimpleGraph (Fin 16)).Adj p.1 p.2)) = ∅ := by
        ext p; simp
      have htop : ((BO ×ˢ BO).filter (fun p => p.1 < p.2 ∧ (⊥ : SimpleGraph (Fin 16))ᶜ.Adj p.1 p.2)) = P_oo := by
        ext ⟨u, v⟩
        simp only [P_oo, Finset.mem_filter, SimpleGraph.compl_adj, SimpleGraph.bot_adj, not_false_eq_true, and_true]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, ne_of_lt h2⟩⟩
      rw [hemp, Finset.card_empty, Nat.zero_add, htop] at htot
      exact htot
    have hPoo_sub : P_oo ⊆ P_non := by
      intro ⟨u, v⟩ hp
      obtain ⟨huvBO, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨huBO, hvBO⟩ := Finset.mem_product.mp huvBO
      have hu4 : 4 ≤ u.1 := Nat.not_lt.mp (fun hlt4 => (Finset.mem_sdiff.mp huBO).2 ((core16_mem_iff u).mpr hlt4))
      have hv4 : 4 ≤ v.1 := Nat.not_lt.mp (fun hlt4 => (Finset.mem_sdiff.mp hvBO).2 ((core16_mem_iff v).mpr hlt4))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp huBO).1, (Finset.mem_sdiff.mp hvBO).1⟩,
        hlt, k16_outer_indep u v hu4 hv4⟩
    by_cases hBC4 : BC.card = 4
    · have hBC_eq : BC = Core16 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [core16_card, hBC4])
      let missMap : Fin 16 → Fin 16 × Fin 16 := fun u =>
        (⟨3 - (u.1 - 4) / 3, by omega⟩, u)
      let P_co := BO.image missMap
      have hPco_card : P_co.card = BO.card := by
        refine Finset.card_image_of_injOn (fun u₁ _ u₂ _ heq => ?_)
        exact (Prod.mk.inj heq).2
      have hPco_sub : P_co ⊆ P_non := by
        intro p hp
        obtain ⟨u, huBO, rfl⟩ := Finset.mem_image.mp hp
        have hu4 : 4 ≤ u.1 := Nat.not_lt.mp (fun hlt4 => (Finset.mem_sdiff.mp huBO).2 ((core16_mem_iff u).mpr hlt4))
        have hc_in_Core : (⟨3 - (u.1 - 4) / 3, by omega⟩ : Fin 16) ∈ Core16 :=
          (core16_mem_iff _).mpr (by dsimp; omega)
        have hc_in_B : (⟨3 - (u.1 - 4) / 3, by omega⟩ : Fin 16) ∈ B := by
          have : (⟨3 - (u.1 - 4) / 3, by omega⟩ : Fin 16) ∈ BC := hBC_eq.symm ▸ hc_in_Core
          exact (Finset.mem_inter.mp this).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc_in_B, (Finset.mem_sdiff.mp huBO).1⟩, ?_, k16_outer_miss u hu4⟩
        exact Fin.mk_lt_mk.mpr (by omega)
      have hdisj_p : Disjoint P_oo P_co := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ hoo hco
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hco
        have ha_lt4 : a.1 < 4 := by have := (Prod.mk.inj heq).1; subst this; dsimp; omega
        have haBO := (Finset.mem_product.mp (Finset.mem_filter.mp hoo).1).1
        exact (Finset.mem_sdiff.mp haBO).2 ((core16_mem_iff a).mpr ha_lt4)
      have hunion_le : P_oo.card + P_co.card ≤ P_non.card := by
        rw [← Finset.card_union_of_disjoint hdisj_p]
        exact Finset.card_le_card (Finset.union_subset hPoo_sub hPco_sub)
      have hquad : BO.card * (BO.card - 1) + 2 * BO.card ≤ 2 * (4 + BO.card - 3) := by omega
      have hBO_le2 : BO.card ≤ 2 := by
        by_contra hgt2
        have hge3 : 3 ≤ BO.card := by omega
        have hmul : 3 * 2 ≤ BO.card * (BO.card - 1) := Nat.mul_le_mul hge3 (by omega)
        omega
      exact ⟨by omega, Or.inl (by omega)⟩
    · have hPoo_le : P_oo.card ≤ F.card := (Finset.card_le_card hPoo_sub).trans hP_le_F
      have hBO_le3 : BO.card ≤ 3 := by
        by_contra hgt3
        have hge4 : 4 ≤ BO.card := by omega
        have h1 : 4 * (BO.card - 1) ≤ BO.card * (BO.card - 1) := Nat.mul_le_mul_right _ hge4
        omega
      have hBC_ge2 : 2 ≤ BC.card := by
        by_contra hlt2
        rcases hBO : BO.card with _ | _ | _ | c
        · omega
        · omega
        · rw [hBO] at hPoo_card hpart; omega
        · have hc0 : c = 0 := by omega
          subst hc0
          rw [hBO] at hPoo_card hpart; omega
      by_cases hBC3 : BC.card = 3
      · by_cases hBO3 : BO.card = 3
        · exact ⟨hBC_ge2, Or.inr ⟨hBC3, by omega⟩⟩
        · exact ⟨hBC_ge2, Or.inl (by omega)⟩
      · have hBC2 : BC.card = 2 := by omega
        have hBO_le2 : BO.card ≤ 2 := by
          by_contra hgt2
          have hBO3 : BO.card = 3 := by omega
          rw [hBO3] at hPoo_card hpart
          omega
        exact ⟨hBC_ge2, Or.inl (by omega)⟩
  · let A : Finset (Fin (k + 3)) := Finset.univ.filter (fun i => 4 ≤ (f i).1)
    have hno_consec : ∀ i : Fin (k + 3), i ∈ A →
        (⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k + 3)) ∉ A := by
      intro i hiA hnxtA
      exact k16_outer_indep (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
        (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hnxtA).2 (hadj i)
    have h2A : 2 * A.card ≤ k + 3 :=
      cyclic_nonadj_card_le (by omega : 1 ≤ k + 3) A hno_consec
    let C_idx : Finset (Fin (k + 3)) := Finset.univ.filter (fun i => ¬ 4 ≤ (f i).1)
    have hpart_idx : A.card + C_idx.card = k + 3 := by
      have h := card_filter_add_card_filter_not_eq (Finset.univ : Finset (Fin (k + 3))) (fun i => 4 ≤ (f i).1)
      rwa [Finset.card_fin] at h
    have hC_map : C_idx.map f = B ∩ Core16 := by
      ext x
      rw [← hfB]
      simp only [C_idx, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, (core16_mem_iff (f i)).mpr (Nat.lt_of_not_le hi)⟩
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, Nat.not_le.mpr ((core16_mem_iff (f i)).mp hi), rfl⟩
    have hBC_eq_idx : (B ∩ Core16).card = C_idx.card := by rw [← hC_map, Finset.card_map]
    exact ⟨by omega, Or.inl (by omega)⟩

lemma foldr_inter_core_sub (L : List (Finset (Fin 16) × ℕ)) :
    L.foldr (fun p acc => (p.1 ∩ Core16) ∪ acc) ∅ ⊆ Core16 := by
  induction L with
  | nil => exact Finset.empty_subset _
  | cons hd tl ih =>
    simp only [List.foldr]
    exact Finset.union_subset Finset.inter_subset_right ih

lemma disjoint_foldr_inter_core (hd : Finset (Fin 16) × ℕ) (tl : List (Finset (Fin 16) × ℕ))
    (hdisj : ∀ q ∈ tl, Disjoint hd.1 q.1) :
    Disjoint (hd.1 ∩ Core16) (tl.foldr (fun p acc => (p.1 ∩ Core16) ∪ acc) ∅) := by
  induction tl with
  | nil => simp
  | cons b tl2 ih2 =>
    simp only [List.foldr, Finset.disjoint_union_right]
    exact ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj b List.mem_cons_self),
      ih2 (fun q hq => hdisj q (List.mem_cons_of_mem _ hq))⟩

lemma disj_core_sum_le_four (L : List (Finset (Fin 16) × ℕ))
    (hpw : L.Pairwise (fun a b => Disjoint a.1 b.1)) :
    (L.map (fun p => (p.1 ∩ Core16).card)).sum ≤ 4 := by
  have hsum_eq : (L.map (fun p => (p.1 ∩ Core16).card)).sum =
      (L.foldr (fun p acc => (p.1 ∩ Core16) ∪ acc) ∅).card := by
    induction L with
    | nil => simp
    | cons hd tl ih =>
      obtain ⟨hdisj_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
      simp only [List.map_cons, List.sum_cons, List.foldr]
      rw [Finset.card_union_of_disjoint (disjoint_foldr_inter_core hd tl hdisj_hd), ih hpw_tl]
  rw [hsum_eq]
  exact (Finset.card_le_card (foldr_inter_core_sub L)).trans (by rw [core16_card])

lemma k16_not_hasSaving5 :
    ¬ ∃ L : List (Finset (Fin 16) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem16 p.1 p.2) ∧ 5 ≤ (L.map Prod.snd).sum := by
  rintro ⟨L, hpw, hall, hsum5⟩
  have hcore_sum : (L.map (fun p => (p.1 ∩ Core16).card)).sum ≤ 4 :=
    disj_core_sum_le_four L hpw
  rcases L with _ | ⟨p₁, tl₁⟩
  · simp at hsum5
  · rcases tl₁ with _ | ⟨p₂, tl₂⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hcore_sum hsum5
      obtain ⟨_, hbd1⟩ := isElem16_core_bound (hall p₁ List.mem_cons_self)
      rcases hbd1 with hle | ⟨_, hw4⟩ <;> omega
    · rcases tl₂ with _ | ⟨p₃, tl₃⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hcore_sum hsum5
        obtain ⟨hge1, hbd1⟩ := isElem16_core_bound (hall p₁ List.mem_cons_self)
        obtain ⟨hge2, hbd2⟩ := isElem16_core_bound (hall p₂ (List.mem_cons_of_mem _ List.mem_cons_self))
        rcases hbd1 with h1 | ⟨hc3, _⟩ <;> rcases hbd2 with h2 | ⟨hd3, _⟩ <;> omega
      · simp only [List.map_cons, List.sum_cons] at hcore_sum
        have hge1 := (isElem16_core_bound (hall p₁ List.mem_cons_self)).1
        have hge2 := (isElem16_core_bound (hall p₂ (List.mem_cons_of_mem _ List.mem_cons_self))).1
        have hge3 := (isElem16_core_bound (hall p₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
        omega

theorem original_H3_false : ¬ OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3 := by
  intro h3
  have h := @h3 16 4 K16 instDecK16 (by omega) (by omega) (Or.inr k16_min_deg)
    k16_hasSaving4 k16_not_hasSaving5 k16_oneRedundant4
  exact k16_edges_gt h

end OMA.CounterexampleH3
