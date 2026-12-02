import OMAReductions.R_arxiv_1807_06436_R1_H2_R1_H4_R1

-- Credit: @devallibus

/-!
# Formal Disproof of `H3_v2` (`OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3`) via `K_{5,5,3}`

We construct the complete tripartite graph `K13 = K_{5,5,3}` on `Fin 13`
(parts `A = {0..4}`, `B = {5..9}`, `C = {10..12}`) and prove unconditionally in Lean 4 that
`K13` satisfies every hypothesis of `OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3` at `(m = 13, s = 7)`:
- `8 ≤ 13`, `2 ≤ 7`, and `∀ x, 2 ≤ deg(x)` (`δ(K13) = 8`),
- `HasSaving K13 7`, `¬ HasSaving K13 8`, and `∀ v, HasSavingAvoid v K13 7` (`1`-redundancy),

while strictly violating the 6-capped degree-excess bound:
`∑ v : Fin 13, min 6 (deg(v) - (7 - 2)) = 45 > 42 = 2 * 13 + 2 * 7 + 2`.

Note: `K_{5,5,3}` does NOT disprove Conjecture 1.2 of `arXiv:1807.06436` (`K13ᶜ = K_5 ⊔ K_5 ⊔ K_3`
has saving `t = 7`, giving `s + t = 14 ≥ 11`); rather, it proves that the standalone 6-capped
intermediate inequality `H3_v2` (without a regime restriction such as `2 * s ≤ m`) is false.
-/

namespace OMA.CounterexampleH3v2

open SimpleGraph OMA.R_arxiv_1807_06436_R1_H2_R1 OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1

def part13 (x : Fin 13) : ℕ :=
  if x.1 < 5 then 0 else if x.1 < 10 then 1 else 2

def adj13Bool (x y : Fin 13) : Bool :=
  part13 x != part13 y

lemma adj13Bool_irrefl : ∀ x : Fin 13, adj13Bool x x = false := by decide
lemma adj13Bool_symm : ∀ x y : Fin 13, adj13Bool x y = adj13Bool y x := by decide

def K13 : SimpleGraph (Fin 13) where
  Adj x y := adj13Bool x y = true
  symm := ⟨fun x y h => by rwa [adj13Bool_symm] at h⟩
  loopless := ⟨fun x h => by rw [adj13Bool_irrefl] at h; cases h⟩

instance instDecK13 : DecidableRel K13.Adj :=
  fun x y => inferInstanceAs (Decidable (adj13Bool x y = true))

lemma k13_min_deg : ∀ x : Fin 13, 2 ≤ (Finset.univ.filter (K13.Adj x)).card := by decide

lemma k13_f6_gt :
    ¬ (∑ v : Fin 13, min 6 ((Finset.univ.filter (K13.Adj v)).card - (7 - 2)) ≤
        2 * 13 + 2 * 7 + 2) := by decide

abbrev IsElem13 (B : Finset (Fin 13)) (w : ℕ) : Prop :=
  (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin 13)), F.card + 3 ≤ B.card ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K13.Adj u v → s(u, v) ∈ F) ∨
  ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin 13), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
    ∀ i : Fin (k + 3), K13.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)

/- ============================================================================
   PART 1: Explicit Weight-7 Packings Avoiding Every Vertex (`1`-Redundancy)
   ============================================================================ -/

def shiftA (i d : ℕ) : Fin 13 := ⟨(i + d) % 5, by omega⟩
def shiftB (i d : ℕ) : Fin 13 := ⟨5 + (i + d) % 5, by omega⟩

def B1_shift (i : Fin 5) : Finset (Fin 13) :=
  {shiftA i.1 1, shiftA i.1 2, shiftB i.1 1, shiftB i.1 2, 10, 11}
def F1_shift (i : Fin 5) : Finset (Sym2 (Fin 13)) :=
  {s(shiftA i.1 1, shiftA i.1 2), s(shiftB i.1 1, shiftB i.1 2), s((10 : Fin 13), (11 : Fin 13))}

def B2_shift (i : Fin 5) : Finset (Fin 13) :=
  {shiftA i.1 3, shiftA i.1 4, shiftB i.1 3, shiftB i.1 4, 12}
def F2_shift (i : Fin 5) : Finset (Sym2 (Fin 13)) :=
  {s(shiftA i.1 3, shiftA i.1 4), s(shiftB i.1 3, shiftB i.1 4)}

lemma shift_B1_ok : ∀ i : Fin 5,
    3 ≤ (B1_shift i).card ∧ 4 + 2 = (B1_shift i).card ∧ (F1_shift i).card + 3 ≤ (B1_shift i).card ∧
    ∀ u ∈ B1_shift i, ∀ v ∈ B1_shift i, u ≠ v → ¬ K13.Adj u v → s(u, v) ∈ F1_shift i := by decide

lemma shift_B2_ok : ∀ i : Fin 5,
    3 ≤ (B2_shift i).card ∧ 3 + 2 = (B2_shift i).card ∧ (F2_shift i).card + 3 ≤ (B2_shift i).card ∧
    ∀ u ∈ B2_shift i, ∀ v ∈ B2_shift i, u ≠ v → ¬ K13.Adj u v → s(u, v) ∈ F2_shift i := by decide

lemma shift_disj : ∀ i : Fin 5, Disjoint (B1_shift i) (B2_shift i) := by decide

lemma shift_avoids_A : ∀ i : Fin 5,
    (⟨i.1, by omega⟩ : Fin 13) ∉ B1_shift i ∧ (⟨i.1, by omega⟩ : Fin 13) ∉ B2_shift i := by decide

lemma shift_avoids_B : ∀ i : Fin 5,
    (⟨5 + i.1, by omega⟩ : Fin 13) ∉ B1_shift i ∧ (⟨5 + i.1, by omega⟩ : Fin 13) ∉ B2_shift i := by decide

def Bc (c : Fin 3) : Finset (Fin 13) :=
  {0, 1, 5, 6, ⟨10 + (c.1 + 1) % 3, by omega⟩, ⟨10 + (c.1 + 2) % 3, by omega⟩}
def Fc (c : Fin 3) : Finset (Sym2 (Fin 13)) :=
  {s((0 : Fin 13), (1 : Fin 13)), s((5 : Fin 13), (6 : Fin 13)),
   s(⟨10 + (c.1 + 1) % 3, by omega⟩, ⟨10 + (c.1 + 2) % 3, by omega⟩)}

def cyc6Fun : Fin 6 → Fin 13
  | 0 => 2
  | 1 => 7
  | 2 => 3
  | 3 => 8
  | 4 => 4
  | 5 => 9

lemma cyc6Fun_inj : Function.Injective cyc6Fun := by decide
def cyc6Emb : Fin 6 ↪ Fin 13 := ⟨cyc6Fun, cyc6Fun_inj⟩

def Bcyc6 : Finset (Fin 13) := Finset.univ.map cyc6Emb

lemma cyc6_adj : ∀ i : Fin 6,
    K13.Adj (cyc6Emb i) (cyc6Emb ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩) := by decide

lemma Bc_ok : ∀ c : Fin 3,
    3 ≤ (Bc c).card ∧ 4 + 2 = (Bc c).card ∧ (Fc c).card + 3 ≤ (Bc c).card ∧
    ∀ u ∈ Bc c, ∀ v ∈ Bc c, u ≠ v → ¬ K13.Adj u v → s(u, v) ∈ Fc c := by decide

lemma Bc_disj_cyc6 : ∀ c : Fin 3, Disjoint (Bc c) Bcyc6 := by decide

lemma Bc_avoids_C : ∀ c : Fin 3,
    (⟨10 + c.1, by omega⟩ : Fin 13) ∉ Bc c ∧ (⟨10 + c.1, by omega⟩ : Fin 13) ∉ Bcyc6 := by decide

lemma isElem_B1_shift (i : Fin 5) : IsElem13 (B1_shift i) 4 := by
  have h := shift_B1_ok i
  exact Or.inl ⟨h.1, h.2.1, F1_shift i, h.2.2.1, h.2.2.2⟩

lemma isElem_B2_shift (i : Fin 5) : IsElem13 (B2_shift i) 3 := by
  have h := shift_B2_ok i
  exact Or.inl ⟨h.1, h.2.1, F2_shift i, h.2.2.1, h.2.2.2⟩

lemma isElem_Bc (c : Fin 3) : IsElem13 (Bc c) 4 := by
  have h := Bc_ok c
  exact Or.inl ⟨h.1, h.2.1, Fc c, h.2.2.1, h.2.2.2⟩

lemma isElem_Bcyc6 : IsElem13 Bcyc6 3 :=
  Or.inr ⟨3, cyc6Emb, rfl, rfl, cyc6_adj⟩

lemma k13_hasSaving7 :
    ∃ L : List (Finset (Fin 13) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem13 p.1 p.2) ∧ 7 ≤ (L.map Prod.snd).sum := by
  refine ⟨[(B1_shift 0, 4), (B2_shift 0, 3)], ?_, ?_, by simp⟩
  · simp [shift_disj 0]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact isElem_B1_shift 0
    · exact isElem_B2_shift 0

lemma k13_oneRedundant7 :
    ∀ v : Fin 13, ∃ L : List (Finset (Fin 13) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, v ∉ p.1 ∧ IsElem13 p.1 p.2) ∧ 7 ≤ (L.map Prod.snd).sum := by
  intro v
  by_cases hv5 : v.1 < 5
  · let i : Fin 5 := ⟨v.1, hv5⟩
    have hv_eq : v = ⟨i.1, by omega⟩ := Fin.ext rfl
    have hav := shift_avoids_A i
    refine ⟨[(B1_shift i, 4), (B2_shift i, 3)], ?_, ?_, by simp⟩
    · simp [shift_disj i]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨hv_eq ▸ hav.1, isElem_B1_shift i⟩
      · exact ⟨hv_eq ▸ hav.2, isElem_B2_shift i⟩
  · by_cases hv10 : v.1 < 10
    · let i : Fin 5 := ⟨v.1 - 5, by omega⟩
      have hv_eq : v = ⟨5 + i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hav := shift_avoids_B i
      refine ⟨[(B1_shift i, 4), (B2_shift i, 3)], ?_, ?_, by simp⟩
      · simp [shift_disj i]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨hv_eq ▸ hav.1, isElem_B1_shift i⟩
        · exact ⟨hv_eq ▸ hav.2, isElem_B2_shift i⟩
    · let c : Fin 3 := ⟨v.1 - 10, by omega⟩
      have hv_eq : v = ⟨10 + c.1, by omega⟩ := Fin.ext (by dsimp [c]; omega)
      have hav := Bc_avoids_C c
      refine ⟨[(Bc c, 4), (Bcyc6, 3)], ?_, ?_, by simp⟩
      · simp [Bc_disj_cyc6 c]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨hv_eq ▸ hav.1, isElem_Bc c⟩
        · exact ⟨hv_eq ▸ hav.2, isElem_Bcyc6⟩

/- ============================================================================
   PART 2: Algebraic Upper Bound `¬ HasSaving K13 8`
   ============================================================================ -/

def A13 : Finset (Fin 13) := {0, 1, 2, 3, 4}
def B13 : Finset (Fin 13) := {5, 6, 7, 8, 9}
def C13 : Finset (Fin 13) := {10, 11, 12}

lemma A13_card : A13.card = 5 := by decide
lemma B13_card : B13.card = 5 := by decide
lemma C13_card : C13.card = 3 := by decide

lemma A13_indep : ∀ u ∈ A13, ∀ v ∈ A13, ¬ K13.Adj u v := by decide
lemma B13_indep : ∀ u ∈ B13, ∀ v ∈ B13, ¬ K13.Adj u v := by decide
lemma C13_indep : ∀ u ∈ C13, ∀ v ∈ C13, ¬ K13.Adj u v := by decide

lemma AB13_disj : Disjoint A13 B13 := by decide
lemma AC13_disj : Disjoint A13 C13 := by decide
lemma BC13_disj : Disjoint B13 C13 := by decide
lemma ABC13_cover : A13 ∪ B13 ∪ C13 = Finset.univ := by decide

lemma card_split_ABC (X : Finset (Fin 13)) :
    X.card = (X ∩ A13).card + (X ∩ B13).card + (X ∩ C13).card := by
  have h1 : X = (X ∩ A13) ∪ (X ∩ B13) ∪ (X ∩ C13) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    have hx : x ∈ A13 ∪ B13 ∪ C13 := by rw [ABC13_cover]; exact Finset.mem_univ x
    simp only [Finset.mem_union] at hx
    tauto
  have hd1 : Disjoint (X ∩ A13) (X ∩ B13) :=
    AB13_disj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd2 : Disjoint ((X ∩ A13) ∪ (X ∩ B13)) (X ∩ C13) :=
    Finset.disjoint_union_left.mpr
      ⟨AC13_disj.mono Finset.inter_subset_right Finset.inter_subset_right,
       BC13_disj.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  conv_lhs => rw [h1]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-- Number of unordered pairs in `S` embeds into `F` whenever `S` is an independent subset of `X`. -/
lemma indep_pairs_card_le (S : Finset (Fin 13)) (F : Finset (Sym2 (Fin 13)))
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ F) :
    (S.offDiag.image (fun p => s(p.1, p.2))).card ≤ F.card := by
  apply Finset.card_le_card
  intro e he
  rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
  rcases Finset.mem_offDiag.mp huv with ⟨hu, hv, hne⟩
  exact hcov u hu v hv hne

lemma card_offDiag_image_sym2 (S : Finset (Fin 13)) :
    2 * (S.offDiag.image (fun p => s(p.1, p.2))).card = S.card * (S.card - 1) := by
  have h1 : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [← h1]
  have hfib : ∀ e ∈ S.offDiag.image (fun p : Fin 13 × Fin 13 => s(p.1, p.2)),
      (S.offDiag.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    rcases Finset.mem_offDiag.mp huv with ⟨hu, hv, hne⟩
    have hfilt : S.offDiag.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hu, hv, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hv, hu, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfilt, Finset.card_pair]
    intro heq
    exact hne (Prod.mk.inj heq).1
  rw [Finset.card_eq_sum_card_image (fun p : Fin 13 × Fin 13 => s(p.1, p.2)) S.offDiag]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma sym2_image_disjoint {S T : Finset (Fin 13)} (hdisj : Disjoint S T) :
    Disjoint (S.offDiag.image (fun p => s(p.1, p.2)))
             (T.offDiag.image (fun p => s(p.1, p.2))) := by
  rw [Finset.disjoint_left]
  intro e heS heT
  rcases Finset.mem_image.mp heS with ⟨⟨u, v⟩, huv, rfl⟩
  rcases Finset.mem_image.mp heT with ⟨⟨a, b⟩, hab, heq⟩
  have hu : u ∈ S := (Finset.mem_offDiag.mp huv).1
  have ha : a ∈ T := (Finset.mem_offDiag.mp hab).1
  have hb : b ∈ T := (Finset.mem_offDiag.mp hab).2.1
  have : u ∈ s(a, b) := by rw [heq]; exact Sym2.mem_mk_left u v
  rcases Sym2.mem_iff.mp this with rfl | rfl
  · exact Finset.disjoint_left.mp hdisj hu ha
  · exact Finset.disjoint_left.mp hdisj hu hb

/-- Core structural lemma: every elementary block satisfies `2 * w ≤ |X| + |X ∩ C13|`,
    and equality with `|X ∩ C13| ≥ 1` forces `|X ∩ A13| = 2`, `|X ∩ B13| = 2`, and `|X ∩ C13| ≤ 2`. -/
lemma isElem13_bound {X : Finset (Fin 13)} {w : ℕ} (h : IsElem13 X w) :
    3 ≤ X.card ∧
    2 * w ≤ X.card + (X ∩ C13).card ∧
    (2 * w = X.card + (X ∩ C13).card → 0 < (X ∩ C13).card →
      (X ∩ A13).card = 2 ∧ (X ∩ B13).card = 2 ∧ (X ∩ C13).card ≤ 2) := by
  rcases h with ⟨hX3, hw, F, hFcard, hFcov⟩ | ⟨k, f, hfX, hw, _⟩
  · set XA := X ∩ A13
    set XB := X ∩ B13
    set XC := X ∩ C13
    set EA := XA.offDiag.image (fun p => s(p.1, p.2))
    set EB := XB.offDiag.image (fun p => s(p.1, p.2))
    set EC := XC.offDiag.image (fun p => s(p.1, p.2))
    have hEA_sub : EA ⊆ F := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      rcases Finset.mem_offDiag.mp huv with ⟨hu, hv, hne⟩
      exact hFcov u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hne
        (A13_indep u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)
    have hEB_sub : EB ⊆ F := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      rcases Finset.mem_offDiag.mp huv with ⟨hu, hv, hne⟩
      exact hFcov u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hne
        (B13_indep u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)
    have hEC_sub : EC ⊆ F := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      rcases Finset.mem_offDiag.mp huv with ⟨hu, hv, hne⟩
      exact hFcov u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hne
        (C13_indep u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)
    have hdAB : Disjoint EA EB :=
      sym2_image_disjoint (AB13_disj.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hdAC : Disjoint EA EC :=
      sym2_image_disjoint (AC13_disj.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hdBC : Disjoint EB EC :=
      sym2_image_disjoint (BC13_disj.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hsum_F : EA.card + EB.card + EC.card ≤ F.card := by
      have hsub : EA ∪ EB ∪ EC ⊆ F :=
        Finset.union_subset (Finset.union_subset hEA_sub hEB_sub) hEC_sub
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩),
          Finset.card_union_of_disjoint hdAB] at hc
      exact hc
    have hA : 2 * EA.card = XA.card * (XA.card - 1) := card_offDiag_image_sym2 XA
    have hB : 2 * EB.card = XB.card * (XB.card - 1) := card_offDiag_image_sym2 XB
    have hC : 2 * EC.card = XC.card * (XC.card - 1) := card_offDiag_image_sym2 XC
    have hsplit := card_split_ABC X
    set a := XA.card
    set b := XB.card
    set c := XC.card
    have hineq : a * (a - 1) + b * (b - 1) + c * (c - 1) + 6 ≤ 2 * (a + b + c) := by
      have h2 : 2 * (EA.card + EB.card + EC.card) ≤ 2 * F.card := Nat.mul_le_mul_left 2 hsum_F
      omega
    have hquad : ∀ x : ℕ, 2 * x ≤ x * (x - 1) + 2 := by
      intro x
      rcases x with _ | _ | _ | k
      · omega
      · omega
      · omega
      · change 2 * (k + 3) ≤ (k + 3) * (k + 2) + 2; nlinarith
    have hge3_quad : ∀ x : ℕ, 3 ≤ x → 2 * x ≤ x * (x - 1) := by
      intro x hx
      obtain ⟨k, rfl⟩ : ∃ k, x = k + 3 := ⟨x - 3, by omega⟩
      change 2 * (k + 3) ≤ (k + 3) * (k + 2); nlinarith
    have ha_le2 : a ≤ 2 := by
      by_contra hgt
      have hqa := hge3_quad a (by omega)
      have hqb := hquad b
      have hqc := hquad c
      omega
    have hb_le2 : b ≤ 2 := by
      by_contra hgt
      have hqb := hge3_quad b (by omega)
      have hqa := hquad a
      have hqc := hquad c
      omega
    have hc_le2 : c ≤ 2 := by
      by_contra hgt
      have hqc := hge3_quad c (by omega)
      have hqa := hquad a
      have hqb := hquad b
      omega
    refine ⟨hX3, by omega, fun heq _ => by omega⟩
  · have hcard : X.card = k + 3 := by
      rw [← hfX, Finset.card_map, Finset.card_fin]
    refine ⟨by omega, by omega, fun heq hc => by omega⟩

lemma list_map_sum_le {α : Type*} (L : List α) (f g : α → ℕ) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h hd List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

lemma list_map_sum_eq {α : Type*} (L : List α) (f g : α → ℕ) (h : ∀ x ∈ L, f x = g x) :
    (L.map f).sum = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h hd List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

lemma list_map_add_sum {α : Type*} (L : List α) (f g : α → ℕ) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; omega

lemma list_map_const_sum {α : Type*} (L : List α) (c : ℕ) :
    (L.map (fun _ => c)).sum = c * L.length := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

lemma list_map_sum_eq_tight {α : Type*} (L : List α) (f g : α → ℕ)
    (hle : ∀ x ∈ L, f x ≤ g x) (heq : (L.map f).sum = (L.map g).sum) :
    ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => intro _ hx; cases hx
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons] at heq
    have h1 := hle hd List.mem_cons_self
    have h2 := list_map_sum_le tl f g (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) (by omega) x hmem

lemma sum_card_inter_le_of_pairwise_disjoint (L : List (Finset (Fin 13) × ℕ))
    (hpw : L.Pairwise (fun a b => Disjoint a.1 b.1)) (T : Finset (Fin 13)) :
    (L.map (fun p => (p.1 ∩ T).card)).sum ≤ T.card := by
  have haux : ∀ (M : List (Finset (Fin 13) × ℕ)),
      M.Pairwise (fun a b => Disjoint a.1 b.1) →
      (M.map (fun p => (p.1 ∩ T).card)).sum = (M.foldr (fun p acc => (p.1 ∩ T) ∪ acc) ∅).card := by
    intro M hM
    induction M with
    | nil => simp
    | cons hd tl ih =>
      rcases List.pairwise_cons.mp hM with ⟨hdisj, htl⟩
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [ih htl, ← Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hmem : ∃ p ∈ tl, x ∈ p.1 ∩ T := by
        clear hM hdisj htl ih
        induction tl with
        | nil => simp at hx2
        | cons q qs iqs =>
          simp only [List.foldr_cons, Finset.mem_union] at hx2
          rcases hx2 with hq | hqs
          · exact ⟨q, List.mem_cons_self, hq⟩
          · obtain ⟨p, hp, hxp⟩ := iqs hqs
            exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
      obtain ⟨p, hp, hxp⟩ := hmem
      exact Finset.disjoint_left.mp (hdisj p hp) (Finset.mem_inter.mp hx1).1 (Finset.mem_inter.mp hxp).1
  rw [haux L hpw]
  apply Finset.card_le_card
  intro x hx
  induction L with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union] at hx
    rcases hx with h1 | h2
    · exact (Finset.mem_inter.mp h1).2
    · exact ih (List.pairwise_cons.mp hpw).2 h2

lemma sum_card_le_13 (L : List (Finset (Fin 13) × ℕ))
    (hpw : L.Pairwise (fun a b => Disjoint a.1 b.1)) :
    (L.map (fun p => p.1.card)).sum ≤ 13 := by
  have h := sum_card_inter_le_of_pairwise_disjoint L hpw Finset.univ
  simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h
  exact h

lemma k13_not_hasSaving8 :
    ¬ ∃ L : List (Finset (Fin 13) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem13 p.1 p.2) ∧ 8 ≤ (L.map Prod.snd).sum := by
  rintro ⟨L, hpw, hall, hsum8⟩
  have hpt : ∀ p ∈ L, 2 * p.2 ≤ p.1.card + (p.1 ∩ C13).card :=
    fun p hp => (isElem13_bound (hall p hp)).2.1
  have hsum_le : (L.map (fun p => 2 * p.2)).sum ≤
      (L.map (fun p => p.1.card)).sum + (L.map (fun p => (p.1 ∩ C13).card)).sum := by
    rw [← list_map_add_sum]
    exact list_map_sum_le L _ _ hpt
  have h2sum : (L.map (fun p => 2 * p.2)).sum = 2 * (L.map Prod.snd).sum := by
    clear hpw hall hsum8 hpt hsum_le
    induction L with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; omega
  have hcard13 := sum_card_le_13 L hpw
  have hC3 := sum_card_inter_le_of_pairwise_disjoint L hpw C13
  rw [C13_card] at hC3
  have hcard_eq : (L.map (fun p => p.1.card)).sum = 13 := by omega
  have hC_eq : (L.map (fun p => (p.1 ∩ C13).card)).sum = 3 := by omega
  have htight : ∀ p ∈ L, 2 * p.2 = p.1.card + (p.1 ∩ C13).card := by
    apply list_map_sum_eq_tight L (fun p => 2 * p.2) (fun p => p.1.card + (p.1 ∩ C13).card) hpt
    rw [list_map_add_sum]; omega
  let LC := L.filter (fun p => decide (0 < (p.1 ∩ C13).card))
  let LR := L.filter (fun p => decide ((p.1 ∩ C13).card = 0))
  have hpw_LC : LC.Pairwise (fun a b => Disjoint a.1 b.1) := hpw.filter _
  have hLC_props : ∀ p ∈ LC,
      (p.1 ∩ A13).card = 2 ∧ (p.1 ∩ B13).card = 2 ∧ (p.1 ∩ C13).card ≤ 2 ∧
      p.1.card = 4 + (p.1 ∩ C13).card := by
    intro p hp
    have hpL := (List.mem_filter.mp hp).1
    have hpC : 0 < (p.1 ∩ C13).card := of_decide_eq_true (List.mem_filter.mp hp).2
    have hbd := (isElem13_bound (hall p hpL)).2.2 (htight p hpL) hpC
    have hsp := card_split_ABC p.1
    omega
  have hsplit_sum : ∀ (f : Finset (Fin 13) × ℕ → ℕ),
      (L.map f).sum = (LC.map f).sum + (LR.map f).sum := by
    intro f
    dsimp only [LC, LR]
    clear hpw hall hsum8 hpt hsum_le h2sum hcard13 hC3 hcard_eq hC_eq htight hpw_LC hLC_props
    induction L with
    | nil => simp
    | cons hd tl ih =>
      by_cases h0 : 0 < (hd.1 ∩ C13).card
      · have hne : ¬ ((hd.1 ∩ C13).card = 0) := by omega
        simp only [List.filter_cons, decide_eq_true h0, decide_eq_false hne,
          ite_true, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
        omega
      · have heq0 : (hd.1 ∩ C13).card = 0 := by omega
        simp only [List.filter_cons, decide_eq_false h0, decide_eq_true heq0,
          ite_true, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
        omega
  have hLR_C : (LR.map (fun p => (p.1 ∩ C13).card)).sum = 0 := by
    rw [list_map_sum_eq LR (fun p => (p.1 ∩ C13).card) (fun _ => 0)
      (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2), list_map_const_sum]
    omega
  have hLC_C : (LC.map (fun p => (p.1 ∩ C13).card)).sum = 3 := by
    have h := hsplit_sum (fun p => (p.1 ∩ C13).card)
    omega
  have hLC_C_le : (LC.map (fun p => (p.1 ∩ C13).card)).sum ≤ 2 * LC.length := by
    rw [← list_map_const_sum LC 2]
    exact list_map_sum_le LC _ _ (fun p hp => (hLC_props p hp).2.2.1)
  have hLC_A : (LC.map (fun p => (p.1 ∩ A13).card)).sum = 2 * LC.length := by
    rw [list_map_sum_eq LC _ (fun _ => 2) (fun p hp => (hLC_props p hp).1), list_map_const_sum]
  have hLC_A_le : (LC.map (fun p => (p.1 ∩ A13).card)).sum ≤ 5 := by
    have h := sum_card_inter_le_of_pairwise_disjoint LC hpw_LC A13
    rwa [A13_card] at h
  have hLC_len : LC.length = 2 := by omega
  have hLC_card : (LC.map (fun p => p.1.card)).sum = 4 * LC.length + (LC.map (fun p => (p.1 ∩ C13).card)).sum := by
    rw [list_map_sum_eq LC (fun p => p.1.card) (fun p => 4 + (p.1 ∩ C13).card)
      (fun p hp => (hLC_props p hp).2.2.2), list_map_add_sum, list_map_const_sum]
  have hLR_card : (LR.map (fun p => p.1.card)).sum = 2 := by
    have h := hsplit_sum (fun p => p.1.card)
    omega
  cases hLR : LR with
  | nil => rw [hLR] at hLR_card; simp at hLR_card
  | cons q qs =>
    have hq_mem : q ∈ LR := by rw [hLR]; exact List.mem_cons_self
    have hq3 : 3 ≤ q.1.card := (isElem13_bound (hall q (List.mem_filter.mp hq_mem).1)).1
    rw [hLR] at hLR_card
    simp only [List.map_cons, List.sum_cons] at hLR_card
    omega

/-- Formal disproof of `OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3` (`H3_v2`). -/
theorem not_H3_v2 : ¬ OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3 := by
  intro h3
  have hbound := h3 13 7 K13 (by omega) (by omega) (Or.inr k13_min_deg)
    k13_hasSaving7 k13_not_hasSaving8 k13_oneRedundant7
  exact k13_f6_gt hbound

#print axioms not_H3_v2

end OMA.CounterexampleH3v2
