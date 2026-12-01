import OMAReductions.R_arxiv_1807_06436_R1_H2_R1

-- Credit: @devallibus

set_option autoImplicit false

namespace H4Proof

open SimpleGraph OMA.R_arxiv_1807_06436_R1_H2_R1

def IsElem {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
  ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
    ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def HasSaving {n : ℕ} (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, IsElem K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum

def HasSavingOn {n : ℕ} (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s : ℕ) : Prop :=
  ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ S ∧ IsElem K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum

lemma isElem_card_ge_three {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w : ℕ}
    (h : IsElem K B w) : 3 ≤ B.card := by
  rcases h with ⟨h3, _, _⟩ | ⟨k, f, rfl, _, _⟩
  · exact h3
  · rw [Finset.card_map, Finset.card_fin]; omega

lemma isElem_weight_add_two_le {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w : ℕ}
    (h : IsElem K B w) : w + 2 ≤ B.card := by
  rcases h with ⟨_, hw, _⟩ | ⟨k, f, rfl, rfl, _⟩
  · omega
  · rw [Finset.card_map, Finset.card_fin]; omega

lemma isElem_pos {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w : ℕ}
    (h : IsElem K B w) : 1 ≤ w := by
  rcases h with ⟨h3, hw, _⟩ | ⟨k, _, _, rfl, _⟩ <;> omega

lemma hasSavingOn_zero {n : ℕ} (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    HasSavingOn K S 0 :=
  ⟨[], List.Pairwise.nil, fun _ hp => False.elim (List.not_mem_nil hp), Nat.zero_le _⟩

lemma hasSavingOn_le_of_le {n : ℕ} {K : SimpleGraph (Fin n)} {S : Finset (Fin n)} {s₁ s₂ : ℕ}
    (hle : s₁ ≤ s₂) (h : HasSavingOn K S s₂) : HasSavingOn K S s₁ := by
  obtain ⟨L, hpw, hall, hsum⟩ := h
  exact ⟨L, hpw, hall, hle.trans hsum⟩

lemma hasSavingOn_mono {n : ℕ} {K : SimpleGraph (Fin n)} {S₁ S₂ : Finset (Fin n)} {s : ℕ}
    (hsub : S₁ ⊆ S₂) (h : HasSavingOn K S₁ s) : HasSavingOn K S₂ s := by
  obtain ⟨L, hpw, hall, hsum⟩ := h
  exact ⟨L, hpw, fun p hp => ⟨(hall p hp).1.trans hsub, (hall p hp).2⟩, hsum⟩

lemma hasSavingOn_disjUnion {n : ℕ} {K : SimpleGraph (Fin n)} {S₁ S₂ : Finset (Fin n)} {s₁ s₂ : ℕ}
    (hd : Disjoint S₁ S₂) (h₁ : HasSavingOn K S₁ s₁) (h₂ : HasSavingOn K S₂ s₂) :
    HasSavingOn K (S₁ ∪ S₂) (s₁ + s₂) := by
  obtain ⟨L₁, hpw₁, hall₁, hsum₁⟩ := h₁
  obtain ⟨L₂, hpw₂, hall₂, hsum₂⟩ := h₂
  refine ⟨L₁ ++ L₂, List.pairwise_append.mpr ⟨hpw₁, hpw₂, ?_⟩, ?_, ?_⟩
  · intro a ha b hb
    exact Disjoint.mono (hall₁ a ha).1 (hall₂ b hb).1 hd
  · intro p hp
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · exact ⟨(hall₁ p hp₁).1.trans Finset.subset_union_left, (hall₁ p hp₁).2⟩
    · exact ⟨(hall₂ p hp₂).1.trans Finset.subset_union_right, (hall₂ p hp₂).2⟩
  · rw [List.map_append, List.sum_append]
    omega

lemma hasSavingOn_univ_iff {n : ℕ} {K : SimpleGraph (Fin n)} {s : ℕ} :
    HasSavingOn K Finset.univ s ↔ HasSaving K s := by
  constructor
  · rintro ⟨L, hpw, hall, hsum⟩
    exact ⟨L, hpw, fun p hp => (hall p hp).2, hsum⟩
  · rintro ⟨L, hpw, hall, hsum⟩
    exact ⟨L, hpw, fun p hp => ⟨Finset.subset_univ _, hall p hp⟩, hsum⟩

lemma list_sum_card_le_of_pairwise_disjoint {n : ℕ} {L : List (Finset (Fin n) × ℕ)}
    {S : Finset (Fin n)} (hpw : L.Pairwise (fun a b => Disjoint a.1 b.1))
    (hsub : ∀ p ∈ L, p.1 ⊆ S) :
    (L.map (fun p => p.1.card)).sum ≤ S.card := by
  induction L generalizing S with
  | nil => simp
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    have hhdS : hd.1 ⊆ S := hsub hd List.mem_cons_self
    have htlS : ∀ p ∈ tl, p.1 ⊆ S \ hd.1 := by
      intro p hp
      have hpS := hsub p (List.mem_cons_of_mem hd hp)
      have hdisj := hpw.1 p hp
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hpS hx, Finset.disjoint_right.mp hdisj hx⟩
    have hih := ih hpw.2 htlS
    have hcard : (S \ hd.1).card + hd.1.card = S.card := by
      have h1 := Finset.card_sdiff_add_card_inter S hd.1
      rw [Finset.inter_eq_right.mpr hhdS] at h1
      exact h1
    simp only [List.map_cons, List.sum_cons]
    omega

lemma list_sum_snd_le_sum_card {n : ℕ} {K : SimpleGraph (Fin n)}
    {L : List (Finset (Fin n) × ℕ)} (hall : ∀ p ∈ L, IsElem K p.1 p.2) :
    (L.map Prod.snd).sum ≤ (L.map (fun p => p.1.card)).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have h1 := isElem_weight_add_two_le (hall hd List.mem_cons_self)
    have h2 := ih (fun p hp => hall p (List.mem_cons_of_mem hd hp))
    simp only [List.map_cons, List.sum_cons]
    omega

lemma hasSavingOn_le_card {n : ℕ} {K : SimpleGraph (Fin n)} {S : Finset (Fin n)} {s : ℕ}
    (h : HasSavingOn K S s) : s ≤ S.card := by
  obtain ⟨L, hpw, hall, hsum⟩ := h
  have hwle := list_sum_snd_le_sum_card (fun p hp => (hall p hp).2)
  have hcle := list_sum_card_le_of_pairwise_disjoint hpw (fun p hp => (hall p hp).1)
  omega

noncomputable def sigmaOn {n : ℕ} (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ := by
  classical
  exact ((Finset.range (S.card + 1)).filter (fun s => HasSavingOn K S s)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), hasSavingOn_zero K S⟩⟩

lemma hasSavingOn_sigmaOn {n : ℕ} (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    HasSavingOn K S (sigmaOn K S) := by
  classical
  unfold sigmaOn
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

lemma le_sigmaOn_of_hasSavingOn {n : ℕ} {K : SimpleGraph (Fin n)} {S : Finset (Fin n)} {s : ℕ}
    (h : HasSavingOn K S s) : s ≤ sigmaOn K S := by
  classical
  unfold sigmaOn
  refine Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h⟩)
  have := hasSavingOn_le_card h
  omega

lemma sigmaOn_mono {n : ℕ} {K : SimpleGraph (Fin n)} {S₁ S₂ : Finset (Fin n)}
    (hsub : S₁ ⊆ S₂) : sigmaOn K S₁ ≤ sigmaOn K S₂ :=
  le_sigmaOn_of_hasSavingOn (hasSavingOn_mono hsub (hasSavingOn_sigmaOn K S₁))

def edgesOn {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (B : Finset (Fin n)) : ℕ :=
  ((B ×ˢ B).filter (fun p => p.1 < p.2 ∧ K.Adj p.1 p.2)).card

lemma isElem_compl_of_edgesOn_le {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {B : Finset (Fin n)} (hB3 : 3 ≤ B.card) (hedges : edgesOn K B + 3 ≤ B.card) :
    IsElem Kᶜ B (B.card - 2) := by
  classical
  let P := (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ K.Adj p.1 p.2)
  let F : Finset (Sym2 (Fin n)) := P.image (fun p => s(p.1, p.2))
  have hF_le : F.card ≤ edgesOn K B := Finset.card_image_le
  refine Or.inl ⟨hB3, by omega, F, by omega, fun a ha b hb hab hnKc => ?_⟩
  have hadj : K.Adj a b := by
    by_contra hnK
    exact hnKc ((K.compl_adj a b).mpr ⟨hab, hnK⟩)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt, hadj⟩, rfl⟩
  · exact absurd rfl hab
  · rw [Sym2.eq_swap]
    exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt, hadj.symm⟩, rfl⟩

lemma hasSavingOn_single {n : ℕ} {K : SimpleGraph (Fin n)} {S B : Finset (Fin n)} {w : ℕ}
    (hBS : B ⊆ S) (hB : IsElem K B w) : HasSavingOn K S w := by
  refine ⟨[(B, w)], List.pairwise_singleton _ _, ?_, by simp⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨hBS, hB⟩

lemma two_le_deg_of_mem_isElem {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {B : Finset (Fin n)} {w : ℕ} (h : IsElem K B w) {x : Fin n} (hx : x ∈ B) :
    2 ≤ (B.filter (K.Adj x)).card := by
  classical
  rcases h with ⟨hB3, _, F, hFcard, hFmem⟩ | ⟨k, f, rfl, _, hadj⟩
  · by_contra hlt2
    have hle1 : (B.filter (K.Adj x)).card ≤ 1 := by omega
    have her_eq : (B.erase x).filter (K.Adj x) = B.filter (K.Adj x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hy⟩, hxy⟩; exact ⟨hy, hxy⟩
      · rintro ⟨hy, hxy⟩; exact ⟨⟨(K.ne_of_adj hxy).symm, hy⟩, hxy⟩
    set Nnon := (B.erase x).filter (fun v => ¬ K.Adj x v)
    have hpart := card_filter_add_card_filter_not_eq (B.erase x) (K.Adj x)
    change ((B.erase x).filter (K.Adj x)).card + Nnon.card = (B.erase x).card at hpart
    rw [her_eq, Finset.card_erase_of_mem hx] at hpart
    have hinj : Function.Injective (fun v : Fin n => (s(x, v) : Sym2 (Fin n))) := by
      intro v₁ v₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    have himg_card : (Nnon.image (fun v => s(x, v))).card = Nnon.card :=
      Finset.card_image_of_injective Nnon hinj
    have himg_sub : Nnon.image (fun v => s(x, v)) ⊆ F := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hv_er, hnv⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvx, hvB⟩ := Finset.mem_erase.mp hv_er
      exact hFmem x hx v hvB hvx.symm hnv
    have hFle : Nnon.card ≤ F.card := himg_card ▸ Finset.card_le_card himg_sub
    omega
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    let inext : Fin (k + 3) := ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let iprev : Fin (k + 3) := ⟨(i.1 + (k + 2)) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩
    have hadj_next : K.Adj (f i) (f inext) := hadj i
    have hprev_succ : (⟨(iprev.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k + 3)) = i := by
      ext
      dsimp [iprev]
      have hi := i.2
      by_cases h0 : i.1 = 0
      · rw [h0]
        simp [Nat.mod_eq_of_lt (by omega : k + 2 < k + 3)]
      · have hlt : i.1 - 1 < k + 3 := by omega
        have heq1 : i.1 + (k + 2) = (i.1 - 1) + (k + 3) := by omega
        rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have heq2 : i.1 - 1 + 1 = i.1 := by omega
        rw [heq2, Nat.mod_eq_of_lt hi]
    have hadj_prev : K.Adj (f i) (f iprev) := by
      have h := hadj iprev
      rw [hprev_succ] at h
      exact h.symm
    have hne_idx : inext ≠ iprev := by
      intro heq
      have hval : inext.1 = iprev.1 := congrArg Fin.val heq
      dsimp [inext, iprev] at hval
      have hi := i.2
      by_cases hi_last : i.1 = k + 2
      · rw [hi_last] at hval
        have h1 : (k + 2 + 1) % (k + 3) = 0 := Nat.mod_self (k + 3)
        have h2 : (k + 2 + (k + 2)) % (k + 3) = k + 1 := by
          have : k + 2 + (k + 2) = (k + 1) + (k + 3) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (i.1 + 1) % (k + 3) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hi0 : i.1 = 0
        · rw [hi0] at hval h1
          have h2 : (0 + (k + 2)) % (k + 3) = k + 2 := by
            rw [Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          omega
        · have h2 : (i.1 + (k + 2)) % (k + 3) = i.1 - 1 := by
            have : i.1 + (k + 2) = (i.1 - 1) + (k + 3) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
    have hne_val : f inext ≠ f iprev := fun h => hne_idx (f.injective h)
    have hsub : ({f inext, f iprev} : Finset (Fin n)) ⊆ (Finset.univ.map f).filter (K.Adj (f i)) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem f (Finset.mem_univ _), hadj_next⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem f (Finset.mem_univ _), hadj_prev⟩
    calc 2 = ({f inext, f iprev} : Finset (Fin n)).card := (Finset.card_pair hne_val).symm
      _ ≤ ((Finset.univ.map f).filter (K.Adj (f i))).card := Finset.card_le_card hsub

lemma sigmaOn_erase_eq_of_deg_le_one {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {S : Finset (Fin n)} {x : Fin n} (hdeg : (S.filter (K.Adj x)).card ≤ 1) :
    sigmaOn K (S.erase x) = sigmaOn K S := by
  apply le_antisymm (sigmaOn_mono (Finset.erase_subset x S))
  obtain ⟨L, hpw, hall, hsum⟩ := hasSavingOn_sigmaOn K S
  refine le_sigmaOn_of_hasSavingOn ⟨L, hpw, fun p hp => ⟨?_, (hall p hp).2⟩, hsum⟩
  intro y hy
  have hyS : y ∈ S := (hall p hp).1 hy
  refine Finset.mem_erase.mpr ⟨?_, hyS⟩
  rintro rfl
  have h2 := two_le_deg_of_mem_isElem K (hall p hp).2 hy
  have hsub : p.1.filter (K.Adj y) ⊆ S.filter (K.Adj y) :=
    Finset.filter_subset_filter _ (hall p hp).1
  have := Finset.card_le_card hsub
  omega

lemma isElem_map_of_comap {m n : ℕ} {K : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n)
    {B : Finset (Fin m)} {w : ℕ} (h : IsElem (K.comap f) B w) :
    IsElem K (B.map f) w := by
  classical
  rcases h with ⟨hB3, hw, F', hF'card, hF'mem⟩ | ⟨k, g, rfl, hw, hadj⟩
  · let F : Finset (Sym2 (Fin n)) := F'.image (Sym2.map f)
    have hcard : (B.map f).card = B.card := Finset.card_map f
    have hFle : F.card ≤ F'.card := Finset.card_image_le
    refine Or.inl ⟨by omega, by omega, F, by omega, fun u hu v hv huv hnadj => ?_⟩
    obtain ⟨i, hiB, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_map.mp hv
    have hij : i ≠ j := fun h => huv (congrArg f h)
    have hmem' : s(i, j) ∈ F' := hF'mem i hiB j hjB hij hnadj
    exact Finset.mem_image.mpr ⟨s(i, j), hmem', rfl⟩
  · refine Or.inr ⟨k, g.trans f, ?_, hw, fun i => hadj i⟩
    rw [Finset.map_map]

lemma hasSavingOn_of_hasSaving_comap {m n : ℕ} {K : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (f : Fin m ↪ Fin n) (hfS : ∀ i, f i ∈ S) {s : ℕ} (h : HasSaving (K.comap f) s) :
    HasSavingOn K S s := by
  obtain ⟨L, hpw, hall, hsum⟩ := h
  refine ⟨L.map (fun p => (p.1.map f, p.2)), ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hpw.imp ?_
    intro a b hd
    exact Finset.disjoint_map f |>.mpr hd
  · intro p hp
    obtain ⟨q, hqL, rfl⟩ := List.mem_map.mp hp
    refine ⟨?_, isElem_map_of_comap f (hall q hqL)⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hfS i
  · have hmap : (L.map (fun p => (p.1.map f, p.2))).map Prod.snd = L.map Prod.snd := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact hsum

lemma hasSaving_comap_of_hasSavingOn {m n : ℕ} {K : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (f : Fin m ↪ Fin n) (hmap : Finset.univ.map f = S) {s : ℕ} (h : HasSavingOn K S s) :
    HasSaving (K.comap f) s := by
  classical
  obtain ⟨L, hpw, hall, hsum⟩ := h
  let pullSet : Finset (Fin n) → Finset (Fin m) := fun B => Finset.univ.filter (fun i => f i ∈ B)
  have hpull_map : ∀ {B : Finset (Fin n)}, B ⊆ S → (pullSet B).map f = B := by
    intro B hBS
    ext x
    simp only [pullSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hfi, rfl⟩; exact hfi
    · intro hxB
      have hxS : x ∈ Finset.univ.map f := hmap.symm ▸ hBS hxB
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxS
      exact ⟨i, hxB, rfl⟩
  refine ⟨L.map (fun p => (pullSet p.1, p.2)), ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hpw.imp ?_
    intro a b hd
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [pullSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact Finset.disjoint_left.mp hd hi1 hi2
  · intro p hp
    obtain ⟨q, hqL, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hqS, hqElem⟩ := hall q hqL
    have hpcard : (pullSet q.1).card = q.1.card := by
      conv_rhs => rw [← hpull_map hqS, Finset.card_map]
    dsimp only
    rcases hqElem with ⟨h3, hw, F, hFcard, hFmem⟩ | ⟨k, g, hgB, hw, hadj⟩
    · let F' : Finset (Sym2 (Fin m)) :=
        Finset.univ.filter (fun e => Sym2.map f e ∈ F)
      have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
      have hF'le : F'.card ≤ F.card := by
        rw [← Finset.card_image_of_injective F' hinj]
        refine Finset.card_le_card ?_
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp he').2
      refine Or.inl ⟨by omega, by omega, F', by omega, fun i hi j hj hij hnadj => ?_⟩
      simp only [pullSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact hFmem (f i) hi (f j) hj (fun h => hij (f.injective h)) hnadj
    · have hgS : ∀ j : Fin (k + 3), g j ∈ Finset.univ.map f := by
        intro j
        rw [hmap]
        apply hqS
        rw [← hgB]
        exact Finset.mem_map_of_mem g (Finset.mem_univ j)
      let g' : Fin (k + 3) ↪ Fin m :=
        ⟨fun j => Classical.choose (Finset.mem_map.mp (hgS j)), by
          intro j₁ j₂ heq
          have h1 := (Classical.choose_spec (Finset.mem_map.mp (hgS j₁))).2
          have h2 := (Classical.choose_spec (Finset.mem_map.mp (hgS j₂))).2
          exact g.injective (h1.symm.trans ((congrArg f heq).trans h2))⟩
      have hfg' : ∀ j, f (g' j) = g j := fun j =>
        (Classical.choose_spec (Finset.mem_map.mp (hgS j))).2
      refine Or.inr ⟨k, g', ?_, hw, fun j => ?_⟩
      · apply Finset.map_injective f
        rw [hpull_map hqS, ← hgB, Finset.map_map]
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨j, (hfg' j).symm⟩
        · rintro ⟨j, rfl⟩; exact ⟨j, hfg' j⟩
      · change K.Adj (f (g' j)) (f (g' ⟨(j.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))
        rw [hfg', hfg']
        exact hadj j
  · have hmap_snd : (L.map (fun p => (pullSet p.1, p.2))).map Prod.snd = L.map Prod.snd := by
      rw [List.map_map]; rfl
    rw [hmap_snd]
    exact hsum

lemma comap_compl_eq {m n : ℕ} (K : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n) :
    (K.comap f)ᶜ = Kᶜ.comap f := by
  ext i j
  simp only [compl_adj, comap_adj]
  constructor
  · rintro ⟨hij, hn⟩
    exact ⟨fun h => hij (f.injective h), hn⟩
  · rintro ⟨hfij, hn⟩
    exact ⟨fun h => hfij (congrArg f h), hn⟩

/- ============================================================================
   SECTION 2: Almost-Universal Vertex Absorption (`deg_K(x) ≤ 1` Boosts in `Kᶜ`)
   ============================================================================ -/

lemma isElem_compl_insert_of_dense_of_deg_le_one {n : ℕ} (K : SimpleGraph (Fin n))
    [DecidableRel K.Adj] {B : Finset (Fin n)} {w : ℕ} {x : Fin n} (hx : x ∉ B)
    (hdeg : (B.filter (K.Adj x)).card ≤ 1)
    (hdense : 3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ Kᶜ.Adj u v → s(u, v) ∈ F) :
    IsElem Kᶜ (insert x B) (w + 1) := by
  classical
  obtain ⟨hB3, hw, F, hFcard, hFmem⟩ := hdense
  let E_x : Finset (Sym2 (Fin n)) := (B.filter (K.Adj x)).image (fun v => s(x, v))
  let F' : Finset (Sym2 (Fin n)) := F ∪ E_x
  have hEx_le : E_x.card ≤ 1 := Finset.card_image_le.trans hdeg
  have hF'_le : F'.card ≤ F.card + 1 := (Finset.card_union_le F E_x).trans (by omega)
  have hins_card : (insert x B).card = B.card + 1 := Finset.card_insert_of_notMem hx
  refine Or.inl ⟨by omega, by omega, F', by omega, fun u hu v hv huv hnKc => ?_⟩
  have hadj : K.Adj u v := by
    by_contra hnK
    exact hnKc ((K.compl_adj u v).mpr ⟨huv, hnK⟩)
  rcases Finset.mem_insert.mp hu with rfl | huB
  · rcases Finset.mem_insert.mp hv with rfl | hvB
    · exact absurd rfl huv
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvB, hadj⟩, rfl⟩)
  · rcases Finset.mem_insert.mp hv with rfl | hvB
    · rw [Sym2.eq_swap]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hadj.symm⟩, rfl⟩)
    · exact Finset.mem_union_left _ (hFmem u huB v hvB huv hnKc)

lemma rotate_cycle_emb {n L : ℕ} (hL : 3 ≤ L) (K : SimpleGraph (Fin n))
    (f : Fin L ↪ Fin n) (r : ℕ)
    (hadj : ∀ i : Fin L, K.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    ∃ g : Fin L ↪ Fin n,
      Finset.univ.map g = Finset.univ.map f ∧
      (∀ i : Fin L, g i = f ⟨(i.1 + r) % L, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ i : Fin L, K.Adj (g i) (g ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) := by
  have hLpos : 0 < L := by omega
  let shift : Fin L ↪ Fin L :=
    ⟨fun i => ⟨(i.1 + r) % L, Nat.mod_lt _ hLpos⟩, by
      intro i₁ i₂ heq
      have hval : (i₁.1 + r) % L = (i₂.1 + r) % L := congrArg Fin.val heq
      let r0 := r % L
      have hr0 : r0 < L := Nat.mod_lt r hLpos
      have hrmod : (i₁.1 + r0) % L = (i₂.1 + r0) % L := by
        dsimp [r0]; simpa [Nat.add_mod] using hval
      have hi1 : i₁.1 < L := i₁.2
      have hi2 : i₂.1 < L := i₂.2
      by_cases c1 : i₁.1 + r0 < L <;> by_cases c2 : i₂.1 + r0 < L
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hrmod
        exact Fin.ext (by omega)
      · have heq2 : i₂.1 + r0 = (i₂.1 + r0 - L) + L := by omega
        have hlt2 : i₂.1 + r0 - L < L := by omega
        rw [Nat.mod_eq_of_lt c1, heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hrmod
        omega
      · have heq1 : i₁.1 + r0 = (i₁.1 + r0 - L) + L := by omega
        have hlt1 : i₁.1 + r0 - L < L := by omega
        rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt c2] at hrmod
        omega
      · have heq1 : i₁.1 + r0 = (i₁.1 + r0 - L) + L := by omega
        have hlt1 : i₁.1 + r0 - L < L := by omega
        have heq2 : i₂.1 + r0 = (i₂.1 + r0 - L) + L := by omega
        have hlt2 : i₂.1 + r0 - L < L := by omega
        rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
            heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hrmod
        exact Fin.ext (by omega)⟩
  let g : Fin L ↪ Fin n := shift.trans f
  have hbij : Finset.univ.map shift = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]
  refine ⟨g, ?_, fun _ => rfl, fun i => ?_⟩
  · rw [← Finset.map_map, hbij]
  · change K.Adj (f (shift i)) (f (shift ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩))
    have hstep : shift ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩ =
        ⟨((shift i).1 + 1) % L, Nat.mod_lt _ hLpos⟩ := by
      apply Fin.ext
      dsimp [shift]
      calc ((i.1 + 1) % L + r) % L
          = ((i.1 + 1) + r) % L := Nat.mod_add_mod _ _ _
        _ = ((i.1 + r) + 1) % L := by ring_nf
        _ = ((i.1 + r) % L + 1) % L := (Nat.mod_add_mod _ _ _).symm
    rw [hstep]
    exact hadj (shift i)

lemma isElem_compl_insert_of_odd_cycle_of_deg_le_one {n m : ℕ} (K : SimpleGraph (Fin n))
    [DecidableRel K.Adj] {B : Finset (Fin n)} {x : Fin n} (hx : x ∉ B)
    (hdeg : (B.filter (K.Adj x)).card ≤ 1)
    (f : Fin (2 * m + 3) ↪ Fin n) (hB : Finset.univ.map f = B)
    (hadj : ∀ i : Fin (2 * m + 3),
      Kᶜ.Adj (f i) (f ⟨(i.1 + 1) % (2 * m + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    IsElem Kᶜ (insert x B) (m + 2) := by
  classical
  rcases m with _ | m'
  · have hBcard : B.card = 3 := by rw [← hB, Finset.card_map, Finset.card_fin]
    have hdense : 3 ≤ B.card ∧ 1 + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ Kᶜ.Adj u v → s(u, v) ∈ F := by
      refine ⟨by omega, by omega, ∅, by simp [hBcard], fun u hu v hv huv hnKc => ?_⟩
      exfalso
      rw [← hB] at hu hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
      have hij : i ≠ j := fun h => huv (congrArg f h)
      have ha01 : Kᶜ.Adj (f 0) (f 1) := by simpa using hadj 0
      have ha12 : Kᶜ.Adj (f 1) (f 2) := by simpa using hadj 1
      have ha20 : Kᶜ.Adj (f 2) (f 0) := by simpa using hadj 2
      fin_cases i <;> fin_cases j <;> simp_all [ha01.symm, ha12.symm, ha20.symm]
    exact isElem_compl_insert_of_dense_of_deg_le_one K hx hdeg hdense
  · let L := 2 * (m' + 1) + 3
    have hL5 : 5 ≤ L := by dsimp [L]; omega
    have hex_edge : ∃ r : Fin L,
        Kᶜ.Adj (f r) x ∧ Kᶜ.Adj x (f ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      have hx_ne : ∀ i : Fin L, f i ≠ x := by
        intro i hfx
        apply hx
        rw [← hB, ← hfx]
        exact Finset.mem_map_of_mem f (Finset.mem_univ i)
      by_cases hall : ∀ i : Fin L, ¬ K.Adj x (f i)
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · exact (K.compl_adj _ _).mpr ⟨hx_ne _, fun h => hall _ h.symm⟩
        · exact (K.compl_adj _ _).mpr ⟨(hx_ne _).symm, hall _⟩
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have honly : ∀ j : Fin L, j ≠ i₀ → ¬ K.Adj x (f j) := by
          intro j hj hxj
          have hfi₀ : f i₀ ∈ B.filter (K.Adj x) := by
            rw [Finset.mem_filter, ← hB]
            exact ⟨Finset.mem_map_of_mem f (Finset.mem_univ i₀), hi₀⟩
          have hfj : f j ∈ B.filter (K.Adj x) := by
            rw [Finset.mem_filter, ← hB]
            exact ⟨Finset.mem_map_of_mem f (Finset.mem_univ j), hxj⟩
          have hne_f : f j ≠ f i₀ := fun h => hj (f.injective h)
          have hpair : ({f j, f i₀} : Finset (Fin n)) ⊆ B.filter (K.Adj x) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hfj
            · rw [Finset.mem_singleton.mp hz']; exact hfi₀
          have h2 : 2 ≤ (B.filter (K.Adj x)).card := by
            rw [← Finset.card_pair hne_f]
            exact Finset.card_le_card hpair
          omega
        let r : Fin L := ⟨(i₀.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
        let r' : Fin L := ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
        have hr_ne : r ≠ i₀ := by
          intro heq
          have hv : (i₀.1 + 1) % L = i₀.1 := congrArg Fin.val heq
          have hi₀_lt : i₀.1 < L := i₀.2
          by_cases hlast : i₀.1 + 1 < L
          · rw [Nat.mod_eq_of_lt hlast] at hv; omega
          · have : i₀.1 + 1 = L := by omega
            rw [this, Nat.mod_self] at hv; omega
        have hr'_ne : r' ≠ i₀ := by
          intro heq
          have hv : ((i₀.1 + 1) % L + 1) % L = i₀.1 := congrArg Fin.val heq
          have hv2 : (i₀.1 + 2) % L = i₀.1 := by
            calc (i₀.1 + 2) % L = ((i₀.1 + 1) + 1) % L := by ring_nf
              _ = ((i₀.1 + 1) % L + 1) % L := (Nat.mod_add_mod _ _ _).symm
              _ = i₀.1 := hv
          have hi₀_lt : i₀.1 < L := i₀.2
          by_cases hlt : i₀.1 + 2 < L
          · rw [Nat.mod_eq_of_lt hlt] at hv2; omega
          · have heqL : i₀.1 + 2 = (i₀.1 + 2 - L) + L := by omega
            rw [heqL, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv2
            omega
        refine ⟨r, ?_, ?_⟩
        · exact (K.compl_adj _ _).mpr ⟨hx_ne r, fun h => honly r hr_ne h.symm⟩
        · exact (K.compl_adj _ _).mpr ⟨(hx_ne r').symm, honly r' hr'_ne⟩
    obtain ⟨r, hrx, hxr'⟩ := hex_edge
    obtain ⟨g, hg_map, hg_eq, hg_adj⟩ := rotate_cycle_emb (by omega : 3 ≤ L) Kᶜ f (r.1 + 1) hadj
    have hg0 : g ⟨0, by omega⟩ = f ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      rw [hg_eq]; congr 1; exact Fin.ext (by simp)
    have hglast : g ⟨L - 1, by omega⟩ = f r := by
      rw [hg_eq]; congr 1; apply Fin.ext; dsimp only
      have hr_lt : r.1 < L := r.2
      have hsum : L - 1 + (r.1 + 1) = r.1 + L := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
    have hg_not_x : ∀ i : Fin L, g i ≠ x := by
      intro i hgx
      apply hx
      rw [← hB, ← hg_map, ← hgx]
      exact Finset.mem_map_of_mem g (Finset.mem_univ i)
    let k' := 2 * (m' + 1) + 1
    have hk'3 : k' + 3 = L + 1 := rfl
    let cyc : Fin (k' + 3) ↪ Fin n :=
      ⟨fun i => if hi : i.1 < L then g ⟨i.1, hi⟩ else x, by
        intro i₁ i₂ heq
        dsimp at heq
        split_ifs at heq with h1 h2 h2
        · exact Fin.ext (Fin.mk.inj (g.injective heq))
        · exact absurd heq (hg_not_x _)
        · exact absurd heq.symm (hg_not_x _)
        · have : i₁.1 < k' + 3 := i₁.2; have : i₂.1 < k' + 3 := i₂.2; exact Fin.ext (by omega)⟩
    refine Or.inr ⟨k', cyc, ?_, by dsimp [k']; omega, fun i => ?_⟩
    · ext z
      rw [← hB, ← hg_map]
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 < L
        · rw [show cyc i = g ⟨i.1, hi⟩ from dif_pos hi]
          exact Or.inr ⟨⟨i.1, hi⟩, rfl⟩
        · rw [show cyc i = x from dif_neg hi]
          exact Or.inl rfl
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨⟨L, by omega⟩, dif_neg (Nat.lt_irrefl L)⟩
        · exact ⟨⟨j.1, by have : j.1 < L := j.2; omega⟩, dif_pos j.2⟩
    · by_cases hi1 : i.1 + 1 < L
      · have hiL : i.1 < L := by omega
        have hmod1 : (i.1 + 1) % (k' + 3) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hmodL : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hi1
        have hc1 : cyc i = g ⟨i.1, hiL⟩ := dif_pos hiL
        have hc2 : cyc ⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = g ⟨i.1 + 1, hi1⟩ := by
          have hidx : (⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k' + 3)) =
              ⟨i.1 + 1, by omega⟩ := Fin.ext hmod1
          rw [hidx]; exact dif_pos hi1
        rw [hc1, hc2]
        have hg_step := hg_adj ⟨i.1, hiL⟩
        have hidxL : (⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.1 + 1, hi1⟩ :=
          Fin.ext hmodL
        rwa [hidxL] at hg_step
      · by_cases hi2 : i.1 = L - 1
        · have hiL : i.1 < L := by omega
          have hmod1 : (i.1 + 1) % (k' + 3) = L := by
            have : i.1 + 1 = L := by omega
            rw [this]; exact Nat.mod_eq_of_lt (by omega)
          have hc1 : cyc i = f r :=
            (dif_pos hiL).trans ((congrArg g (Fin.ext hi2)).trans hglast)
          have hc2 : cyc ⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = x := by
            have hidx : (⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k' + 3)) =
                ⟨L, by omega⟩ := Fin.ext hmod1
            rw [hidx]; exact dif_neg (Nat.lt_irrefl L)
          rw [hc1, hc2]; exact hrx
        · have hi3 : i.1 = L := by have := i.2; omega
          have hniL : ¬ (i.1 < L) := by omega
          have hmod1 : (i.1 + 1) % (k' + 3) = 0 := by
            have : i.1 + 1 = k' + 3 := by omega
            rw [this, Nat.mod_self]
          have hc1 : cyc i = x := dif_neg hniL
          have hc2 : cyc ⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
              f ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
            have hidx : (⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k' + 3)) =
                ⟨0, Nat.succ_pos _⟩ := Fin.ext hmod1
            have hc0 : cyc ⟨0, Nat.succ_pos _⟩ = g ⟨0, by omega⟩ := rfl
            rw [hidx, hc0, hg0]
          rw [hc1, hc2]; exact hxr'

/- ============================================================================
   SECTION 3: Ore's Hamiltonian Cycle Theorem (`hasSaving_of_ore`)
   ============================================================================ -/

lemma ore_path_close_to_cycle {m ℓ : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hℓ2 : 2 ≤ ℓ) (hore : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v →
      m ≤ (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card)
    (p : Fin (ℓ + 1) ↪ Fin m) (hpAdj : ∀ i : Fin ℓ, H.Adj (p i.castSucc) (p i.succ))
    (h0_sub : Finset.univ.filter (H.Adj (p ⟨0, Nat.succ_pos _⟩)) ⊆ Finset.univ.map p)
    (hlast_sub : Finset.univ.filter (H.Adj (p (Fin.last ℓ))) ⊆ Finset.univ.map p) :
    ∃ g : Fin (ℓ + 1) ↪ Fin m, Finset.univ.map g = Finset.univ.map p ∧
      ∀ i : Fin (ℓ + 1), H.Adj (g i) (g ⟨(i.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  classical
  let p0 := p ⟨0, Nat.succ_pos _⟩
  let plast := p (Fin.last ℓ)
  by_cases hadj_end : H.Adj plast p0
  · refine ⟨p, rfl, fun i => ?_⟩
    by_cases hi : i.1 < ℓ
    · have hmod : (i.1 + 1) % (ℓ + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : p i = p (⟨i.1, hi⟩ : Fin ℓ).castSucc := rfl
      have h2 : p ⟨(i.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
          p (⟨i.1, hi⟩ : Fin ℓ).succ := congrArg p (Fin.ext hmod)
      rw [h1, h2]; exact hpAdj ⟨i.1, hi⟩
    · have hieq : i = Fin.last ℓ := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
      have hmod : (i.1 + 1) % (ℓ + 1) = 0 := by
        have : i.1 + 1 = ℓ + 1 := by have := i.2; omega
        rw [this, Nat.mod_self]
      have h2 : p ⟨(i.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ = p0 :=
        congrArg p (Fin.ext hmod)
      rw [h2, hieq]; exact hadj_end
  · have h0_ne_last : p0 ≠ plast := fun h => by
      have hv := congrArg Fin.val (p.injective h)
      simp only [Fin.val_last] at hv; omega
    have hn0_last : ¬ H.Adj p0 plast := fun h => hadj_end h.symm
    have hdeg_sum := hore p0 plast h0_ne_last hn0_last
    have hm_ge : ℓ + 1 ≤ m := by
      simpa using Fintype.card_le_of_injective p p.injective
    let I0 := (Finset.range ℓ).filter (fun i =>
      if hi : i < ℓ then H.Adj p0 (p ⟨i + 1, by omega⟩) else False)
    let I1 := (Finset.range ℓ).filter (fun i =>
      if hi : i < ℓ then H.Adj plast (p ⟨i, by omega⟩) else False)
    have hdeg0_le : (Finset.univ.filter (H.Adj p0)).card ≤ I0.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => if hx : x ∈ Finset.univ.map p then (Classical.choose (Finset.mem_map.mp hx)).1 - 1 else 0)
        (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      · dsimp only
        have hx_map : x ∈ Finset.univ.map p := h0_sub hx
        have hxp : H.Adj p0 x := (Finset.mem_filter.mp hx).2
        set j := Classical.choose (Finset.mem_map.mp hx_map)
        have hj_eq : p j = x := (Classical.choose_spec (Finset.mem_map.mp hx_map)).2
        have hj_ne0 : j.1 ≠ 0 := by
          intro h0
          have : p j = p0 := congrArg p (Fin.ext h0)
          exact H.ne_of_adj hxp (hj_eq.symm.trans this).symm
        have hj_sub_lt : j.1 - 1 < ℓ := by have := j.2; omega
        rw [dif_pos hx_map]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_sub_lt, ?_⟩
        rw [dif_pos hj_sub_lt]
        have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin (ℓ + 1)) = j := Fin.ext (by dsimp; omega)
        rw [hidx, hj_eq]; exact hxp
      · dsimp only at heq
        have hx1_map : x₁ ∈ Finset.univ.map p := h0_sub hx₁
        have hx2_map : x₂ ∈ Finset.univ.map p := h0_sub hx₂
        rw [dif_pos hx1_map, dif_pos hx2_map] at heq
        set j₁ := Classical.choose (Finset.mem_map.mp hx1_map)
        set j₂ := Classical.choose (Finset.mem_map.mp hx2_map)
        have hj1_eq : p j₁ = x₁ := (Classical.choose_spec (Finset.mem_map.mp hx1_map)).2
        have hj2_eq : p j₂ = x₂ := (Classical.choose_spec (Finset.mem_map.mp hx2_map)).2
        have hj1_ne0 : j₁.1 ≠ 0 := fun h0 =>
          H.ne_of_adj (Finset.mem_filter.mp hx₁).2 ((congrArg p (Fin.ext h0)).symm.trans hj1_eq)
        have hj2_ne0 : j₂.1 ≠ 0 := fun h0 =>
          H.ne_of_adj (Finset.mem_filter.mp hx₂).2 ((congrArg p (Fin.ext h0)).symm.trans hj2_eq)
        have hj_eq : j₁ = j₂ := Fin.ext (by omega)
        exact hj1_eq.symm.trans ((congrArg p hj_eq).trans hj2_eq)
    have hdeg1_le : (Finset.univ.filter (H.Adj plast)).card ≤ I1.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => if hx : x ∈ Finset.univ.map p then (Classical.choose (Finset.mem_map.mp hx)).1 else 0)
        (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      · dsimp only
        have hx_map : x ∈ Finset.univ.map p := hlast_sub hx
        have hxp : H.Adj plast x := (Finset.mem_filter.mp hx).2
        set j := Classical.choose (Finset.mem_map.mp hx_map)
        have hj_eq : p j = x := (Classical.choose_spec (Finset.mem_map.mp hx_map)).2
        have hj_lt : j.1 < ℓ := by
          have := j.2
          by_contra hge
          have hj_last : j = Fin.last ℓ := Fin.ext (by simp only [Fin.val_last]; omega)
          exact H.ne_of_adj hxp ((congrArg p hj_last).symm.trans hj_eq)
        rw [dif_pos hx_map]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩
        rw [dif_pos hj_lt]
        have hidx : (⟨j.1, by omega⟩ : Fin (ℓ + 1)) = j := Fin.ext rfl
        rw [hidx, hj_eq]; exact hxp
      · dsimp only at heq
        have hx1_map : x₁ ∈ Finset.univ.map p := hlast_sub hx₁
        have hx2_map : x₂ ∈ Finset.univ.map p := hlast_sub hx₂
        rw [dif_pos hx1_map, dif_pos hx2_map] at heq
        set j₁ := Classical.choose (Finset.mem_map.mp hx1_map)
        set j₂ := Classical.choose (Finset.mem_map.mp hx2_map)
        have hj1_eq : p j₁ = x₁ := (Classical.choose_spec (Finset.mem_map.mp hx1_map)).2
        have hj2_eq : p j₂ = x₂ := (Classical.choose_spec (Finset.mem_map.mp hx2_map)).2
        exact hj1_eq.symm.trans ((congrArg p (Fin.ext heq)).trans hj2_eq)
    have hunion_le : (I0 ∪ I1).card ≤ ℓ := by
      calc (I0 ∪ I1).card ≤ (Finset.range ℓ).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        _ = ℓ := Finset.card_range ℓ
    have hinter_pos : 0 < (I0 ∩ I1).card := by
      have hcard_ui := Finset.card_union_add_card_inter I0 I1
      omega
    obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp hinter_pos
    obtain ⟨hi0_I0, hi0_I1⟩ := Finset.mem_inter.mp hi₀_mem
    have hi0_lt : i₀ < ℓ := Finset.mem_range.mp (Finset.mem_filter.mp hi0_I0).1
    have hadj0 : H.Adj p0 (p ⟨i₀ + 1, by omega⟩) := by
      have h := (Finset.mem_filter.mp hi0_I0).2; rwa [dif_pos hi0_lt] at h
    have hadj1 : H.Adj plast (p ⟨i₀, by omega⟩) := by
      have h := (Finset.mem_filter.mp hi0_I1).2; rwa [dif_pos hi0_lt] at h
    let revMap : Fin (ℓ + 1) ↪ Fin (ℓ + 1) :=
      ⟨fun j => if j.1 ≤ i₀ then ⟨i₀ - j.1, by omega⟩ else j, by
        intro j₁ j₂ heq
        dsimp at heq
        split_ifs at heq with c1 c2 c2
        · have hv := Fin.mk.inj heq; exact Fin.ext (by omega)
        · have hv := Fin.mk.inj heq; omega
        · have hv := Fin.mk.inj heq; omega
        · exact heq⟩
    have hrev_bij : Finset.univ.map revMap = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]
    refine ⟨revMap.trans p, ?_, fun j => ?_⟩
    · rw [← Finset.map_map, hrev_bij]
    · change H.Adj (p (revMap j)) (p (revMap ⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩))
      by_cases hj1 : j.1 < i₀
      · have hj_le : j.1 ≤ i₀ := by omega
        have hj1_le : j.1 + 1 ≤ i₀ := by omega
        have hmod : (j.1 + 1) % (ℓ + 1) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hr1 : revMap j = ⟨i₀ - j.1, by omega⟩ := dif_pos hj_le
        have hr2 : revMap ⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
            ⟨i₀ - (j.1 + 1), by omega⟩ := by
          have hidx : (⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (ℓ + 1)) =
              ⟨j.1 + 1, by omega⟩ := Fin.ext hmod
          rw [hidx]; exact dif_pos hj1_le
        rw [hr1, hr2]
        have hstep := (hpAdj ⟨i₀ - (j.1 + 1), by omega⟩).symm
        have heq_idx : (⟨i₀ - (j.1 + 1), by omega⟩ : Fin ℓ).succ = ⟨i₀ - j.1, by omega⟩ :=
          Fin.ext (by change i₀ - (j.1 + 1) + 1 = i₀ - j.1; omega)
        rwa [heq_idx] at hstep
      · by_cases hj2 : j.1 = i₀
        · have hj_le : j.1 ≤ i₀ := by omega
          have hmod : (j.1 + 1) % (ℓ + 1) = i₀ + 1 := by
            rw [hj2]; exact Nat.mod_eq_of_lt (by omega)
          have hr1 : revMap j = ⟨0, Nat.succ_pos _⟩ :=
            (dif_pos hj_le).trans (Fin.ext (by dsimp; omega))
          have hr2 : revMap ⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
              ⟨i₀ + 1, by omega⟩ := by
            have hidx : (⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (ℓ + 1)) =
                ⟨i₀ + 1, by omega⟩ := Fin.ext hmod
            rw [hidx]
            exact dif_neg (show ¬ ((⟨i₀ + 1, by omega⟩ : Fin (ℓ + 1)).1 ≤ i₀) by dsimp; omega)
          rw [hr1, hr2]; exact hadj0
        · by_cases hj3 : j.1 < ℓ
          · have hnj_le : ¬ (j.1 ≤ i₀) := by omega
            have hnj1_le : ¬ ((⟨j.1 + 1, by omega⟩ : Fin (ℓ + 1)).1 ≤ i₀) := by dsimp; omega
            have hmod : (j.1 + 1) % (ℓ + 1) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hr1 : revMap j = (⟨j.1, hj3⟩ : Fin ℓ).castSucc := dif_neg hnj_le
            have hr2 : revMap ⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
                (⟨j.1, hj3⟩ : Fin ℓ).succ := by
              have hidx : (⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (ℓ + 1)) =
                  ⟨j.1 + 1, by omega⟩ := Fin.ext hmod
              rw [hidx]; exact dif_neg hnj1_le
            rw [hr1, hr2]; exact hpAdj ⟨j.1, hj3⟩
          · have hj_last : j.1 = ℓ := by have := j.2; omega
            have hnj_le : ¬ (j.1 ≤ i₀) := by omega
            have hmod : (j.1 + 1) % (ℓ + 1) = 0 := by
              rw [hj_last, Nat.mod_self]
            have hr1 : revMap j = Fin.last ℓ :=
              (dif_neg hnj_le).trans (Fin.ext (by simp only [Fin.val_last]; exact hj_last))
            have hr2 : revMap ⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
                ⟨i₀, by omega⟩ := by
              have hidx : (⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (ℓ + 1)) =
                  ⟨0, Nat.succ_pos _⟩ := Fin.ext hmod
              rw [hidx]
              apply Fin.ext
              change (if (0 : ℕ) ≤ i₀ then (⟨i₀ - 0, by omega⟩ : Fin (ℓ + 1)) else ⟨0, Nat.succ_pos _⟩).1 = i₀
              rw [if_pos (Nat.zero_le i₀)]
              rfl
            rw [hr1, hr2]; exact hadj1

lemma exists_ham_cycle_of_ore {m : ℕ} (hm : 3 ≤ m) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hore : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v →
      m ≤ (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card) :
    ∃ g : Fin m ↪ Fin m, Finset.univ.map g = Finset.univ ∧
      ∀ i : Fin m, H.Adj (g i) (g ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  classical
  have hex_path : ∀ ℓ : ℕ, ℓ < m → ∃ p : Fin (ℓ + 1) ↪ Fin m,
      ∀ i : Fin ℓ, H.Adj (p i.castSucc) (p i.succ) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _
      exact ⟨⟨fun _ => ⟨0, by omega⟩, fun i j _ => Fin.ext (by omega)⟩, fun i => Fin.elim0 i⟩
    | succ ℓ ih =>
      intro hℓ_lt
      obtain ⟨p, hpAdj⟩ := ih (by omega)
      by_contra hno_ext
      have hno_out_last : ∀ w : Fin m, w ∉ Finset.univ.map p → ¬ H.Adj (p (Fin.last ℓ)) w := by
        intro w hw hadjw
        let q : Fin (ℓ + 2) ↪ Fin m :=
          ⟨fun i => if hi : i.1 < ℓ + 1 then p ⟨i.1, hi⟩ else w, by
            intro i₁ i₂ heq
            dsimp at heq
            split_ifs at heq with h1 h2 h2
            · exact Fin.ext (Fin.mk.inj (p.injective heq))
            · exfalso; exact hw (heq ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            · exfalso; exact hw (heq.symm ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
        refine hno_ext ⟨q, fun i => ?_⟩
        by_cases hi : i.1 < ℓ
        · have hi1 : i.1 < ℓ + 1 := by omega
          have hi2 : i.1 + 1 < ℓ + 1 := by omega
          have hq1 : q i.castSucc = p ⟨i.1, hi1⟩ := dif_pos hi1
          have hq2 : q i.succ = p ⟨i.1 + 1, hi2⟩ := dif_pos hi2
          rw [hq1, hq2]; exact hpAdj ⟨i.1, hi⟩
        · have hieq : i.1 = ℓ := by have := i.2; omega
          have hi1 : i.1 < ℓ + 1 := by omega
          have hi2 : ¬ (i.1 + 1 < ℓ + 1) := by omega
          have hq1 : q i.castSucc = p (Fin.last ℓ) :=
            (dif_pos hi1).trans (congrArg p (Fin.ext hieq))
          have hq2 : q i.succ = w := dif_neg hi2
          rw [hq1, hq2]; exact hadjw
      have hno_out_zero : ∀ w : Fin m, w ∉ Finset.univ.map p →
          ¬ H.Adj (p ⟨0, Nat.succ_pos _⟩) w := by
        intro w hw hadjw
        let q : Fin (ℓ + 2) ↪ Fin m :=
          ⟨fun i => if hi : i.1 = 0 then w else p ⟨i.1 - 1, by have := i.2; omega⟩, by
            intro i₁ i₂ heq
            dsimp at heq
            split_ifs at heq with h1 h2 h2
            · exact Fin.ext (by omega)
            · exfalso; exact hw (heq.symm ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            · exfalso; exact hw (heq ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            · have hv := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)⟩
        refine hno_ext ⟨q, fun i => ?_⟩
        by_cases hi0 : i.1 = 0
        · have hq1 : q i.castSucc = w := dif_pos hi0
          have hq2_step : q i.succ = p ⟨i.succ.1 - 1, by have := i.succ.2; omega⟩ := rfl
          have hq2 : q i.succ = p ⟨0, Nat.succ_pos _⟩ :=
            hq2_step.trans (congrArg p (Fin.ext (by change i.1 + 1 - 1 = 0; omega)))
          rw [hq1, hq2]; exact hadjw.symm
        · have hq1 : q i.castSucc = (p (⟨i.1 - 1, by have := i.2; omega⟩ : Fin ℓ).castSucc) :=
            dif_neg (show ¬ (i.castSucc.1 = 0) from hi0)
          have hq2_step : q i.succ = p ⟨i.succ.1 - 1, by have := i.succ.2; omega⟩ := rfl
          have hq2 : q i.succ = (p (⟨i.1 - 1, by have := i.2; omega⟩ : Fin ℓ).succ) :=
            hq2_step.trans (congrArg p (Fin.ext (by change i.1 + 1 - 1 = i.1 - 1 + 1; omega)))
          rw [hq1, hq2]
          exact hpAdj ⟨i.1 - 1, by have := i.2; omega⟩
      have hex_out : ∃ w : Fin m, w ∉ Finset.univ.map p := by
        have hlt_card : (Finset.univ.map p).card < (Finset.univ : Finset (Fin m)).card := by
          rw [Finset.card_map, Finset.card_fin, Finset.card_fin]; omega
        exact Finset.exists_mem_notMem_of_card_lt_card hlt_card |> fun ⟨w, _, hw⟩ => ⟨w, hw⟩
      obtain ⟨w₀, hw₀⟩ := hex_out
      rcases ℓ with _ | ℓ'
      · have hp0_empty : Finset.univ.filter (H.Adj (p ⟨0, Nat.succ_pos _⟩)) = ∅ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hadj
          by_cases hzp : z ∈ Finset.univ.map p
          · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hzp
            have hj0 : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by have := j.2; omega)
            rw [hj0] at hadj
            exact H.ne_of_adj hadj rfl
          · exact hno_out_zero z hzp hadj
        have hp0w_ne : p ⟨0, Nat.succ_pos _⟩ ≠ w₀ := fun h =>
          hw₀ (h ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
        have hdeg_sum := hore _ w₀ hp0w_ne (hno_out_zero w₀ hw₀)
        rw [hp0_empty, Finset.card_empty, Nat.zero_add] at hdeg_sum
        have hw_sub : Finset.univ.filter (H.Adj w₀) ⊆ (Finset.univ : Finset (Fin m)).erase w₀ := by
          intro z hz
          exact Finset.mem_erase.mpr ⟨(H.ne_of_adj (Finset.mem_filter.mp hz).2).symm, Finset.mem_univ z⟩
        have hw_le : (Finset.univ.filter (H.Adj w₀)).card ≤ m - 1 := by
          calc (Finset.univ.filter (H.Adj w₀)).card
              ≤ ((Finset.univ : Finset (Fin m)).erase w₀).card := Finset.card_le_card hw_sub
            _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_fin]
        omega
      · rcases ℓ' with _ | ℓ''
        · -- ℓ = 1 (path of 2 vertices)
          have h0_le1 : (Finset.univ.filter (H.Adj (p ⟨0, Nat.succ_pos _⟩))).card ≤ 1 := by
            have hsub : Finset.univ.filter (H.Adj (p ⟨0, Nat.succ_pos _⟩)) ⊆ {p ⟨1, by omega⟩} := by
              intro z hz
              have hadj := (Finset.mem_filter.mp hz).2
              by_cases hzp : z ∈ Finset.univ.map p
              · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hzp
                have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.2; omega
                rcases hj with hj0 | hj1
                · exfalso; exact H.ne_of_adj hadj (congrArg p (Fin.ext hj0)).symm
                · exact Finset.mem_singleton.mpr (congrArg p (Fin.ext hj1))
              · exfalso; exact hno_out_zero z hzp hadj
            exact (Finset.card_le_card hsub).trans (by simp)
          have hw_le : (Finset.univ.filter (H.Adj w₀)).card ≤ m - 3 := by
            have hsub : Finset.univ.filter (H.Adj w₀) ⊆
                (((Finset.univ : Finset (Fin m)).erase w₀).erase (p ⟨0, Nat.succ_pos _⟩)).erase
                  (p ⟨1, by omega⟩) := by
              intro z hz
              have hadj := (Finset.mem_filter.mp hz).2
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ z⟩⟩⟩
              · rintro rfl; exact hno_out_last w₀ hw₀ hadj.symm
              · rintro rfl; exact hno_out_zero w₀ hw₀ hadj.symm
              · exact (H.ne_of_adj hadj).symm
            have hne0w : p ⟨0, Nat.succ_pos _⟩ ≠ w₀ := fun h =>
              hw₀ (h ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            have hne1w : p ⟨1, by omega⟩ ≠ w₀ := fun h =>
              hw₀ (h ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            have hne10 : p ⟨1, by omega⟩ ≠ p ⟨0, Nat.succ_pos _⟩ := fun h => by
              have := Fin.mk.inj (p.injective h); omega
            calc (Finset.univ.filter (H.Adj w₀)).card
                ≤ ((((Finset.univ : Finset (Fin m)).erase w₀).erase (p ⟨0, Nat.succ_pos _⟩)).erase
                    (p ⟨1, by omega⟩)).card := Finset.card_le_card hsub
              _ = m - 3 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne10, Finset.mem_erase.mpr ⟨hne1w, Finset.mem_univ _⟩⟩),
                      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0w, Finset.mem_univ _⟩),
                      Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_fin]
                  omega
          have hp0w_ne : p ⟨0, Nat.succ_pos _⟩ ≠ w₀ := fun h =>
            hw₀ (h ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
          have hdeg_sum := hore _ w₀ hp0w_ne (hno_out_zero w₀ hw₀)
          omega
        · -- ℓ = ℓ'' + 2 ≥ 2: close path to cycle g on map p, then extend from any edge to outside!
          let L := (ℓ'' + 2) + 1
          have hL3 : 3 ≤ L := by dsimp [L]; omega
          have h0_sub : Finset.univ.filter (H.Adj (p ⟨0, Nat.succ_pos _⟩)) ⊆ Finset.univ.map p := by
            intro z hz
            by_contra hnz
            exact hno_out_zero z hnz (Finset.mem_filter.mp hz).2
          have hlast_sub : Finset.univ.filter (H.Adj (p (Fin.last (ℓ'' + 2)))) ⊆ Finset.univ.map p := by
            intro z hz
            by_contra hnz
            exact hno_out_last z hnz (Finset.mem_filter.mp hz).2
          obtain ⟨g, hg_map, hg_cyc⟩ :=
            ore_path_close_to_cycle H (by omega : 2 ≤ ℓ'' + 2) hore p hpAdj h0_sub hlast_sub
          have hw₀_ng : w₀ ∉ Finset.univ.map g := hg_map.symm ▸ hw₀
          -- Either some vertex of g has a neighbor outside map g (giving path of length L + 1),
          -- or g0 and w0 violate Ore!
          by_cases hex_cross : ∃ (r : Fin L) (w : Fin m), w ∉ Finset.univ.map g ∧ H.Adj (g r) w
          · obtain ⟨r, w, hw_ng, hrw⟩ := hex_cross
            obtain ⟨g', hg'_map, hg'_eq, hg'_adj⟩ :=
              rotate_cycle_emb hL3 H g (r.1 + 1) hg_cyc
            have hg'_last : g' ⟨L - 1, by omega⟩ = g r := by
              rw [hg'_eq]; congr 1; apply Fin.ext; dsimp only
              have hr_lt : r.1 < L := r.2
              have h1 : L - 1 + (r.1 + 1) = r.1 + L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
            have hw_ng' : w ∉ Finset.univ.map g' := hg'_map.symm ▸ hw_ng
            let q : Fin (L + 1) ↪ Fin m :=
              ⟨fun i => if hi : i.1 < L then g' ⟨i.1, hi⟩ else w, by
                intro i₁ i₂ heq
                dsimp at heq
                split_ifs at heq with h1 h2 h2
                · exact Fin.ext (Fin.mk.inj (g'.injective heq))
                · exfalso; exact hw_ng' (heq ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _))
                · exfalso; exact hw_ng' (heq.symm ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _))
                · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
            refine hno_ext ⟨q, fun i => ?_⟩
            by_cases hi : i.1 + 1 < L
            · have hiL : i.1 < L := by omega
              have hq1 : q i.castSucc = g' ⟨i.1, hiL⟩ := dif_pos hiL
              have hq2 : q i.succ = g' ⟨i.1 + 1, hi⟩ := dif_pos hi
              rw [hq1, hq2]
              have hst := hg'_adj ⟨i.1, hiL⟩
              have hmod : (⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.1 + 1, hi⟩ :=
                Fin.ext (Nat.mod_eq_of_lt hi)
              rwa [hmod] at hst
            · have hieq : i.1 = L - 1 := by have := i.2; omega
              have hiL : i.1 < L := by omega
              have hni2 : ¬ (i.1 + 1 < L) := by omega
              have hq1 : q i.castSucc = g r :=
                (dif_pos hiL).trans ((congrArg g' (Fin.ext hieq)).trans hg'_last)
              have hq2 : q i.succ = w := dif_neg hni2
              rw [hq1, hq2]; exact hrw
          · push Not at hex_cross
            let g0 := g ⟨0, by omega⟩
            have hg0w_ne : g0 ≠ w₀ := fun h =>
              hw₀_ng (h ▸ Finset.mem_map_of_mem g (Finset.mem_univ _))
            have hng0w : ¬ H.Adj g0 w₀ := hex_cross ⟨0, by omega⟩ w₀ hw₀_ng
            have hdeg_g0 : (Finset.univ.filter (H.Adj g0)).card ≤ L - 1 := by
              have hsub : Finset.univ.filter (H.Adj g0) ⊆ (Finset.univ.map g).erase g0 := by
                intro z hz
                have hadj := (Finset.mem_filter.mp hz).2
                refine Finset.mem_erase.mpr ⟨(H.ne_of_adj hadj).symm, ?_⟩
                by_contra hnz
                exact hex_cross ⟨0, by omega⟩ z hnz hadj
              calc (Finset.univ.filter (H.Adj g0)).card
                  ≤ ((Finset.univ.map g).erase g0).card := Finset.card_le_card hsub
                _ = L - 1 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_map_of_mem g (Finset.mem_univ _)),
                        Finset.card_map, Finset.card_fin]
            have hdeg_w0 : (Finset.univ.filter (H.Adj w₀)).card ≤ m - L - 1 := by
              have hsub : Finset.univ.filter (H.Adj w₀) ⊆
                  ((Finset.univ : Finset (Fin m)) \ Finset.univ.map g).erase w₀ := by
                intro z hz
                have hadj := (Finset.mem_filter.mp hz).2
                refine Finset.mem_erase.mpr ⟨(H.ne_of_adj hadj).symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩⟩
                intro hzg
                obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hzg
                exact hex_cross r w₀ hw₀_ng hadj.symm
              have hsdiff_card : ((Finset.univ : Finset (Fin m)) \ Finset.univ.map g).card = m - L := by
                have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) (Finset.univ.map g)
                rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_fin,
                    Finset.card_map, Finset.card_fin] at h1
                omega
              calc (Finset.univ.filter (H.Adj w₀)).card
                  ≤ (((Finset.univ : Finset (Fin m)) \ Finset.univ.map g).erase w₀).card :=
                      Finset.card_le_card hsub
                _ = m - L - 1 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, hw₀_ng⟩), hsdiff_card]
            have hdeg_sum := hore g0 w₀ hg0w_ne hng0w
            omega
  obtain ⟨p, hpAdj⟩ := hex_path (m - 1) (by omega)
  have hm_eq : m - 1 + 1 = m := by omega
  -- Transport p along m - 1 + 1 = m
  have hp_map_univ : Finset.univ.map p = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]; omega
  obtain ⟨g, hg_map, hg_cyc⟩ := ore_path_close_to_cycle H (by omega : 2 ≤ m - 1) hore p hpAdj
    (by rw [hp_map_univ]; exact Finset.subset_univ _)
    (by rw [hp_map_univ]; exact Finset.subset_univ _)
  rw [hp_map_univ] at hg_map
  let castEmb : Fin m ↪ Fin (m - 1 + 1) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hcast_bij : Finset.univ.map castEmb = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]; omega
  refine ⟨castEmb.trans g, ?_, fun i => ?_⟩
  · rw [← Finset.map_map, hcast_bij, hg_map]
  · have hmod_lt : (i.1 + 1) % m < m - 1 + 1 := by
      have : (i.1 + 1) % m < m := Nat.mod_lt _ (by omega)
      omega
    change H.Adj (g ⟨i.1, by omega⟩) (g ⟨(i.1 + 1) % m, hmod_lt⟩)
    have hst := hg_cyc ⟨i.1, by omega⟩
    have hmod_eq : (⟨(i.1 + 1) % (m - 1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m - 1 + 1)) =
        ⟨(i.1 + 1) % m, hmod_lt⟩ := Fin.ext (by dsimp only; rw [hm_eq])
    rwa [hmod_eq] at hst

lemma hasSaving_of_ore {m : ℕ} (hm : 3 ≤ m) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hore : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v →
      m ≤ (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card) :
    HasSaving H (m / 2) := by
  obtain ⟨g, hg_map, hg_cyc⟩ := exists_ham_cycle_of_ore hm H hore
  let k := m - 3
  have hk : k + 3 = m := by dsimp [k]; omega
  let castEmb : Fin (k + 3) ↪ Fin m :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hcast_bij : Finset.univ.map castEmb = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]; omega
  refine ⟨[(Finset.univ, m / 2)], List.pairwise_singleton _ _, ?_, by simp⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  refine Or.inr ⟨k, castEmb.trans g, ?_, by dsimp [k]; omega, fun i => ?_⟩
  · rw [← Finset.map_map, hcast_bij, hg_map]
  · have hmod_lt : (i.1 + 1) % (k + 3) < m := by
      have : (i.1 + 1) % (k + 3) < k + 3 := Nat.mod_lt _ (Nat.succ_pos _)
      omega
    change H.Adj (g ⟨i.1, by omega⟩) (g ⟨(i.1 + 1) % (k + 3), hmod_lt⟩)
    have hst := hg_cyc ⟨i.1, by omega⟩
    have hmod_eq : (⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨(i.1 + 1) % (k + 3), hmod_lt⟩ := Fin.ext (by dsimp only; congr 1; exact hk.symm)
    rwa [hmod_eq] at hst

/- ============================================================================
   SECTION 4: C₄ Universal Boost & Packing-Level Absorption (`deg_K(x) ≤ 1`)
   ============================================================================ -/

lemma isElem_compl_insert_of_c4_of_deg_zero {n : ℕ} (K : SimpleGraph (Fin n))
    [DecidableRel K.Adj] {B : Finset (Fin n)} {x : Fin n} (hx : x ∉ B)
    (hdeg0 : (B.filter (K.Adj x)).card = 0)
    (f : Fin (1 + 3) ↪ Fin n) (hB : Finset.univ.map f = B)
    (hadj : ∀ i : Fin (1 + 3),
      Kᶜ.Adj (f i) (f ⟨(i.1 + 1) % (1 + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    IsElem Kᶜ (insert x B) 3 := by
  classical
  have hBcard : B.card = 4 := by rw [← hB, Finset.card_map, Finset.card_fin]
  have hins_card : (insert x B).card = 5 := by rw [Finset.card_insert_of_notMem hx, hBcard]
  have hx_no_adj : ∀ b ∈ B, ¬ K.Adj x b := by
    intro b hb hxb
    have hmem : b ∈ B.filter (K.Adj x) := Finset.mem_filter.mpr ⟨hb, hxb⟩
    have hpos : 0 < (B.filter (K.Adj x)).card := Finset.card_pos.mpr ⟨b, hmem⟩
    omega
  let F : Finset (Sym2 (Fin n)) := {s(f 0, f 2), s(f 1, f 3)}
  have hF_le : F.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  refine Or.inl ⟨by omega, by omega, F, by omega, fun u hu v hv huv hnKc => ?_⟩
  have hadjK : K.Adj u v := by
    by_contra hnK
    exact hnKc ((K.compl_adj u v).mpr ⟨huv, hnK⟩)
  rcases Finset.mem_insert.mp hu with rfl | huB
  · rcases Finset.mem_insert.mp hv with rfl | hvB
    · exact absurd rfl huv
    · exact absurd hadjK (hx_no_adj v hvB)
  · rcases Finset.mem_insert.mp hv with rfl | hvB
    · exact absurd hadjK.symm (hx_no_adj u huB)
    · rw [← hB] at huB hvB
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp huB
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvB
      have hij : i ≠ j := fun h => huv (congrArg f h)
      have ha01 : Kᶜ.Adj (f 0) (f 1) := by simpa using hadj 0
      have ha12 : Kᶜ.Adj (f 1) (f 2) := by simpa using hadj 1
      have ha23 : Kᶜ.Adj (f 2) (f 3) := by simpa using hadj 2
      have ha30 : Kᶜ.Adj (f 3) (f 0) := by simpa using hadj 3
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact absurd ha01 hnKc
      · simp [F]
      · exact absurd ha30.symm hnKc
      · exact absurd ha01.symm hnKc
      · exact absurd rfl hij
      · exact absurd ha12 hnKc
      · simp [F]
      · simp [F, Sym2.eq_swap]
      · exact absurd ha12.symm hnKc
      · exact absurd rfl hij
      · exact absurd ha23 hnKc
      · exact absurd ha30 hnKc
      · simp [F, Sym2.eq_swap]
      · exact absurd ha23.symm hnKc
      · exact absurd rfl hij

lemma hasSavingOn_insert_of_boostable_mem {n : ℕ} {K : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S)
    {L : List (Finset (Fin n) × ℕ)}
    (hpw : L.Pairwise (fun a b => Disjoint a.1 b.1))
    (hall : ∀ p ∈ L, p.1 ⊆ S ∧ IsElem K p.1 p.2)
    {p₀ : Finset (Fin n) × ℕ} (hp₀ : p₀ ∈ L)
    (hboost : IsElem K (insert x p₀.1) (p₀.2 + 1)) :
    HasSavingOn K (insert x S) ((L.map Prod.snd).sum + 1) := by
  classical
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hp₀
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨hpw₁, ⟨hd_p₀_L₂, hpw₂⟩, hcross⟩ := hpw
  let p₀' : Finset (Fin n) × ℕ := (insert x p₀.1, p₀.2 + 1)
  refine ⟨L₁ ++ p₀' :: L₂, ?_, ?_, ?_⟩
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hpw₁, ⟨?_, hpw₂⟩, ?_⟩
    · intro q hq
      have hqS : q.1 ⊆ S := (hall q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))).1
      exact Finset.disjoint_insert_left.mpr ⟨fun hxq => hx (hqS hxq), hd_p₀_L₂ q hq⟩
    · intro a ha b hb
      have haS : a.1 ⊆ S := (hall a (List.mem_append_left _ ha)).1
      rcases List.mem_cons.mp hb with rfl | hb₂
      · exact Finset.disjoint_insert_right.mpr ⟨fun hxa => hx (haS hxa), hcross a ha p₀ List.mem_cons_self⟩
      · exact hcross a ha b (List.mem_cons_of_mem _ hb₂)
  · intro q hq
    rcases List.mem_append.mp hq with hq₁ | hq_rest
    · have h := hall q (List.mem_append_left _ hq₁)
      exact ⟨h.1.trans (Finset.subset_insert x S), h.2⟩
    · rcases List.mem_cons.mp hq_rest with rfl | hq₂
      · have h := hall p₀ (List.mem_append_right _ List.mem_cons_self)
        exact ⟨Finset.insert_subset_insert x h.1, hboost⟩
      · have h := hall q (List.mem_append_right _ (List.mem_cons_of_mem _ hq₂))
        exact ⟨h.1.trans (Finset.subset_insert x S), h.2⟩
  · simp only [p₀', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega

/- ============================================================================
   SECTION 5: The Girth-≥-5 Complement Theorem (`hasSaving_of_compl_girth_ge_five`)
   ============================================================================ -/

lemma isElem_of_clique {n : ℕ} {K : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    (hC3 : 3 ≤ C.card) (hclique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → K.Adj x y) :
    IsElem K C (C.card - 2) :=
  Or.inl ⟨hC3, by omega, ∅, by simp; omega, fun x hx y hy hxy hn => absurd (hclique x hx y hy hxy) hn⟩

lemma hasSaving_of_isElem_univ {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w s : ℕ}
    (h : IsElem K B w) (hle : s ≤ w) : HasSaving K s :=
  hasSavingOn_univ_iff.mp (hasSavingOn_le_of_le hle (hasSavingOn_single (Finset.subset_univ B) h))

lemma hasSaving_ham_of_z_u_B_A_v {m : ℕ} (hm : 5 ≤ m) (H : SimpleGraph (Fin m))
    (z u v : Fin m) (A B : Finset (Fin m))
    (hzu : z ≠ u) (hzv : z ≠ v) (huv : u ≠ v)
    (hzA : z ∉ A) (hzB : z ∉ B) (huA : u ∉ A) (huB : u ∉ B) (hvA : v ∉ A) (hvB : v ∉ B)
    (hAB_disj : Disjoint A B)
    (hcard : A.card + B.card = m - 3)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hadj_zu : H.Adj z u) (hadj_vz : H.Adj v z)
    (hadj_uB : ∀ x ∈ B, H.Adj u x) (hadj_vA : ∀ x ∈ A, H.Adj v x)
    (hclique : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → H.Adj x y) :
    HasSaving H (m / 2) := by
  classical
  let a := A.card
  let b := B.card
  have ha_pos : 1 ≤ a := Finset.Nonempty.card_pos hAne
  have hb_pos : 1 ≤ b := Finset.Nonempty.card_pos hBne
  have hab_eq : 2 + b + a = m - 1 := by dsimp [a, b]; omega
  let eB : Fin b ≃ {x : Fin m // x ∈ B} := B.equivFin.symm
  let eA : Fin a ≃ {x : Fin m // x ∈ A} := A.equivFin.symm
  let cycFun : Fin m → Fin m := fun i =>
    if i.1 = 0 then z
    else if i.1 = 1 then u
    else if hb_lt : i.1 < 2 + b then (eB ⟨i.1 - 2, by omega⟩).1
    else if ha_lt : i.1 < 2 + b + a then (eA ⟨i.1 - (2 + b), by omega⟩).1
    else v
  let tag : Fin m → ℕ := fun w =>
    if w = z then 0 else if w = u then 1 else if w ∈ B then 2 else if w ∈ A then 3 else 4
  have htag : ∀ i : Fin m,
      tag (cycFun i) =
        if i.1 = 0 then 0
        else if i.1 = 1 then 1
        else if i.1 < 2 + b then 2
        else if i.1 < 2 + b + a then 3
        else 4 := by
    intro i
    dsimp only [cycFun]
    split_ifs with h0 h1 hb_lt ha_lt
    · simp [tag]
    · simp [tag, hzu.symm]
    · have hwB : (eB ⟨i.1 - 2, by omega⟩).1 ∈ B := (eB _).2
      have hne_z : (eB ⟨i.1 - 2, by omega⟩).1 ≠ z := fun h => hzB (h ▸ hwB)
      have hne_u : (eB ⟨i.1 - 2, by omega⟩).1 ≠ u := fun h => huB (h ▸ hwB)
      simp [tag, hne_z, hne_u, hwB]
    · have hwA : (eA ⟨i.1 - (2 + b), by omega⟩).1 ∈ A := (eA _).2
      have hne_z : (eA ⟨i.1 - (2 + b), by omega⟩).1 ≠ z := fun h => hzA (h ▸ hwA)
      have hne_u : (eA ⟨i.1 - (2 + b), by omega⟩).1 ≠ u := fun h => huA (h ▸ hwA)
      have hnotB : (eA ⟨i.1 - (2 + b), by omega⟩).1 ∉ B := Finset.disjoint_left.mp hAB_disj hwA
      simp [tag, hne_z, hne_u, hnotB, hwA]
    · simp [tag, hzv.symm, huv.symm, hvB, hvA]
  let cyc : Fin m ↪ Fin m := ⟨cycFun, by
    intro i₁ i₂ heq
    have ht : tag (cycFun i₁) = tag (cycFun i₂) := congrArg tag heq
    rw [htag i₁, htag i₂] at ht
    by_cases c10 : i₁.1 = 0 <;> by_cases c20 : i₂.1 = 0
    · exact Fin.ext (by omega)
    · rw [if_pos c10, if_neg c20] at ht; split_ifs at ht
    · rw [if_neg c10, if_pos c20] at ht; split_ifs at ht
    · rw [if_neg c10, if_neg c20] at ht
      by_cases c11 : i₁.1 = 1 <;> by_cases c21 : i₂.1 = 1
      · exact Fin.ext (by omega)
      · rw [if_pos c11, if_neg c21] at ht; split_ifs at ht <;> omega
      · rw [if_neg c11, if_pos c21] at ht; split_ifs at ht <;> omega
      · rw [if_neg c11, if_neg c21] at ht
        by_cases c1b : i₁.1 < 2 + b <;> by_cases c2b : i₂.1 < 2 + b
        · dsimp only [cycFun] at heq
          rw [if_neg c10, if_neg c11, dif_pos c1b, if_neg c20, if_neg c21, dif_pos c2b] at heq
          have hv := Fin.mk.inj (eB.injective (Subtype.ext heq))
          exact Fin.ext (by omega)
        · rw [if_pos c1b, if_neg c2b] at ht; split_ifs at ht <;> omega
        · rw [if_neg c1b, if_pos c2b] at ht; split_ifs at ht <;> omega
        · rw [if_neg c1b, if_neg c2b] at ht
          by_cases c1a : i₁.1 < 2 + b + a <;> by_cases c2a : i₂.1 < 2 + b + a
          · dsimp only [cycFun] at heq
            rw [if_neg c10, if_neg c11, dif_neg c1b, dif_pos c1a,
                if_neg c20, if_neg c21, dif_neg c2b, dif_pos c2a] at heq
            have hv := Fin.mk.inj (eA.injective (Subtype.ext heq))
            exact Fin.ext (by omega)
          · rw [if_pos c1a, if_neg c2a] at ht; omega
          · rw [if_neg c1a, if_pos c2a] at ht; omega
          · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
  have hmem_AB : ∀ j : Fin m, 2 ≤ j.1 → j.1 < 2 + b + a → cyc j ∈ A ∪ B := by
    intro j hj2 hj_lt
    change cycFun j ∈ A ∪ B
    dsimp only [cycFun]
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases hjb : j.1 < 2 + b
    · rw [dif_pos hjb]
      exact Finset.mem_union_right _ (eB _).2
    · rw [dif_neg hjb, dif_pos hj_lt]
      exact Finset.mem_union_left _ (eA _).2
  let k := m - 3
  have hk : k + 3 = m := by dsimp [k]; omega
  let castEmb : Fin (k + 3) ↪ Fin m :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  refine hasSaving_of_isElem_univ (B := Finset.univ.map (castEmb.trans cyc)) (w := m / 2)
    (Or.inr ⟨k, castEmb.trans cyc, rfl, by dsimp [k]; omega, fun i => ?_⟩) (le_refl _)
  have hi_lt : i.1 < m := by have := i.2; omega
  let i0 : Fin m := ⟨i.1, hi_lt⟩
  have hmod_lt : (i.1 + 1) % (k + 3) < m := by
    have : (i.1 + 1) % (k + 3) < k + 3 := Nat.mod_lt _ (Nat.succ_pos _)
    omega
  let i1 : Fin m := ⟨(i.1 + 1) % (k + 3), hmod_lt⟩
  change H.Adj (cyc i0) (cyc i1)
  by_cases hc0 : i.1 = 0
  · have hmod : (i.1 + 1) % (k + 3) = 1 := by rw [hc0]; exact Nat.mod_eq_of_lt (by omega)
    have h0 : cyc i0 = z := by change cycFun i0 = z; dsimp [cycFun, i0]; rw [if_pos hc0]
    have h1 : cyc i1 = u := by
      change cycFun i1 = u; dsimp [cycFun, i1]; rw [if_neg (by omega), if_pos hmod]
    rw [h0, h1]; exact hadj_zu
  · by_cases hc1 : i.1 = 1
    · have hmod : (i.1 + 1) % (k + 3) = 2 := by rw [hc1]; exact Nat.mod_eq_of_lt (by omega)
      have h0 : cyc i0 = u := by
        change cycFun i0 = u; dsimp [cycFun, i0]; rw [if_neg hc0, if_pos hc1]
      have h1_mem : cyc i1 ∈ B := by
        change cycFun i1 ∈ B; dsimp [cycFun, i1]
        rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega)]
        exact (eB _).2
      rw [h0]; exact hadj_uB _ h1_mem
    · by_cases hcmid : i.1 + 1 < 2 + b + a
      · have hmod : (i.1 + 1) % (k + 3) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hmem0 : cyc i0 ∈ A ∪ B := hmem_AB i0 (by dsimp [i0]; omega) (by dsimp [i0]; omega)
        have hmem1 : cyc i1 ∈ A ∪ B := hmem_AB i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
        have hne01 : cyc i0 ≠ cyc i1 := fun h => by
          have hv := Fin.mk.inj (cyc.injective h)
          omega
        exact hclique _ hmem0 _ hmem1 hne01
      · by_cases hc_pen : i.1 = 2 + b + a - 1
        · have hmod : (i.1 + 1) % (k + 3) = m - 1 := by
            have : i.1 + 1 = m - 1 := by omega
            rw [this]; exact Nat.mod_eq_of_lt (by omega)
          have h0_mem : cyc i0 ∈ A := by
            change cycFun i0 ∈ A; dsimp [cycFun, i0]
            rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            exact (eA _).2
          have h1 : cyc i1 = v := by
            change cycFun i1 = v; dsimp [cycFun, i1]
            rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          rw [h1]; exact (hadj_vA _ h0_mem).symm
        · have hc_last : i.1 = m - 1 := by omega
          have hmod : (i.1 + 1) % (k + 3) = 0 := by
            have : i.1 + 1 = k + 3 := by omega
            rw [this, Nat.mod_self]
          have h0 : cyc i0 = v := by
            change cycFun i0 = v; dsimp [cycFun, i0]
            rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have h1 : cyc i1 = z := by
            change cycFun i1 = z; dsimp [cycFun, i1]; rw [if_pos hmod]
          rw [h0, h1]; exact hadj_vz

theorem hasSaving_of_compl_girth_ge_five {m : ℕ} (hm : 5 ≤ m) (H : SimpleGraph (Fin m))
    (hno_k3 : ∀ a b c : Fin m, Hᶜ.Adj a b → Hᶜ.Adj b c → ¬ Hᶜ.Adj c a)
    (hno_c4 : ∀ a b c d : Fin m, a ≠ c → b ≠ d →
      Hᶜ.Adj a b → Hᶜ.Adj b c → Hᶜ.Adj c d → ¬ Hᶜ.Adj d a) :
    HasSaving H ((m - 1) / 2) := by
  classical
  have hdisj_nc : ∀ u v : Fin m, Hᶜ.Adj u v →
      Disjoint (Finset.univ.filter (Hᶜ.Adj u)) (Finset.univ.filter (Hᶜ.Adj v)) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact hno_k3 u v w huv (Finset.mem_filter.mp hwv).2 (Finset.mem_filter.mp hwu).2.symm
  have hdeg_compl : ∀ u : Fin m,
      (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (Hᶜ.Adj u)).card = m - 1 := by
    intro u
    let S := (Finset.univ : Finset (Fin m)).erase u
    have hScard : S.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    have h1 : Finset.univ.filter (H.Adj u) = S.filter (H.Adj u) := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => ⟨(H.ne_of_adj h).symm, h⟩, fun h => h.2⟩
    have h2 : Finset.univ.filter (Hᶜ.Adj u) = S.filter (fun x => ¬ H.Adj u x) := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, compl_adj]
      exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
    rw [h1, h2, card_filter_add_card_filter_not_eq, hScard]
  have hdeg_ge : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v →
      m - 2 ≤ (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card := by
    intro u v huv hnH
    have huv_c : Hᶜ.Adj u v := (H.compl_adj u v).mpr ⟨huv, hnH⟩
    have hdisj := hdisj_nc u v huv_c
    have hunion_le : (Finset.univ.filter (Hᶜ.Adj u) ∪ Finset.univ.filter (Hᶜ.Adj v)).card ≤ m := by
      calc (Finset.univ.filter (Hᶜ.Adj u) ∪ Finset.univ.filter (Hᶜ.Adj v)).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := Finset.card_fin m
    rw [Finset.card_union_of_disjoint hdisj] at hunion_le
    have hdu := hdeg_compl u
    have hdv := hdeg_compl v
    omega
  have hab_props : ∀ u v : Fin m, Hᶜ.Adj u v →
      let A := (Finset.univ.filter (Hᶜ.Adj u)).erase v
      let B := (Finset.univ.filter (Hᶜ.Adj v)).erase u
      Disjoint A B ∧
      (∀ b ∈ B, H.Adj u b) ∧ (∀ a ∈ A, H.Adj v a) ∧
      (∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → H.Adj x y) := by
    intro u v huv_c
    dsimp only
    set A := (Finset.univ.filter (Hᶜ.Adj u)).erase v
    set B := (Finset.univ.filter (Hᶜ.Adj v)).erase u
    have hAB_disj : Disjoint A B :=
      Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) (hdisj_nc u v huv_c)
    have huB_adj : ∀ b ∈ B, H.Adj u b := by
      intro b hb
      obtain ⟨hbu, hvb⟩ := Finset.mem_erase.mp hb
      have hvb_c := (Finset.mem_filter.mp hvb).2
      by_contra hnub
      have hub_c : Hᶜ.Adj u b := (H.compl_adj u b).mpr ⟨hbu.symm, hnub⟩
      exact hno_k3 u v b huv_c hvb_c hub_c.symm
    have hvA_adj : ∀ a ∈ A, H.Adj v a := by
      intro a ha
      obtain ⟨hav, hua⟩ := Finset.mem_erase.mp ha
      have hua_c := (Finset.mem_filter.mp hua).2
      by_contra hnva
      have hva_c : Hᶜ.Adj v a := (H.compl_adj v a).mpr ⟨hav.symm, hnva⟩
      exact hno_k3 v u a huv_c.symm hua_c hva_c.symm
    refine ⟨hAB_disj, huB_adj, hvA_adj, fun x hx y hy hxy => ?_⟩
    by_contra hnxy
    have hxy_c : Hᶜ.Adj x y := (H.compl_adj x y).mpr ⟨hxy, hnxy⟩
    rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
    · have hux := (Finset.mem_filter.mp (Finset.mem_erase.mp hxA).2).2
      have huy := (Finset.mem_filter.mp (Finset.mem_erase.mp hyA).2).2
      exact hno_k3 u x y hux hxy_c huy.symm
    · have hxv : x ≠ v := (Finset.mem_erase.mp hxA).1
      have huy : u ≠ y := (Finset.mem_erase.mp hyB).1.symm
      have hux := (Finset.mem_filter.mp (Finset.mem_erase.mp hxA).2).2
      have hvy := (Finset.mem_filter.mp (Finset.mem_erase.mp hyB).2).2
      exact hno_c4 x u v y hxv huy hux.symm huv_c hvy hxy_c.symm
    · have hyv : y ≠ v := (Finset.mem_erase.mp hyA).1
      have hux : u ≠ x := (Finset.mem_erase.mp hxB).1.symm
      have huy := (Finset.mem_filter.mp (Finset.mem_erase.mp hyA).2).2
      have hvx := (Finset.mem_filter.mp (Finset.mem_erase.mp hxB).2).2
      exact hno_c4 y u v x hyv hux huy.symm huv_c hvx hxy_c
    · have hvx := (Finset.mem_filter.mp (Finset.mem_erase.mp hxB).2).2
      have hvy := (Finset.mem_filter.mp (Finset.mem_erase.mp hyB).2).2
      exact hno_k3 v x y hvx hxy_c hvy.symm
  by_cases hore : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v →
      m ≤ (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card
  · exact hasSavingOn_univ_iff.mp (hasSavingOn_le_of_le (by omega)
      (hasSavingOn_univ_iff.mpr (hasSaving_of_ore (by omega) H hore)))
  · push Not at hore
    by_cases hex_m2 : ∃ u v : Fin m, u ≠ v ∧ ¬ H.Adj u v ∧
        (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card = m - 2
    · obtain ⟨u, v, huv, hnH, hsum_m2⟩ := hex_m2
      have huv_c : Hᶜ.Adj u v := (H.compl_adj u v).mpr ⟨huv, hnH⟩
      obtain ⟨hAB_disj, huB_adj, hvA_adj, hclique⟩ := hab_props u v huv_c
      set A := (Finset.univ.filter (Hᶜ.Adj u)).erase v
      set B := (Finset.univ.filter (Hᶜ.Adj v)).erase u
      have hv_mem : v ∈ Finset.univ.filter (Hᶜ.Adj u) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_c⟩
      have hu_mem : u ∈ Finset.univ.filter (Hᶜ.Adj v) := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_c.symm⟩
      have hAcard : A.card + 1 = (Finset.univ.filter (Hᶜ.Adj u)).card := Finset.card_erase_add_one hv_mem
      have hBcard : B.card + 1 = (Finset.univ.filter (Hᶜ.Adj v)).card := Finset.card_erase_add_one hu_mem
      have hdu := hdeg_compl u; have hdv := hdeg_compl v
      have hAB_card : (A ∪ B).card = m - 2 := by
        rw [Finset.card_union_of_disjoint hAB_disj]; omega
      by_cases hm6 : 6 ≤ m
      · exact hasSaving_of_isElem_univ (isElem_of_clique (by omega) hclique) (by omega)
      · have hm5 : m = 5 := by omega
        have hAB_sum : A.card + B.card = 3 := by
          have := Finset.card_union_of_disjoint hAB_disj; omega
        have hu_not_AB : u ∉ A ∪ B := by
          intro h
          rcases Finset.mem_union.mp h with huA | huB
          · exact Hᶜ.ne_of_adj (Finset.mem_filter.mp (Finset.mem_erase.mp huA).2).2 rfl
          · exact (Finset.mem_erase.mp huB).1 rfl
        have hv_not_AB : v ∉ A ∪ B := by
          intro h
          rcases Finset.mem_union.mp h with hvA | hvB
          · exact (Finset.mem_erase.mp hvA).1 rfl
          · exact Hᶜ.ne_of_adj (Finset.mem_filter.mp (Finset.mem_erase.mp hvB).2).2 rfl
        by_cases hAle1 : A.card ≤ 1
        · let D := insert u (A ∪ B)
          have hDcard : D.card = 4 := by rw [Finset.card_insert_of_notMem hu_not_AB, hAB_card, hm5]
          let F := A.image (fun a => s(u, a))
          have hFle : F.card ≤ 1 := Finset.card_image_le.trans hAle1
          refine hasSaving_of_isElem_univ (B := D) (w := 2)
            (Or.inl ⟨by omega, by omega, F, by omega, fun x hx y hy hxy hnxy => ?_⟩) (by omega)
          rcases Finset.mem_insert.mp hx with rfl | hxAB
          · rcases Finset.mem_insert.mp hy with rfl | hyAB
            · exact absurd rfl hxy
            · rcases Finset.mem_union.mp hyAB with hyA | hyB
              · exact Finset.mem_image.mpr ⟨y, hyA, rfl⟩
              · exact absurd (huB_adj y hyB) hnxy
          · rcases Finset.mem_insert.mp hy with rfl | hyAB
            · rcases Finset.mem_union.mp hxAB with hxA | hxB
              · rw [Sym2.eq_swap]; exact Finset.mem_image.mpr ⟨x, hxA, rfl⟩
              · exact absurd (huB_adj x hxB).symm hnxy
            · exact absurd (hclique x hxAB y hyAB hxy) hnxy
        · have hBle1 : B.card ≤ 1 := by omega
          let D := insert v (A ∪ B)
          have hDcard : D.card = 4 := by rw [Finset.card_insert_of_notMem hv_not_AB, hAB_card, hm5]
          let F := B.image (fun b => s(v, b))
          have hFle : F.card ≤ 1 := Finset.card_image_le.trans hBle1
          refine hasSaving_of_isElem_univ (B := D) (w := 2)
            (Or.inl ⟨by omega, by omega, F, by omega, fun x hx y hy hxy hnxy => ?_⟩) (by omega)
          rcases Finset.mem_insert.mp hx with rfl | hxAB
          · rcases Finset.mem_insert.mp hy with rfl | hyAB
            · exact absurd rfl hxy
            · rcases Finset.mem_union.mp hyAB with hyA | hyB
              · exact absurd (hvA_adj y hyA) hnxy
              · exact Finset.mem_image.mpr ⟨y, hyB, rfl⟩
          · rcases Finset.mem_insert.mp hy with rfl | hyAB
            · rcases Finset.mem_union.mp hxAB with hxA | hxB
              · exact absurd (hvA_adj x hxA).symm hnxy
              · rw [Sym2.eq_swap]; exact Finset.mem_image.mpr ⟨x, hxB, rfl⟩
            · exact absurd (hclique x hxAB y hyAB hxy) hnxy
    · push Not at hex_m2
      obtain ⟨u, v, huv, hnH, hlt_m⟩ := hore
      have hge_m2 := hdeg_ge u v huv hnH
      have hne_m2 := hex_m2 u v huv hnH
      have hsum_m1 : (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card = m - 1 := by omega
      have huv_c : Hᶜ.Adj u v := (H.compl_adj u v).mpr ⟨huv, hnH⟩
      obtain ⟨hAB_disj, huB_adj, hvA_adj, hclique⟩ := hab_props u v huv_c
      have hdu := hdeg_compl u; have hdv := hdeg_compl v
      set Nu := Finset.univ.filter (Hᶜ.Adj u)
      set Nv := Finset.univ.filter (Hᶜ.Adj v)
      set A := Nu.erase v
      set B := Nv.erase u
      have hv_mem : v ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_c⟩
      have hu_mem : u ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_c.symm⟩
      have hAcard : A.card + 1 = Nu.card := Finset.card_erase_add_one hv_mem
      have hBcard : B.card + 1 = Nv.card := Finset.card_erase_add_one hu_mem
      have hNuNv_sum : Nu.card + Nv.card = m - 1 := by omega
      have hNuNv_card : (Nu ∪ Nv).card = m - 1 := by
        rw [Finset.card_union_of_disjoint (hdisj_nc u v huv_c)]; exact hNuNv_sum
      have hex_z : ((Finset.univ : Finset (Fin m)) \ (Nu ∪ Nv)).Nonempty := by
        apply Finset.card_pos.mp
        have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) (Nu ∪ Nv)
        rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_fin, hNuNv_card] at h1
        omega
      obtain ⟨z, hz_sdiff⟩ := hex_z
      have hz_not : z ∉ Nu ∪ Nv := (Finset.mem_sdiff.mp hz_sdiff).2
      have hzNu : z ∉ Nu := fun h => hz_not (Finset.mem_union_left _ h)
      have hzNv : z ∉ Nv := fun h => hz_not (Finset.mem_union_right _ h)
      have hzu : z ≠ u := fun h => hzNv (h ▸ hu_mem)
      have hzv : z ≠ v := fun h => hzNu (h ▸ hv_mem)
      have hadj_zu : H.Adj z u := by
        by_contra hn
        exact hzNu (Finset.mem_filter.mpr ⟨Finset.mem_univ z, (H.compl_adj u z).mpr ⟨hzu.symm, fun h => hn h.symm⟩⟩)
      have hadj_vz : H.Adj v z := by
        by_contra hn
        exact hzNv (Finset.mem_filter.mpr ⟨Finset.mem_univ z, (H.compl_adj v z).mpr ⟨hzv.symm, hn⟩⟩)
      have hzA : z ∉ A := fun h => hzNu (Finset.mem_of_mem_erase h)
      have hzB : z ∉ B := fun h => hzNv (Finset.mem_of_mem_erase h)
      have huA : u ∉ A := fun h => Hᶜ.ne_of_adj (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2 rfl
      have huB : u ∉ B := fun h => (Finset.mem_erase.mp h).1 rfl
      have hvA : v ∉ A := fun h => (Finset.mem_erase.mp h).1 rfl
      have hvB : v ∉ B := fun h => Hᶜ.ne_of_adj (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2 rfl
      have hAB_sum : A.card + B.card = m - 3 := by omega
      by_cases hAemp : A = ∅
      · have hB_eq : B.card = m - 3 := by rw [hAemp, Finset.card_empty, Nat.zero_add] at hAB_sum; exact hAB_sum
        have huB_clique : ∀ x ∈ insert u B, ∀ y ∈ insert u B, x ≠ y → H.Adj x y := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxB <;> rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact absurd rfl hxy
          · exact huB_adj y hyB
          · exact (huB_adj x hxB).symm
          · exact hclique x (Finset.mem_union_right _ hxB) y (Finset.mem_union_right _ hyB) hxy
        by_cases hm6 : 6 ≤ m
        · have hins_card : (insert u B).card = m - 2 := by
            rw [Finset.card_insert_of_notMem huB, hB_eq]; omega
          exact hasSaving_of_isElem_univ (isElem_of_clique (by omega) huB_clique) (by omega)
        · have hm5 : m = 5 := by omega
          let D := insert z (insert u B)
          have hz_nin : z ∉ insert u B := by simp [hzu, hzB]
          have hDcard : D.card = 4 := by
            rw [Finset.card_insert_of_notMem hz_nin, Finset.card_insert_of_notMem huB, hB_eq, hm5]
          let Bbad := B.filter (fun b => ¬ H.Adj z b)
          have hBbad_le : Bbad.card ≤ 1 := by
            by_contra hgt1
            have hge2 : 2 ≤ Bbad.card := by omega
            obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < Bbad.card)
            have hb1B := (Finset.mem_filter.mp hb₁).1
            have hb2B := (Finset.mem_filter.mp hb₂).1
            have hzb1_c : Hᶜ.Adj z b₁ := (H.compl_adj z b₁).mpr
              ⟨fun h => hzB (h ▸ hb1B), (Finset.mem_filter.mp hb₁).2⟩
            have hzb2_c : Hᶜ.Adj b₂ z := (H.compl_adj b₂ z).mpr
              ⟨fun h => hzB (h.symm ▸ hb2B), fun h => (Finset.mem_filter.mp hb₂).2 h.symm⟩
            have hvb1_c : Hᶜ.Adj b₁ v := (Finset.mem_filter.mp (Finset.mem_erase.mp hb1B).2).2.symm
            have hvb2_c : Hᶜ.Adj v b₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hb2B).2).2
            exact hno_c4 z b₁ v b₂ hzv hb12 hzb1_c hvb1_c hvb2_c hzb2_c
          let F := Bbad.image (fun b => s(z, b))
          have hFle : F.card ≤ 1 := Finset.card_image_le.trans hBbad_le
          refine hasSaving_of_isElem_univ (B := D) (w := 2)
            (Or.inl ⟨by omega, by omega, F, by omega, fun x hx y hy hxy hnxy => ?_⟩) (by omega)
          rcases Finset.mem_insert.mp hx with rfl | hxuB
          · rcases Finset.mem_insert.mp hy with rfl | hyuB
            · exact absurd rfl hxy
            · rcases Finset.mem_insert.mp hyuB with rfl | hyB
              · exact absurd hadj_zu hnxy
              · exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyB, hnxy⟩, rfl⟩
          · rcases Finset.mem_insert.mp hy with rfl | hyuB
            · rcases Finset.mem_insert.mp hxuB with rfl | hxB
              · exact absurd hadj_zu.symm hnxy
              · rw [Sym2.eq_swap]
                exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, fun h => hnxy h.symm⟩, rfl⟩
            · exact absurd (huB_clique x hxuB y hyuB hxy) hnxy
      · by_cases hBemp : B = ∅
        · have hA_eq : A.card = m - 3 := by rw [hBemp, Finset.card_empty, Nat.add_zero] at hAB_sum; exact hAB_sum
          have hvA_clique : ∀ x ∈ insert v A, ∀ y ∈ insert v A, x ≠ y → H.Adj x y := by
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxA <;> rcases Finset.mem_insert.mp hy with rfl | hyA
            · exact absurd rfl hxy
            · exact hvA_adj y hyA
            · exact (hvA_adj x hxA).symm
            · exact hclique x (Finset.mem_union_left _ hxA) y (Finset.mem_union_left _ hyA) hxy
          by_cases hm6 : 6 ≤ m
          · have hins_card : (insert v A).card = m - 2 := by
              rw [Finset.card_insert_of_notMem hvA, hA_eq]; omega
            exact hasSaving_of_isElem_univ (isElem_of_clique (by omega) hvA_clique) (by omega)
          · have hm5 : m = 5 := by omega
            let D := insert z (insert v A)
            have hz_nin : z ∉ insert v A := by simp [hzv, hzA]
            have hDcard : D.card = 4 := by
              rw [Finset.card_insert_of_notMem hz_nin, Finset.card_insert_of_notMem hvA, hA_eq, hm5]
            let Abad := A.filter (fun a => ¬ H.Adj z a)
            have hAbad_le : Abad.card ≤ 1 := by
              by_contra hgt1
              obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < Abad.card)
              have ha1A := (Finset.mem_filter.mp ha₁).1
              have ha2A := (Finset.mem_filter.mp ha₂).1
              have hza1_c : Hᶜ.Adj z a₁ := (H.compl_adj z a₁).mpr
                ⟨fun h => hzA (h ▸ ha1A), (Finset.mem_filter.mp ha₁).2⟩
              have hza2_c : Hᶜ.Adj a₂ z := (H.compl_adj a₂ z).mpr
                ⟨fun h => hzA (h.symm ▸ ha2A), fun h => (Finset.mem_filter.mp ha₂).2 h.symm⟩
              have hua1_c : Hᶜ.Adj a₁ u := (Finset.mem_filter.mp (Finset.mem_erase.mp ha1A).2).2.symm
              have hua2_c : Hᶜ.Adj u a₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp ha2A).2).2
              exact hno_c4 z a₁ u a₂ hzu ha12 hza1_c hua1_c hua2_c hza2_c
            let F := Abad.image (fun a => s(z, a))
            have hFle : F.card ≤ 1 := Finset.card_image_le.trans hAbad_le
            refine hasSaving_of_isElem_univ (B := D) (w := 2)
              (Or.inl ⟨by omega, by omega, F, by omega, fun x hx y hy hxy hnxy => ?_⟩) (by omega)
            rcases Finset.mem_insert.mp hx with rfl | hxvA
            · rcases Finset.mem_insert.mp hy with rfl | hyvA
              · exact absurd rfl hxy
              · rcases Finset.mem_insert.mp hyvA with rfl | hyA
                · exact absurd hadj_vz.symm hnxy
                · exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyA, hnxy⟩, rfl⟩
            · rcases Finset.mem_insert.mp hy with rfl | hyvA
              · rcases Finset.mem_insert.mp hxvA with rfl | hxA
                · exact absurd hadj_vz hnxy
                · rw [Sym2.eq_swap]
                  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, fun h => hnxy h.symm⟩, rfl⟩
              · exact absurd (hvA_clique x hxvA y hyvA hxy) hnxy
        · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
          have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBemp
          have hham := hasSaving_ham_of_z_u_B_A_v hm H z u v A B hzu hzv huv
            hzA hzB huA huB hvA hvB hAB_disj hAB_sum hAne hBne hadj_zu hadj_vz huB_adj hvA_adj hclique
          exact hasSavingOn_univ_iff.mp (hasSavingOn_le_of_le (by omega) (hasSavingOn_univ_iff.mpr hham))

/- ============================================================================
   SECTION 6: Exact Symmetric Reduction of `H4` to `OneSidedBound`
   ============================================================================ -/

def OneSidedBound : Prop :=
  ∀ (n s : ℕ) (G : SimpleGraph (Fin n)),
    8 ≤ n → 2 ≤ s → 2 * s + 3 ≤ n →
    sigmaOn G Finset.univ = s →
    HasSaving Gᶜ (n - 2 - s)

theorem h4_of_one_sided_bound (hOS : OneSidedBound) :
    OMA.R_arxiv_1807_06436_R1_H2_R1.H4 := by
  unfold OMA.R_arxiv_1807_06436_R1_H2_R1.H4
  intro n G hn
  dsimp only
  intro hG2 hGc2
  let s := sigmaOn G Finset.univ
  let t := sigmaOn Gᶜ Finset.univ
  have hs_sav : HasSaving G s := hasSavingOn_univ_iff.mp (hasSavingOn_sigmaOn G Finset.univ)
  have ht_sav : HasSaving Gᶜ t := hasSavingOn_univ_iff.mp (hasSavingOn_sigmaOn Gᶜ Finset.univ)
  have hs2 : 2 ≤ s := le_sigmaOn_of_hasSavingOn (hasSavingOn_univ_iff.mpr hG2)
  have ht2 : 2 ≤ t := le_sigmaOn_of_hasSavingOn (hasSavingOn_univ_iff.mpr hGc2)
  by_cases hsum : n ≤ s + t + 2
  · exact ⟨s, t, hs_sav, ht_sav, hsum⟩
  · by_cases hle : s ≤ t
    · have h2s3 : 2 * s + 3 ≤ n := by omega
      have hcompl := hOS n s G hn hs2 h2s3 rfl
      exact ⟨s, n - 2 - s, hs_sav, hcompl, by omega⟩
    · have h2t3 : 2 * t + 3 ≤ n := by omega
      have hcompl := hOS n t Gᶜ hn ht2 h2t3 rfl
      rw [compl_compl] at hcompl
      exact ⟨n - 2 - t, t, hcompl, ht_sav, by omega⟩

end H4Proof
