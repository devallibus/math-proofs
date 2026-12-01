-- Credit: @devallibus
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# DeVallibusToroidalMult4_16_N82 (N = 82, General Cubic): Auto-Compiled Lean 4.33.1 Quotient Certificate

Automatically discovered and formally compiled by `de-vallibus-compiler` (`-- Credit: @devallibus`).
- Forbidden cycle lengths: `{4,8,12,16}` (`toroidal_mult4_16`)
- Construction: base `heawood_torus` (`B = 14`) inflated with `[G7(0), G7(0), G7(1), G7(1), G7(0), G3, G7(0), G3, G3, G3, G7(0), G7(0), G7(1), G7(0)]`
- Graph invariants: `V = 82`, `E = 123`, `kappa = 3`, `min_crossing_cycle = 17`
- Guarantees: zero incomplete-proof, zero native-kernel-bypass, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace DeVallibusToroidalMult4_16_N82

open SimpleGraph Finset

/-! ## Section 1. Explicit Rotation System and Graph Definition -/

def rotTriple (u : Fin 82) : Fin 82 × Fin 82 × Fin 82 :=
  if u.val < 41 then
    if u.val < 20 then
      if u.val < 10 then
        if u.val < 5 then
          if u.val < 2 then
            if u.val < 1 then (⟨68, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩) else (⟨50, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)
          else
            if u.val < 3 then
              (⟨6, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩)
            else
              if u.val < 4 then (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩) else (⟨45, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩)
        else
          if u.val < 7 then
            if u.val < 6 then (⟨0, by decide⟩, ⟨6, by decide⟩, ⟨4, by decide⟩) else (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)
          else
            if u.val < 8 then
              (⟨76, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩)
            else
              if u.val < 9 then (⟨53, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩) else (⟨13, by decide⟩, ⟨10, by decide⟩, ⟨8, by decide⟩)
      else
        if u.val < 15 then
          if u.val < 12 then
            if u.val < 11 then (⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩) else (⟨48, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩)
          else
            if u.val < 13 then
              (⟨7, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩)
            else
              if u.val < 14 then (⟨9, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩) else (⟨58, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩)
        else
          if u.val < 17 then
            if u.val < 16 then (⟨51, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩) else (⟨20, by decide⟩, ⟨17, by decide⟩, ⟨15, by decide⟩)
          else
            if u.val < 18 then
              (⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩)
            else
              if u.val < 19 then (⟨46, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩) else (⟨14, by decide⟩, ⟨20, by decide⟩, ⟨18, by decide⟩)
    else
      if u.val < 30 then
        if u.val < 25 then
          if u.val < 22 then
            if u.val < 21 then (⟨16, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩) else (⟨65, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩)
          else
            if u.val < 23 then
              (⟨54, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩)
            else
              if u.val < 24 then (⟨27, by decide⟩, ⟨24, by decide⟩, ⟨22, by decide⟩) else (⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩)
        else
          if u.val < 27 then
            if u.val < 26 then (⟨49, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩) else (⟨21, by decide⟩, ⟨27, by decide⟩, ⟨25, by decide⟩)
          else
            if u.val < 28 then
              (⟨23, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩)
            else
              if u.val < 29 then (⟨52, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩) else (⟨69, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩)
      else
        if u.val < 35 then
          if u.val < 32 then
            if u.val < 31 then (⟨34, by decide⟩, ⟨31, by decide⟩, ⟨29, by decide⟩) else (⟨28, by decide⟩, ⟨29, by decide⟩, ⟨30, by decide⟩)
          else
            if u.val < 33 then
              (⟨61, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩)
            else
              if u.val < 34 then (⟨28, by decide⟩, ⟨34, by decide⟩, ⟨32, by decide⟩) else (⟨30, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩)
        else
          if u.val < 38 then
            if u.val < 36 then
              (⟨55, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩)
            else
              if u.val < 37 then (⟨79, by decide⟩, ⟨37, by decide⟩, ⟨35, by decide⟩) else (⟨72, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩)
          else
            if u.val < 39 then
              (⟨62, by decide⟩, ⟨41, by decide⟩, ⟨43, by decide⟩)
            else
              if u.val < 40 then (⟨47, by decide⟩, ⟨40, by decide⟩, ⟨41, by decide⟩) else (⟨44, by decide⟩, ⟨41, by decide⟩, ⟨39, by decide⟩)
  else
    if u.val < 61 then
      if u.val < 51 then
        if u.val < 46 then
          if u.val < 43 then
            if u.val < 42 then (⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩) else (⟨75, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩)
          else
            if u.val < 44 then
              (⟨38, by decide⟩, ⟨44, by decide⟩, ⟨42, by decide⟩)
            else
              if u.val < 45 then (⟨40, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩) else (⟨4, by decide⟩, ⟨46, by decide⟩, ⟨47, by decide⟩)
        else
          if u.val < 48 then
            if u.val < 47 then (⟨18, by decide⟩, ⟨47, by decide⟩, ⟨45, by decide⟩) else (⟨39, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩)
          else
            if u.val < 49 then
              (⟨11, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩)
            else
              if u.val < 50 then (⟨25, by decide⟩, ⟨50, by decide⟩, ⟨48, by decide⟩) else (⟨1, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩)
      else
        if u.val < 56 then
          if u.val < 53 then
            if u.val < 52 then (⟨15, by decide⟩, ⟨52, by decide⟩, ⟨53, by decide⟩) else (⟨28, by decide⟩, ⟨53, by decide⟩, ⟨51, by decide⟩)
          else
            if u.val < 54 then
              (⟨8, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩)
            else
              if u.val < 55 then (⟨22, by decide⟩, ⟨57, by decide⟩, ⟨59, by decide⟩) else (⟨35, by decide⟩, ⟨56, by decide⟩, ⟨57, by decide⟩)
        else
          if u.val < 58 then
            if u.val < 57 then (⟨60, by decide⟩, ⟨57, by decide⟩, ⟨55, by decide⟩) else (⟨54, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩)
          else
            if u.val < 59 then
              (⟨14, by decide⟩, ⟨59, by decide⟩, ⟨60, by decide⟩)
            else
              if u.val < 60 then (⟨54, by decide⟩, ⟨60, by decide⟩, ⟨58, by decide⟩) else (⟨56, by decide⟩, ⟨58, by decide⟩, ⟨59, by decide⟩)
    else
      if u.val < 71 then
        if u.val < 66 then
          if u.val < 63 then
            if u.val < 62 then (⟨32, by decide⟩, ⟨64, by decide⟩, ⟨66, by decide⟩) else (⟨38, by decide⟩, ⟨63, by decide⟩, ⟨64, by decide⟩)
          else
            if u.val < 64 then
              (⟨67, by decide⟩, ⟨64, by decide⟩, ⟨62, by decide⟩)
            else
              if u.val < 65 then (⟨61, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩) else (⟨21, by decide⟩, ⟨66, by decide⟩, ⟨67, by decide⟩)
        else
          if u.val < 68 then
            if u.val < 67 then (⟨61, by decide⟩, ⟨67, by decide⟩, ⟨65, by decide⟩) else (⟨63, by decide⟩, ⟨65, by decide⟩, ⟨66, by decide⟩)
          else
            if u.val < 69 then
              (⟨0, by decide⟩, ⟨71, by decide⟩, ⟨73, by decide⟩)
            else
              if u.val < 70 then (⟨29, by decide⟩, ⟨70, by decide⟩, ⟨71, by decide⟩) else (⟨74, by decide⟩, ⟨71, by decide⟩, ⟨69, by decide⟩)
      else
        if u.val < 76 then
          if u.val < 73 then
            if u.val < 72 then (⟨68, by decide⟩, ⟨69, by decide⟩, ⟨70, by decide⟩) else (⟨37, by decide⟩, ⟨73, by decide⟩, ⟨74, by decide⟩)
          else
            if u.val < 74 then
              (⟨68, by decide⟩, ⟨74, by decide⟩, ⟨72, by decide⟩)
            else
              if u.val < 75 then (⟨70, by decide⟩, ⟨72, by decide⟩, ⟨73, by decide⟩) else (⟨42, by decide⟩, ⟨78, by decide⟩, ⟨80, by decide⟩)
        else
          if u.val < 79 then
            if u.val < 77 then
              (⟨7, by decide⟩, ⟨77, by decide⟩, ⟨78, by decide⟩)
            else
              if u.val < 78 then (⟨81, by decide⟩, ⟨78, by decide⟩, ⟨76, by decide⟩) else (⟨75, by decide⟩, ⟨76, by decide⟩, ⟨77, by decide⟩)
          else
            if u.val < 80 then
              (⟨36, by decide⟩, ⟨80, by decide⟩, ⟨81, by decide⟩)
            else
              if u.val < 81 then (⟨75, by decide⟩, ⟨81, by decide⟩, ⟨79, by decide⟩) else (⟨77, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩)

def rot (u : Fin 82) (i : Fin 3) : Fin 82 :=
  match i with
  | ⟨0, _⟩ => (rotTriple u).1
  | ⟨1, _⟩ => (rotTriple u).2.1
  | ⟨2, _⟩ => (rotTriple u).2.2

def adjBool (u v : Fin 82) : Bool :=
  let r := rotTriple u
  (r.1 == v) || (r.2.1 == v) || (r.2.2 == v)

private lemma adjBool_eq_true_iff (u v : Fin 82) :
    adjBool u v = true ↔ ∃ i : Fin 3, rot u i = v := by
  constructor
  · intro h
    simp only [adjBool, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    match i, hi with
    | 0, _ => simp [adjBool, rot]
    | 1, _ => simp [adjBool, rot]
    | 2, _ => simp [adjBool, rot]

private lemma rot_ne_self : ∀ u : Fin 82, ∀ i : Fin 3, rot u i ≠ u := by decide
private lemma rot_inj : ∀ u : Fin 82, ∀ i j : Fin 3, rot u i = rot u j → i = j := by decide
private lemma rot_symm_exists : ∀ u : Fin 82, ∀ i : Fin 3, ∃ j : Fin 3, rot (rot u i) j = u := by decide

private lemma adjBool_symm : Std.Symm (fun u v => adjBool u v = true) :=
  ⟨fun u v huv => by
    rw [adjBool_eq_true_iff] at huv ⊢
    rcases huv with ⟨i, rfl⟩
    exact rot_symm_exists u i⟩

private lemma adjBool_loopless : Std.Irrefl (fun u v => adjBool u v = true) :=
  ⟨fun u hu => by
    rw [adjBool_eq_true_iff] at hu
    rcases hu with ⟨i, hi⟩
    exact rot_ne_self u i hi⟩

def deVallibusToroidal82 : SimpleGraph (Fin 82) where
  Adj u v := adjBool u v = true
  symm := adjBool_symm
  loopless := adjBool_loopless

instance : DecidableRel deVallibusToroidal82.Adj :=
  fun u v => inferInstanceAs (Decidable (adjBool u v = true))

private lemma adj_iff_exists_rot (u v : Fin 82) :
    deVallibusToroidal82.Adj u v ↔ ∃ i : Fin 3, rot u i = v :=
  adjBool_eq_true_iff u v

/-! ## Section 2. 3-Regularity, Edge Count, and Connectedness -/

lemma neighborFinset_eq_rot (u : Fin 82) :
    deVallibusToroidal82.neighborFinset u = {rot u 0, rot u 1, rot u 2} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, adj_iff_exists_rot, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    match i, hi with
    | 0, _ => left; rfl
    | 1, _ => right; left; rfl
    | 2, _ => right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem deVallibusToroidal82_cubic : ∀ v : Fin 82, deVallibusToroidal82.degree v = 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq_rot]
  have h01 : rot v 0 ≠ rot v 1 := fun h => absurd (rot_inj v 0 1 h) (by decide)
  have h02 : rot v 0 ≠ rot v 2 := fun h => absurd (rot_inj v 0 2 h) (by decide)
  have h12 : rot v 1 ≠ rot v 2 := fun h => absurd (rot_inj v 1 2 h) (by decide)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h12]
  · simp [h01, h02]

theorem deVallibusToroidal82_card_edges : deVallibusToroidal82.edgeFinset.card = 123 := by
  have hsum := deVallibusToroidal82.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 82, deVallibusToroidal82.degree v = 246 := by simp [deVallibusToroidal82_cubic]
  omega

def bfsParent (u : Fin 82) : Fin 82 :=
  if u.val < 41 then
    if u.val < 20 then
      if u.val < 10 then
        if u.val < 5 then
          if u.val < 2 then
            if u.val < 1 then ⟨0, by decide⟩ else ⟨3, by decide⟩
          else
            if u.val < 3 then
              ⟨3, by decide⟩
            else
              if u.val < 4 then ⟨0, by decide⟩ else ⟨5, by decide⟩
        else
          if u.val < 7 then
            if u.val < 6 then ⟨0, by decide⟩ else ⟨5, by decide⟩
          else
            if u.val < 8 then
              ⟨12, by decide⟩
            else
              if u.val < 9 then ⟨9, by decide⟩ else ⟨13, by decide⟩
      else
        if u.val < 15 then
          if u.val < 12 then
            if u.val < 11 then ⟨7, by decide⟩ else ⟨48, by decide⟩
          else
            if u.val < 13 then
              ⟨11, by decide⟩
            else
              if u.val < 14 then ⟨11, by decide⟩ else ⟨19, by decide⟩
        else
          if u.val < 17 then
            if u.val < 16 then ⟨16, by decide⟩ else ⟨20, by decide⟩
          else
            if u.val < 18 then
              ⟨14, by decide⟩
            else
              if u.val < 19 then ⟨46, by decide⟩ else ⟨18, by decide⟩
    else
      if u.val < 30 then
        if u.val < 25 then
          if u.val < 22 then
            if u.val < 21 then ⟨18, by decide⟩ else ⟨26, by decide⟩
          else
            if u.val < 23 then
              ⟨23, by decide⟩
            else
              if u.val < 24 then ⟨27, by decide⟩ else ⟨21, by decide⟩
        else
          if u.val < 27 then
            if u.val < 26 then ⟨49, by decide⟩ else ⟨25, by decide⟩
          else
            if u.val < 28 then
              ⟨25, by decide⟩
            else
              if u.val < 29 then ⟨31, by decide⟩ else ⟨69, by decide⟩
      else
        if u.val < 35 then
          if u.val < 32 then
            if u.val < 31 then ⟨29, by decide⟩ else ⟨29, by decide⟩
          else
            if u.val < 33 then
              ⟨34, by decide⟩
            else
              if u.val < 34 then ⟨34, by decide⟩ else ⟨30, by decide⟩
        else
          if u.val < 38 then
            if u.val < 36 then
              ⟨37, by decide⟩
            else
              if u.val < 37 then ⟨37, by decide⟩ else ⟨72, by decide⟩
          else
            if u.val < 39 then
              ⟨41, by decide⟩
            else
              if u.val < 40 then ⟨47, by decide⟩ else ⟨39, by decide⟩
  else
    if u.val < 61 then
      if u.val < 51 then
        if u.val < 46 then
          if u.val < 43 then
            if u.val < 42 then ⟨39, by decide⟩ else ⟨44, by decide⟩
          else
            if u.val < 44 then
              ⟨44, by decide⟩
            else
              if u.val < 45 then ⟨40, by decide⟩ else ⟨4, by decide⟩
        else
          if u.val < 48 then
            if u.val < 47 then ⟨45, by decide⟩ else ⟨45, by decide⟩
          else
            if u.val < 49 then
              ⟨50, by decide⟩
            else
              if u.val < 50 then ⟨50, by decide⟩ else ⟨1, by decide⟩
      else
        if u.val < 56 then
          if u.val < 53 then
            if u.val < 52 then ⟨52, by decide⟩ else ⟨28, by decide⟩
          else
            if u.val < 54 then
              ⟨52, by decide⟩
            else
              if u.val < 55 then ⟨57, by decide⟩ else ⟨35, by decide⟩
        else
          if u.val < 58 then
            if u.val < 57 then ⟨55, by decide⟩ else ⟨55, by decide⟩
          else
            if u.val < 59 then
              ⟨14, by decide⟩
            else
              if u.val < 60 then ⟨60, by decide⟩ else ⟨56, by decide⟩
    else
      if u.val < 71 then
        if u.val < 66 then
          if u.val < 63 then
            if u.val < 62 then ⟨32, by decide⟩ else ⟨38, by decide⟩
          else
            if u.val < 64 then
              ⟨62, by decide⟩
            else
              if u.val < 65 then ⟨61, by decide⟩ else ⟨21, by decide⟩
        else
          if u.val < 68 then
            if u.val < 67 then ⟨61, by decide⟩ else ⟨65, by decide⟩
          else
            if u.val < 69 then
              ⟨0, by decide⟩
            else
              if u.val < 70 then ⟨71, by decide⟩ else ⟨71, by decide⟩
      else
        if u.val < 76 then
          if u.val < 73 then
            if u.val < 72 then ⟨68, by decide⟩ else ⟨73, by decide⟩
          else
            if u.val < 74 then
              ⟨68, by decide⟩
            else
              if u.val < 75 then ⟨73, by decide⟩ else ⟨80, by decide⟩
        else
          if u.val < 79 then
            if u.val < 77 then
              ⟨7, by decide⟩
            else
              if u.val < 78 then ⟨81, by decide⟩ else ⟨75, by decide⟩
          else
            if u.val < 80 then
              ⟨36, by decide⟩
            else
              if u.val < 81 then ⟨79, by decide⟩ else ⟨79, by decide⟩

def bfsDepth (u : Fin 82) : ℕ :=
  if u.val < 41 then
    if u.val < 20 then
      if u.val < 10 then
        if u.val < 5 then
          if u.val < 2 then
            if u.val < 1 then 0 else 2
          else
            if u.val < 3 then
              2
            else
              if u.val < 4 then 1 else 2
        else
          if u.val < 7 then
            if u.val < 6 then 1 else 2
          else
            if u.val < 8 then
              7
            else
              if u.val < 9 then 8 else 7
      else
        if u.val < 15 then
          if u.val < 12 then
            if u.val < 11 then 8 else 5
          else
            if u.val < 13 then
              6
            else
              if u.val < 14 then 6 else 7
        else
          if u.val < 17 then
            if u.val < 16 then 8 else 7
          else
            if u.val < 18 then
              8
            else
              if u.val < 19 then 5 else 6
    else
      if u.val < 30 then
        if u.val < 25 then
          if u.val < 22 then
            if u.val < 21 then 6 else 7
          else
            if u.val < 23 then
              8
            else
              if u.val < 24 then 7 else 8
        else
          if u.val < 27 then
            if u.val < 26 then 5 else 6
          else
            if u.val < 28 then
              6
            else
              if u.val < 29 then 6 else 4
      else
        if u.val < 35 then
          if u.val < 32 then
            if u.val < 31 then 5 else 5
          else
            if u.val < 33 then
              7
            else
              if u.val < 34 then 7 else 6
        else
          if u.val < 38 then
            if u.val < 36 then
              5
            else
              if u.val < 37 then 5 else 4
          else
            if u.val < 39 then
              7
            else
              if u.val < 40 then 5 else 6
  else
    if u.val < 61 then
      if u.val < 51 then
        if u.val < 46 then
          if u.val < 43 then
            if u.val < 42 then 6 else 8
          else
            if u.val < 44 then
              8
            else
              if u.val < 45 then 7 else 3
        else
          if u.val < 48 then
            if u.val < 47 then 4 else 4
          else
            if u.val < 49 then
              4
            else
              if u.val < 50 then 4 else 3
      else
        if u.val < 56 then
          if u.val < 53 then
            if u.val < 52 then 8 else 7
          else
            if u.val < 54 then
              8
            else
              if u.val < 55 then 8 else 6
        else
          if u.val < 58 then
            if u.val < 57 then 7 else 7
          else
            if u.val < 59 then
              8
            else
              if u.val < 60 then 9 else 8
    else
      if u.val < 71 then
        if u.val < 66 then
          if u.val < 63 then
            if u.val < 62 then 8 else 8
          else
            if u.val < 64 then
              9
            else
              if u.val < 65 then 9 else 8
        else
          if u.val < 68 then
            if u.val < 67 then 9 else 9
          else
            if u.val < 69 then
              1
            else
              if u.val < 70 then 3 else 3
      else
        if u.val < 76 then
          if u.val < 73 then
            if u.val < 72 then 2 else 3
          else
            if u.val < 74 then
              2
            else
              if u.val < 75 then 3 else 8
        else
          if u.val < 79 then
            if u.val < 77 then
              8
            else
              if u.val < 78 then 8 else 9
          else
            if u.val < 80 then
              6
            else
              if u.val < 81 then 7 else 7

private lemma bfs_root_of_depth_zero : ∀ u : Fin 82, bfsDepth u = 0 → u = ⟨0, by decide⟩ := by decide
private lemma bfs_parent_step : ∀ u : Fin 82, bfsDepth u ≠ 0 → adjBool u (bfsParent u) = true ∧ bfsDepth (bfsParent u) < bfsDepth u := by decide

private lemma reachable_to_zero (u : Fin 82) : deVallibusToroidal82.Reachable u ⟨0, by decide⟩ := by
  suffices ∀ d : ℕ, ∀ v : Fin 82, bfsDepth v = d → deVallibusToroidal82.Reachable v ⟨0, by decide⟩ from this (bfsDepth u) u rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro v hv
    by_cases h0 : d = 0
    · subst h0; rw [bfs_root_of_depth_zero v hv]
    · have hne : bfsDepth v ≠ 0 := by omega
      obtain ⟨hadj, hlt⟩ := bfs_parent_step v hne
      have hreach : deVallibusToroidal82.Reachable (bfsParent v) ⟨0, by decide⟩ := ih (bfsDepth (bfsParent v)) (by omega) (bfsParent v) rfl
      exact (SimpleGraph.Adj.reachable hadj).trans hreach

theorem deVallibusToroidal82_connected : deVallibusToroidal82.Connected where
  preconnected u v := (reachable_to_zero u).trans (reachable_to_zero v).symm
  nonempty := ⟨⟨0, by decide⟩⟩

/-! ## Section 4. Exact Forbidden-Cycle Absence (`{4,8,12,16}`) -/

private lemma walk_length_ge_potential {V : Type*} {G : SimpleGraph V}
    (P : V → Prop) (f : V → ℕ)
    (hf : ∀ x y : V, G.Adj x y → P x → P y → f y ≤ f x + 1) :
    ∀ {u v : V} (w : G.Walk u v), (∀ z ∈ w.support, P z) → f v ≤ f u + w.length
  | _, _, .nil, _ => by simp
  | u, v, .cons (v := y) h w, hP => by
    have hPu : P u := hP u (by simp)
    have hPw : ∀ z ∈ w.support, P z := fun z hz => hP z (by simp [hz])
    have hPy : P y := hPw y (Walk.start_mem_support w)
    have hstep := hf u y h hPu hPy
    have hrest := walk_length_ge_potential P f hf w hPw
    simp only [Walk.length_cons]; omega

private lemma no_common_other_neighbor : ∀ (a : Fin 82) (i j k : Fin 3), i ≠ k → rot (rot a i) j ≠ a → adjBool (rot (rot a i) j) (rot a k) = false := by decide

theorem deVallibusToroidal82_no_C4 : ∀ (u : Fin 82) (p : deVallibusToroidal82.Walk u u), p.IsCycle → p.length ≠ 4 := by
  intro u p hp hlen
  match p with
  | .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))) =>
    rename_i b c d
    have hnodup : [b, c, d, u].Nodup := by simpa using hp.support_nodup
    have hcu : c ≠ u := by intro h; subst h; simp at hnodup
    have hbd : b ≠ d := by intro h; subst h; simp at hnodup
    rcases (adj_iff_exists_rot u b).mp h1 with ⟨i, rfl⟩
    rcases (adj_iff_exists_rot (rot u i) c).mp h2 with ⟨j, rfl⟩
    rcases (adj_iff_exists_rot u d).mp h4.symm with ⟨k, rfl⟩
    have hik : i ≠ k := fun h => hbd (by rw [h])
    have hno := no_common_other_neighbor u i j k hik hcu
    have hcd : adjBool (rot (rot u i) j) (rot u k) = true := h3
    rw [hno] at hcd; exact Bool.false_ne_true hcd
  | .nil => simp at hlen
  | .cons _ .nil => simp at hlen
  | .cons _ (.cons _ .nil) => simp at hlen
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hlen
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hlen

/-! ### 4.1 Universal Quotient Graph `Q` (`B = 14`) & 1-Lipschitz Corner Potentials -/

def block (u : Fin 82) : Fin 14 :=
  if u.val < 41 then
    if u.val < 20 then
      if u.val < 10 then
        if u.val < 5 then
          if u.val < 2 then
            if u.val < 1 then ⟨0, by decide⟩ else ⟨0, by decide⟩
          else
            if u.val < 3 then
              ⟨0, by decide⟩
            else
              if u.val < 4 then ⟨0, by decide⟩ else ⟨0, by decide⟩
        else
          if u.val < 7 then
            if u.val < 6 then ⟨0, by decide⟩ else ⟨0, by decide⟩
          else
            if u.val < 8 then
              ⟨1, by decide⟩
            else
              if u.val < 9 then ⟨1, by decide⟩ else ⟨1, by decide⟩
      else
        if u.val < 15 then
          if u.val < 12 then
            if u.val < 11 then ⟨1, by decide⟩ else ⟨1, by decide⟩
          else
            if u.val < 13 then
              ⟨1, by decide⟩
            else
              if u.val < 14 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        else
          if u.val < 17 then
            if u.val < 16 then ⟨2, by decide⟩ else ⟨2, by decide⟩
          else
            if u.val < 18 then
              ⟨2, by decide⟩
            else
              if u.val < 19 then ⟨2, by decide⟩ else ⟨2, by decide⟩
    else
      if u.val < 30 then
        if u.val < 25 then
          if u.val < 22 then
            if u.val < 21 then ⟨2, by decide⟩ else ⟨3, by decide⟩
          else
            if u.val < 23 then
              ⟨3, by decide⟩
            else
              if u.val < 24 then ⟨3, by decide⟩ else ⟨3, by decide⟩
        else
          if u.val < 27 then
            if u.val < 26 then ⟨3, by decide⟩ else ⟨3, by decide⟩
          else
            if u.val < 28 then
              ⟨3, by decide⟩
            else
              if u.val < 29 then ⟨4, by decide⟩ else ⟨4, by decide⟩
      else
        if u.val < 35 then
          if u.val < 32 then
            if u.val < 31 then ⟨4, by decide⟩ else ⟨4, by decide⟩
          else
            if u.val < 33 then
              ⟨4, by decide⟩
            else
              if u.val < 34 then ⟨4, by decide⟩ else ⟨4, by decide⟩
        else
          if u.val < 38 then
            if u.val < 36 then
              ⟨5, by decide⟩
            else
              if u.val < 37 then ⟨5, by decide⟩ else ⟨5, by decide⟩
          else
            if u.val < 39 then
              ⟨6, by decide⟩
            else
              if u.val < 40 then ⟨6, by decide⟩ else ⟨6, by decide⟩
  else
    if u.val < 61 then
      if u.val < 51 then
        if u.val < 46 then
          if u.val < 43 then
            if u.val < 42 then ⟨6, by decide⟩ else ⟨6, by decide⟩
          else
            if u.val < 44 then
              ⟨6, by decide⟩
            else
              if u.val < 45 then ⟨6, by decide⟩ else ⟨7, by decide⟩
        else
          if u.val < 48 then
            if u.val < 47 then ⟨7, by decide⟩ else ⟨7, by decide⟩
          else
            if u.val < 49 then
              ⟨8, by decide⟩
            else
              if u.val < 50 then ⟨8, by decide⟩ else ⟨8, by decide⟩
      else
        if u.val < 56 then
          if u.val < 53 then
            if u.val < 52 then ⟨9, by decide⟩ else ⟨9, by decide⟩
          else
            if u.val < 54 then
              ⟨9, by decide⟩
            else
              if u.val < 55 then ⟨10, by decide⟩ else ⟨10, by decide⟩
        else
          if u.val < 58 then
            if u.val < 57 then ⟨10, by decide⟩ else ⟨10, by decide⟩
          else
            if u.val < 59 then
              ⟨10, by decide⟩
            else
              if u.val < 60 then ⟨10, by decide⟩ else ⟨10, by decide⟩
    else
      if u.val < 71 then
        if u.val < 66 then
          if u.val < 63 then
            if u.val < 62 then ⟨11, by decide⟩ else ⟨11, by decide⟩
          else
            if u.val < 64 then
              ⟨11, by decide⟩
            else
              if u.val < 65 then ⟨11, by decide⟩ else ⟨11, by decide⟩
        else
          if u.val < 68 then
            if u.val < 67 then ⟨11, by decide⟩ else ⟨11, by decide⟩
          else
            if u.val < 69 then
              ⟨12, by decide⟩
            else
              if u.val < 70 then ⟨12, by decide⟩ else ⟨12, by decide⟩
      else
        if u.val < 76 then
          if u.val < 73 then
            if u.val < 72 then ⟨12, by decide⟩ else ⟨12, by decide⟩
          else
            if u.val < 74 then
              ⟨12, by decide⟩
            else
              if u.val < 75 then ⟨12, by decide⟩ else ⟨13, by decide⟩
        else
          if u.val < 79 then
            if u.val < 77 then
              ⟨13, by decide⟩
            else
              if u.val < 78 then ⟨13, by decide⟩ else ⟨13, by decide⟩
          else
            if u.val < 80 then
              ⟨13, by decide⟩
            else
              if u.val < 81 then ⟨13, by decide⟩ else ⟨13, by decide⟩

def blockCard (b : Fin 14) : ℕ :=
  if b.val < 7 then
    if b.val < 3 then
      if b.val < 1 then
        7
      else
        if b.val < 2 then 7 else 7
    else
      if b.val < 5 then
        if b.val < 4 then 7 else 7
      else
        if b.val < 6 then 3 else 7
  else
    if b.val < 10 then
      if b.val < 8 then
        3
      else
        if b.val < 9 then 3 else 3
    else
      if b.val < 12 then
        if b.val < 11 then 7 else 7
      else
        if b.val < 13 then 7 else 7

def baseRotTriple (b : Fin 14) : Fin 14 × Fin 14 × Fin 14 :=
  if b.val < 7 then
    if b.val < 3 then
      if b.val < 1 then
        (⟨12, by decide⟩, ⟨8, by decide⟩, ⟨7, by decide⟩)
      else
        if b.val < 2 then (⟨13, by decide⟩, ⟨9, by decide⟩, ⟨8, by decide⟩) else (⟨7, by decide⟩, ⟨10, by decide⟩, ⟨9, by decide⟩)
    else
      if b.val < 5 then
        if b.val < 4 then (⟨8, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩) else (⟨9, by decide⟩, ⟨12, by decide⟩, ⟨11, by decide⟩)
      else
        if b.val < 6 then (⟨10, by decide⟩, ⟨13, by decide⟩, ⟨12, by decide⟩) else (⟨11, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩)
  else
    if b.val < 10 then
      if b.val < 8 then
        (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩)
      else
        if b.val < 9 then (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩) else (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩)
    else
      if b.val < 12 then
        if b.val < 11 then (⟨3, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩) else (⟨4, by decide⟩, ⟨6, by decide⟩, ⟨3, by decide⟩)
      else
        if b.val < 13 then (⟨5, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩) else (⟨6, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩)

def baseRot (b : Fin 14) (i : Fin 3) : Fin 14 :=
  match i with
  | ⟨0, _⟩ => (baseRotTriple b).1
  | ⟨1, _⟩ => (baseRotTriple b).2.1
  | ⟨2, _⟩ => (baseRotTriple b).2.2

def baseAdj (a b : Fin 14) : Bool :=
  let r := baseRotTriple a
  (r.1 == b) || (r.2.1 == b) || (r.2.2 == b)

def port (b nb : Fin 14) : Fin 82 :=
  match b, nb with
  | ⟨0, _⟩, ⟨12, _⟩ => ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨8, _⟩ => ⟨1, by decide⟩
  | ⟨0, _⟩, ⟨7, _⟩ => ⟨4, by decide⟩
  | ⟨1, _⟩, ⟨13, _⟩ => ⟨7, by decide⟩
  | ⟨1, _⟩, ⟨9, _⟩ => ⟨8, by decide⟩
  | ⟨1, _⟩, ⟨8, _⟩ => ⟨11, by decide⟩
  | ⟨2, _⟩, ⟨7, _⟩ => ⟨18, by decide⟩
  | ⟨2, _⟩, ⟨10, _⟩ => ⟨14, by decide⟩
  | ⟨2, _⟩, ⟨9, _⟩ => ⟨15, by decide⟩
  | ⟨3, _⟩, ⟨8, _⟩ => ⟨25, by decide⟩
  | ⟨3, _⟩, ⟨11, _⟩ => ⟨21, by decide⟩
  | ⟨3, _⟩, ⟨10, _⟩ => ⟨22, by decide⟩
  | ⟨4, _⟩, ⟨9, _⟩ => ⟨28, by decide⟩
  | ⟨4, _⟩, ⟨12, _⟩ => ⟨29, by decide⟩
  | ⟨4, _⟩, ⟨11, _⟩ => ⟨32, by decide⟩
  | ⟨5, _⟩, ⟨10, _⟩ => ⟨35, by decide⟩
  | ⟨5, _⟩, ⟨13, _⟩ => ⟨36, by decide⟩
  | ⟨5, _⟩, ⟨12, _⟩ => ⟨37, by decide⟩
  | ⟨6, _⟩, ⟨11, _⟩ => ⟨38, by decide⟩
  | ⟨6, _⟩, ⟨7, _⟩ => ⟨39, by decide⟩
  | ⟨6, _⟩, ⟨13, _⟩ => ⟨42, by decide⟩
  | ⟨7, _⟩, ⟨0, _⟩ => ⟨45, by decide⟩
  | ⟨7, _⟩, ⟨2, _⟩ => ⟨46, by decide⟩
  | ⟨7, _⟩, ⟨6, _⟩ => ⟨47, by decide⟩
  | ⟨8, _⟩, ⟨1, _⟩ => ⟨48, by decide⟩
  | ⟨8, _⟩, ⟨3, _⟩ => ⟨49, by decide⟩
  | ⟨8, _⟩, ⟨0, _⟩ => ⟨50, by decide⟩
  | ⟨9, _⟩, ⟨2, _⟩ => ⟨51, by decide⟩
  | ⟨9, _⟩, ⟨4, _⟩ => ⟨52, by decide⟩
  | ⟨9, _⟩, ⟨1, _⟩ => ⟨53, by decide⟩
  | ⟨10, _⟩, ⟨3, _⟩ => ⟨54, by decide⟩
  | ⟨10, _⟩, ⟨5, _⟩ => ⟨55, by decide⟩
  | ⟨10, _⟩, ⟨2, _⟩ => ⟨58, by decide⟩
  | ⟨11, _⟩, ⟨4, _⟩ => ⟨61, by decide⟩
  | ⟨11, _⟩, ⟨6, _⟩ => ⟨62, by decide⟩
  | ⟨11, _⟩, ⟨3, _⟩ => ⟨65, by decide⟩
  | ⟨12, _⟩, ⟨5, _⟩ => ⟨72, by decide⟩
  | ⟨12, _⟩, ⟨0, _⟩ => ⟨68, by decide⟩
  | ⟨12, _⟩, ⟨4, _⟩ => ⟨69, by decide⟩
  | ⟨13, _⟩, ⟨6, _⟩ => ⟨75, by decide⟩
  | ⟨13, _⟩, ⟨1, _⟩ => ⟨76, by decide⟩
  | ⟨13, _⟩, ⟨5, _⟩ => ⟨79, by decide⟩
  | _, _ => ⟨0, by decide⟩

def cornerMin (a b c : Fin 14) : ℕ :=
  match a, b, c with
  | ⟨12, _⟩, ⟨0, _⟩, ⟨8, _⟩ => 2
  | ⟨12, _⟩, ⟨0, _⟩, ⟨7, _⟩ => 2
  | ⟨8, _⟩, ⟨0, _⟩, ⟨12, _⟩ => 2
  | ⟨8, _⟩, ⟨0, _⟩, ⟨7, _⟩ => 3
  | ⟨7, _⟩, ⟨0, _⟩, ⟨12, _⟩ => 2
  | ⟨7, _⟩, ⟨0, _⟩, ⟨8, _⟩ => 3
  | ⟨13, _⟩, ⟨1, _⟩, ⟨9, _⟩ => 2
  | ⟨13, _⟩, ⟨1, _⟩, ⟨8, _⟩ => 2
  | ⟨9, _⟩, ⟨1, _⟩, ⟨13, _⟩ => 2
  | ⟨9, _⟩, ⟨1, _⟩, ⟨8, _⟩ => 3
  | ⟨8, _⟩, ⟨1, _⟩, ⟨13, _⟩ => 2
  | ⟨8, _⟩, ⟨1, _⟩, ⟨9, _⟩ => 3
  | ⟨7, _⟩, ⟨2, _⟩, ⟨10, _⟩ => 2
  | ⟨7, _⟩, ⟨2, _⟩, ⟨9, _⟩ => 3
  | ⟨10, _⟩, ⟨2, _⟩, ⟨7, _⟩ => 2
  | ⟨10, _⟩, ⟨2, _⟩, ⟨9, _⟩ => 2
  | ⟨9, _⟩, ⟨2, _⟩, ⟨7, _⟩ => 3
  | ⟨9, _⟩, ⟨2, _⟩, ⟨10, _⟩ => 2
  | ⟨8, _⟩, ⟨3, _⟩, ⟨11, _⟩ => 2
  | ⟨8, _⟩, ⟨3, _⟩, ⟨10, _⟩ => 3
  | ⟨11, _⟩, ⟨3, _⟩, ⟨8, _⟩ => 2
  | ⟨11, _⟩, ⟨3, _⟩, ⟨10, _⟩ => 2
  | ⟨10, _⟩, ⟨3, _⟩, ⟨8, _⟩ => 3
  | ⟨10, _⟩, ⟨3, _⟩, ⟨11, _⟩ => 2
  | ⟨9, _⟩, ⟨4, _⟩, ⟨12, _⟩ => 2
  | ⟨9, _⟩, ⟨4, _⟩, ⟨11, _⟩ => 2
  | ⟨12, _⟩, ⟨4, _⟩, ⟨9, _⟩ => 2
  | ⟨12, _⟩, ⟨4, _⟩, ⟨11, _⟩ => 3
  | ⟨11, _⟩, ⟨4, _⟩, ⟨9, _⟩ => 2
  | ⟨11, _⟩, ⟨4, _⟩, ⟨12, _⟩ => 3
  | ⟨10, _⟩, ⟨5, _⟩, ⟨13, _⟩ => 1
  | ⟨10, _⟩, ⟨5, _⟩, ⟨12, _⟩ => 1
  | ⟨13, _⟩, ⟨5, _⟩, ⟨10, _⟩ => 1
  | ⟨13, _⟩, ⟨5, _⟩, ⟨12, _⟩ => 1
  | ⟨12, _⟩, ⟨5, _⟩, ⟨10, _⟩ => 1
  | ⟨12, _⟩, ⟨5, _⟩, ⟨13, _⟩ => 1
  | ⟨11, _⟩, ⟨6, _⟩, ⟨7, _⟩ => 2
  | ⟨11, _⟩, ⟨6, _⟩, ⟨13, _⟩ => 2
  | ⟨7, _⟩, ⟨6, _⟩, ⟨11, _⟩ => 2
  | ⟨7, _⟩, ⟨6, _⟩, ⟨13, _⟩ => 3
  | ⟨13, _⟩, ⟨6, _⟩, ⟨11, _⟩ => 2
  | ⟨13, _⟩, ⟨6, _⟩, ⟨7, _⟩ => 3
  | ⟨0, _⟩, ⟨7, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨7, _⟩, ⟨6, _⟩ => 1
  | ⟨2, _⟩, ⟨7, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨7, _⟩, ⟨6, _⟩ => 1
  | ⟨6, _⟩, ⟨7, _⟩, ⟨0, _⟩ => 1
  | ⟨6, _⟩, ⟨7, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨8, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨8, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨8, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, ⟨8, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨8, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨8, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨9, _⟩, ⟨4, _⟩ => 1
  | ⟨2, _⟩, ⟨9, _⟩, ⟨1, _⟩ => 1
  | ⟨4, _⟩, ⟨9, _⟩, ⟨2, _⟩ => 1
  | ⟨4, _⟩, ⟨9, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨9, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨9, _⟩, ⟨4, _⟩ => 1
  | ⟨3, _⟩, ⟨10, _⟩, ⟨5, _⟩ => 2
  | ⟨3, _⟩, ⟨10, _⟩, ⟨2, _⟩ => 2
  | ⟨5, _⟩, ⟨10, _⟩, ⟨3, _⟩ => 2
  | ⟨5, _⟩, ⟨10, _⟩, ⟨2, _⟩ => 3
  | ⟨2, _⟩, ⟨10, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, ⟨10, _⟩, ⟨5, _⟩ => 3
  | ⟨4, _⟩, ⟨11, _⟩, ⟨6, _⟩ => 2
  | ⟨4, _⟩, ⟨11, _⟩, ⟨3, _⟩ => 2
  | ⟨6, _⟩, ⟨11, _⟩, ⟨4, _⟩ => 2
  | ⟨6, _⟩, ⟨11, _⟩, ⟨3, _⟩ => 3
  | ⟨3, _⟩, ⟨11, _⟩, ⟨4, _⟩ => 2
  | ⟨3, _⟩, ⟨11, _⟩, ⟨6, _⟩ => 3
  | ⟨5, _⟩, ⟨12, _⟩, ⟨0, _⟩ => 2
  | ⟨5, _⟩, ⟨12, _⟩, ⟨4, _⟩ => 3
  | ⟨0, _⟩, ⟨12, _⟩, ⟨5, _⟩ => 2
  | ⟨0, _⟩, ⟨12, _⟩, ⟨4, _⟩ => 2
  | ⟨4, _⟩, ⟨12, _⟩, ⟨5, _⟩ => 3
  | ⟨4, _⟩, ⟨12, _⟩, ⟨0, _⟩ => 2
  | ⟨6, _⟩, ⟨13, _⟩, ⟨1, _⟩ => 2
  | ⟨6, _⟩, ⟨13, _⟩, ⟨5, _⟩ => 2
  | ⟨1, _⟩, ⟨13, _⟩, ⟨6, _⟩ => 2
  | ⟨1, _⟩, ⟨13, _⟩, ⟨5, _⟩ => 3
  | ⟨5, _⟩, ⟨13, _⟩, ⟨6, _⟩ => 2
  | ⟨5, _⟩, ⟨13, _⟩, ⟨1, _⟩ => 3
  | _, _, _ => 0

def cornerPot (a b : Fin 14) (u : Fin 82) : ℕ :=
  match a, b with
  | ⟨12, _⟩, ⟨0, _⟩ => if 0 ≤ u.val ∧ u.val < 7 then (if u.val < 3 then (if u.val < 1 then 0 else (if u.val < 2 then 2 else 2)) else (if u.val < 5 then (if u.val < 4 then 1 else 2) else (if u.val < 6 then 1 else 2))) else 0
  | ⟨8, _⟩, ⟨0, _⟩ => if 0 ≤ u.val ∧ u.val < 7 then (if u.val < 3 then (if u.val < 1 then 2 else (if u.val < 2 then 0 else 1)) else (if u.val < 5 then (if u.val < 4 then 1 else 3) else (if u.val < 6 then 3 else 2))) else 0
  | ⟨7, _⟩, ⟨0, _⟩ => if 0 ≤ u.val ∧ u.val < 7 then (if u.val < 3 then (if u.val < 1 then 2 else (if u.val < 2 then 3 else 2)) else (if u.val < 5 then (if u.val < 4 then 3 else 0) else (if u.val < 6 then 1 else 1))) else 0
  | ⟨13, _⟩, ⟨1, _⟩ => if 7 ≤ u.val ∧ u.val < 14 then (if u.val < 10 then (if u.val < 8 then 0 else (if u.val < 9 then 2 else 2)) else (if u.val < 12 then (if u.val < 11 then 1 else 2) else (if u.val < 13 then 1 else 2))) else 0
  | ⟨9, _⟩, ⟨1, _⟩ => if 7 ≤ u.val ∧ u.val < 14 then (if u.val < 10 then (if u.val < 8 then 2 else (if u.val < 9 then 0 else 1)) else (if u.val < 12 then (if u.val < 11 then 1 else 3) else (if u.val < 13 then 3 else 2))) else 0
  | ⟨8, _⟩, ⟨1, _⟩ => if 7 ≤ u.val ∧ u.val < 14 then (if u.val < 10 then (if u.val < 8 then 2 else (if u.val < 9 then 3 else 2)) else (if u.val < 12 then (if u.val < 11 then 3 else 0) else (if u.val < 13 then 1 else 1))) else 0
  | ⟨7, _⟩, ⟨2, _⟩ => if 14 ≤ u.val ∧ u.val < 21 then (if u.val < 17 then (if u.val < 15 then 2 else (if u.val < 16 then 3 else 2)) else (if u.val < 19 then (if u.val < 18 then 3 else 0) else (if u.val < 20 then 1 else 1))) else 0
  | ⟨10, _⟩, ⟨2, _⟩ => if 14 ≤ u.val ∧ u.val < 21 then (if u.val < 17 then (if u.val < 15 then 0 else (if u.val < 16 then 2 else 2)) else (if u.val < 19 then (if u.val < 18 then 1 else 2) else (if u.val < 20 then 1 else 2))) else 0
  | ⟨9, _⟩, ⟨2, _⟩ => if 14 ≤ u.val ∧ u.val < 21 then (if u.val < 17 then (if u.val < 15 then 2 else (if u.val < 16 then 0 else 1)) else (if u.val < 19 then (if u.val < 18 then 1 else 3) else (if u.val < 20 then 3 else 2))) else 0
  | ⟨8, _⟩, ⟨3, _⟩ => if 21 ≤ u.val ∧ u.val < 28 then (if u.val < 24 then (if u.val < 22 then 2 else (if u.val < 23 then 3 else 2)) else (if u.val < 26 then (if u.val < 25 then 3 else 0) else (if u.val < 27 then 1 else 1))) else 0
  | ⟨11, _⟩, ⟨3, _⟩ => if 21 ≤ u.val ∧ u.val < 28 then (if u.val < 24 then (if u.val < 22 then 0 else (if u.val < 23 then 2 else 2)) else (if u.val < 26 then (if u.val < 25 then 1 else 2) else (if u.val < 27 then 1 else 2))) else 0
  | ⟨10, _⟩, ⟨3, _⟩ => if 21 ≤ u.val ∧ u.val < 28 then (if u.val < 24 then (if u.val < 22 then 2 else (if u.val < 23 then 0 else 1)) else (if u.val < 26 then (if u.val < 25 then 1 else 3) else (if u.val < 27 then 3 else 2))) else 0
  | ⟨9, _⟩, ⟨4, _⟩ => if 28 ≤ u.val ∧ u.val < 35 then (if u.val < 31 then (if u.val < 29 then 0 else (if u.val < 30 then 2 else 2)) else (if u.val < 33 then (if u.val < 32 then 1 else 2) else (if u.val < 34 then 1 else 2))) else 0
  | ⟨12, _⟩, ⟨4, _⟩ => if 28 ≤ u.val ∧ u.val < 35 then (if u.val < 31 then (if u.val < 29 then 2 else (if u.val < 30 then 0 else 1)) else (if u.val < 33 then (if u.val < 32 then 1 else 3) else (if u.val < 34 then 3 else 2))) else 0
  | ⟨11, _⟩, ⟨4, _⟩ => if 28 ≤ u.val ∧ u.val < 35 then (if u.val < 31 then (if u.val < 29 then 2 else (if u.val < 30 then 3 else 2)) else (if u.val < 33 then (if u.val < 32 then 3 else 0) else (if u.val < 34 then 1 else 1))) else 0
  | ⟨10, _⟩, ⟨5, _⟩ => if 35 ≤ u.val ∧ u.val < 38 then (if u.val < 36 then 0 else (if u.val < 37 then 1 else 1)) else 0
  | ⟨13, _⟩, ⟨5, _⟩ => if 35 ≤ u.val ∧ u.val < 38 then (if u.val < 36 then 1 else (if u.val < 37 then 0 else 1)) else 0
  | ⟨12, _⟩, ⟨5, _⟩ => if 35 ≤ u.val ∧ u.val < 38 then (if u.val < 36 then 1 else (if u.val < 37 then 1 else 0)) else 0
  | ⟨11, _⟩, ⟨6, _⟩ => if 38 ≤ u.val ∧ u.val < 45 then (if u.val < 41 then (if u.val < 39 then 0 else (if u.val < 40 then 2 else 2)) else (if u.val < 43 then (if u.val < 42 then 1 else 2) else (if u.val < 44 then 1 else 2))) else 0
  | ⟨7, _⟩, ⟨6, _⟩ => if 38 ≤ u.val ∧ u.val < 45 then (if u.val < 41 then (if u.val < 39 then 2 else (if u.val < 40 then 0 else 1)) else (if u.val < 43 then (if u.val < 42 then 1 else 3) else (if u.val < 44 then 3 else 2))) else 0
  | ⟨13, _⟩, ⟨6, _⟩ => if 38 ≤ u.val ∧ u.val < 45 then (if u.val < 41 then (if u.val < 39 then 2 else (if u.val < 40 then 3 else 2)) else (if u.val < 43 then (if u.val < 42 then 3 else 0) else (if u.val < 44 then 1 else 1))) else 0
  | ⟨0, _⟩, ⟨7, _⟩ => if 45 ≤ u.val ∧ u.val < 48 then (if u.val < 46 then 0 else (if u.val < 47 then 1 else 1)) else 0
  | ⟨2, _⟩, ⟨7, _⟩ => if 45 ≤ u.val ∧ u.val < 48 then (if u.val < 46 then 1 else (if u.val < 47 then 0 else 1)) else 0
  | ⟨6, _⟩, ⟨7, _⟩ => if 45 ≤ u.val ∧ u.val < 48 then (if u.val < 46 then 1 else (if u.val < 47 then 1 else 0)) else 0
  | ⟨1, _⟩, ⟨8, _⟩ => if 48 ≤ u.val ∧ u.val < 51 then (if u.val < 49 then 0 else (if u.val < 50 then 1 else 1)) else 0
  | ⟨3, _⟩, ⟨8, _⟩ => if 48 ≤ u.val ∧ u.val < 51 then (if u.val < 49 then 1 else (if u.val < 50 then 0 else 1)) else 0
  | ⟨0, _⟩, ⟨8, _⟩ => if 48 ≤ u.val ∧ u.val < 51 then (if u.val < 49 then 1 else (if u.val < 50 then 1 else 0)) else 0
  | ⟨2, _⟩, ⟨9, _⟩ => if 51 ≤ u.val ∧ u.val < 54 then (if u.val < 52 then 0 else (if u.val < 53 then 1 else 1)) else 0
  | ⟨4, _⟩, ⟨9, _⟩ => if 51 ≤ u.val ∧ u.val < 54 then (if u.val < 52 then 1 else (if u.val < 53 then 0 else 1)) else 0
  | ⟨1, _⟩, ⟨9, _⟩ => if 51 ≤ u.val ∧ u.val < 54 then (if u.val < 52 then 1 else (if u.val < 53 then 1 else 0)) else 0
  | ⟨3, _⟩, ⟨10, _⟩ => if 54 ≤ u.val ∧ u.val < 61 then (if u.val < 57 then (if u.val < 55 then 0 else (if u.val < 56 then 2 else 2)) else (if u.val < 59 then (if u.val < 58 then 1 else 2) else (if u.val < 60 then 1 else 2))) else 0
  | ⟨5, _⟩, ⟨10, _⟩ => if 54 ≤ u.val ∧ u.val < 61 then (if u.val < 57 then (if u.val < 55 then 2 else (if u.val < 56 then 0 else 1)) else (if u.val < 59 then (if u.val < 58 then 1 else 3) else (if u.val < 60 then 3 else 2))) else 0
  | ⟨2, _⟩, ⟨10, _⟩ => if 54 ≤ u.val ∧ u.val < 61 then (if u.val < 57 then (if u.val < 55 then 2 else (if u.val < 56 then 3 else 2)) else (if u.val < 59 then (if u.val < 58 then 3 else 0) else (if u.val < 60 then 1 else 1))) else 0
  | ⟨4, _⟩, ⟨11, _⟩ => if 61 ≤ u.val ∧ u.val < 68 then (if u.val < 64 then (if u.val < 62 then 0 else (if u.val < 63 then 2 else 2)) else (if u.val < 66 then (if u.val < 65 then 1 else 2) else (if u.val < 67 then 1 else 2))) else 0
  | ⟨6, _⟩, ⟨11, _⟩ => if 61 ≤ u.val ∧ u.val < 68 then (if u.val < 64 then (if u.val < 62 then 2 else (if u.val < 63 then 0 else 1)) else (if u.val < 66 then (if u.val < 65 then 1 else 3) else (if u.val < 67 then 3 else 2))) else 0
  | ⟨3, _⟩, ⟨11, _⟩ => if 61 ≤ u.val ∧ u.val < 68 then (if u.val < 64 then (if u.val < 62 then 2 else (if u.val < 63 then 3 else 2)) else (if u.val < 66 then (if u.val < 65 then 3 else 0) else (if u.val < 67 then 1 else 1))) else 0
  | ⟨5, _⟩, ⟨12, _⟩ => if 68 ≤ u.val ∧ u.val < 75 then (if u.val < 71 then (if u.val < 69 then 2 else (if u.val < 70 then 3 else 2)) else (if u.val < 73 then (if u.val < 72 then 3 else 0) else (if u.val < 74 then 1 else 1))) else 0
  | ⟨0, _⟩, ⟨12, _⟩ => if 68 ≤ u.val ∧ u.val < 75 then (if u.val < 71 then (if u.val < 69 then 0 else (if u.val < 70 then 2 else 2)) else (if u.val < 73 then (if u.val < 72 then 1 else 2) else (if u.val < 74 then 1 else 2))) else 0
  | ⟨4, _⟩, ⟨12, _⟩ => if 68 ≤ u.val ∧ u.val < 75 then (if u.val < 71 then (if u.val < 69 then 2 else (if u.val < 70 then 0 else 1)) else (if u.val < 73 then (if u.val < 72 then 1 else 3) else (if u.val < 74 then 3 else 2))) else 0
  | ⟨6, _⟩, ⟨13, _⟩ => if 75 ≤ u.val ∧ u.val < 82 then (if u.val < 78 then (if u.val < 76 then 0 else (if u.val < 77 then 2 else 2)) else (if u.val < 80 then (if u.val < 79 then 1 else 2) else (if u.val < 81 then 1 else 2))) else 0
  | ⟨1, _⟩, ⟨13, _⟩ => if 75 ≤ u.val ∧ u.val < 82 then (if u.val < 78 then (if u.val < 76 then 2 else (if u.val < 77 then 0 else 1)) else (if u.val < 80 then (if u.val < 79 then 1 else 3) else (if u.val < 81 then 3 else 2))) else 0
  | ⟨5, _⟩, ⟨13, _⟩ => if 75 ≤ u.val ∧ u.val < 82 then (if u.val < 78 then (if u.val < 76 then 2 else (if u.val < 77 then 3 else 2)) else (if u.val < 80 then (if u.val < 79 then 3 else 0) else (if u.val < 81 then 1 else 1))) else 0
  | _, _ => 0

private lemma baseAdj_eq_true_iff (a b : Fin 14) : baseAdj a b = true ↔ ∃ i : Fin 3, baseRot a i = b := by
  constructor
  · intro h; simp only [baseAdj, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    match i, hi with
    | 0, _ => simp [baseAdj, baseRot]
    | 1, _ => simp [baseAdj, baseRot]
    | 2, _ => simp [baseAdj, baseRot]

private lemma baseRot_ne_self : ∀ (b : Fin 14) (i : Fin 3), baseRot b i ≠ b := by decide
private lemma baseAdj_irrefl (b : Fin 14) : baseAdj b b = false := by
  cases h : baseAdj b b with
  | false => rfl
  | true => rcases (baseAdj_eq_true_iff b b).mp h with ⟨i, hi⟩; exact absurd hi (baseRot_ne_self b i)
private lemma baseAdj_symm_dart : ∀ (b : Fin 14) (i : Fin 3), baseAdj (baseRot b i) b = true := by decide
private lemma baseAdj_symm {a b : Fin 14} (h : baseAdj a b = true) : baseAdj b a = true := by
  rcases (baseAdj_eq_true_iff a b).mp h with ⟨i, rfl⟩; exact baseAdj_symm_dart a i
private lemma block_card_eq : ∀ b : Fin 14, (Finset.univ.filter (fun v : Fin 82 => block v = b)).card = blockCard b := by decide
private lemma inter_block_dart_spec : ∀ (u : Fin 82) (i : Fin 3), block u ≠ block (rot u i) → baseAdj (block u) (block (rot u i)) = true ∧ u = port (block u) (block (rot u i)) ∧ rot u i = port (block (rot u i)) (block u) := by decide
private lemma inter_block_adj_spec {u v : Fin 82} (h : deVallibusToroidal82.Adj u v) (hne : block u ≠ block v) : baseAdj (block u) (block v) = true ∧ u = port (block u) (block v) ∧ v = port (block v) (block u) := by
  rcases (adj_iff_exists_rot u v).mp h with ⟨i, rfl⟩; exact inter_block_dart_spec u i hne
private lemma cornerPot_start_dart : ∀ (b : Fin 14) (i : Fin 3), cornerPot (baseRot b i) b (port b (baseRot b i)) = 0 := by decide
private lemma cornerPot_end_dart : ∀ (b : Fin 14) (i j : Fin 3), i ≠ j → cornerMin (baseRot b i) b (baseRot b j) ≤ cornerPot (baseRot b i) b (port b (baseRot b j)) := by decide
private lemma cornerPot_lipschitz_dart : ∀ (b : Fin 14) (k : Fin 3) (u : Fin 82) (i : Fin 3), block u = b → block (rot u i) = b → cornerPot (baseRot b k) b (rot u i) ≤ cornerPot (baseRot b k) b u + 1 := by decide
private lemma cornerMin_ge_minStep_dart : ∀ (b : Fin 14) (i j : Fin 3), i ≠ j → 2 ≤ 1 + cornerMin (baseRot b i) b (baseRot b j) := by decide

private lemma intra_block_walk_ge_cornerMin {a b c : Fin 14} {u v : Fin 82}
    (hab : baseAdj a b = true) (hbc : baseAdj b c = true) (hac : a ≠ c)
    (hu : u = port b a) (hv : v = port b c) (w : deVallibusToroidal82.Walk u v)
    (hstay : ∀ z ∈ w.support, block z = b) : cornerMin a b c ≤ w.length := by
  rcases (baseAdj_eq_true_iff b a).mp (baseAdj_symm hab) with ⟨ia, rfl⟩
  rcases (baseAdj_eq_true_iff b c).mp hbc with ⟨ic, rfl⟩
  have hiaic : ia ≠ ic := fun h => hac (by rw [h])
  have hlip : ∀ x y : Fin 82, deVallibusToroidal82.Adj x y → block x = b → block y = b → cornerPot (baseRot b ia) b y ≤ cornerPot (baseRot b ia) b x + 1 := by
    intro x y hxy hx hy; rcases (adj_iff_exists_rot x y).mp hxy with ⟨i, rfl⟩; exact cornerPot_lipschitz_dart b ia x i hx hy
  have hpot := walk_length_ge_potential (fun z => block z = b) (cornerPot (baseRot b ia) b) hlip w hstay
  have hs : cornerPot (baseRot b ia) b u = 0 := hu ▸ cornerPot_start_dart b ia
  have he : cornerMin (baseRot b ia) b (baseRot b ic) ≤ cornerPot (baseRot b ia) b v := hv ▸ cornerPot_end_dart b ia ic hiaic
  omega

/-! ### 4.2 Universal Crossing-Cycle Decomposition & Simple Base-Cycle Theorem -/

private inductive ExitSplit {u v : Fin 82} (w : deVallibusToroidal82.Walk u v) where
  | stays (h : ∀ z ∈ w.support, block z = block u)
  | exits (p q : Fin 82) (w1 : deVallibusToroidal82.Walk u p) (h : deVallibusToroidal82.Adj p q) (w2 : deVallibusToroidal82.Walk q v)
      (heq : w = w1.append (.cons h w2))
      (hstay : ∀ z ∈ w1.support, block z = block u)
      (hdiff : block p ≠ block q)

private def splitAtFirstExit : ∀ {u v : Fin 82} (w : deVallibusToroidal82.Walk u v), ExitSplit w
  | u, _, .nil => .stays (by simp)
  | u, v, .cons (v := y) h w' =>
    if hdiff : block u ≠ block y then
      .exits u y .nil h w' rfl (by simp) hdiff
    else
      have heqB : block u = block y := Decidable.not_not.mp hdiff
      match splitAtFirstExit w' with
      | .stays hs => .stays (by
          intro z hz; simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · rfl
          · exact (hs z hz).trans heqB.symm)
      | .exits p q w1 hc w2 heq hs hd =>
        .exits p q (.cons h w1) hc w2 (by simp [heq]) (by
          intro z hz; simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · rfl
          · exact (hs z hz).trans heqB.symm) hd

private def interEdge (a b : Fin 14) : Sym2 (Fin 82) := s(port a b, port b a)
private def interEdges : Fin 14 → List (Fin 14) → List (Sym2 (Fin 82))
  | _, [] => []
  | prevB, b :: rest => interEdge prevB b :: interEdges b rest

private lemma interEdges_length (prevB : Fin 14) (bs : List (Fin 14)) : (interEdges prevB bs).length = bs.length := by
  induction bs generalizing prevB with
  | nil => rfl
  | cons b tl ih => simp [interEdges, ih]

private lemma interEdges_getElem (prevB : Fin 14) (bs : List (Fin 14)) (t : ℕ) (ht : t < bs.length) :
    (interEdges prevB bs)[t]'(by rw [interEdges_length]; exact ht) = interEdge (if _h0 : t = 0 then prevB else bs[t - 1]'(by omega)) (bs[t]'ht) := by
  induction bs generalizing prevB t with
  | nil => simp at ht
  | cons b tl ih =>
    cases t with
    | zero => simp [interEdges]
    | succ k =>
      cases k with
      | zero => simpa [interEdges] using ih b 0 (by simpa using ht)
      | succ m => simpa [interEdges] using ih b (m + 1) (by simpa using ht)

private lemma interEdge_symm (a b : Fin 14) : interEdge a b = interEdge b a := Sym2.eq_swap

private lemma cycle_blocks_nodup (bs : List (Fin 14)) (hne : bs ≠ [])
    (hadj : ∀ t : ℕ, (ht : t < bs.length) → baseAdj (bs[t]'ht) (bs[(t + 1) % bs.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))) = true)
    (he_nd : (interEdges (bs[bs.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) bs).Nodup) : bs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp at hij
  by_contra hne_ij
  have hne_val : i ≠ j := fun h => hne_ij (Fin.ext h)
  have hpos : 0 < bs.length := List.length_pos_of_ne_nil hne
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm (Ne.symm hne_ij) (Ne.symm hne_val) (by omega)
  set r := bs.length
  set b := bs[i]'hi
  set lastB := bs[r - 1]'(by omega)
  set E := interEdges lastB bs
  have hElen : E.length = r := interEdges_length lastB bs
  have hstep_ne : ∀ t (ht : t < r), bs[t]'ht ≠ bs[(t + 1) % r]'(Nat.mod_lt _ hpos) := by
    intro t ht heq; have h1 := hadj t ht
    rw [heq, baseAdj_irrefl] at h1; exact Bool.false_ne_true h1
  have hr2 : 2 ≤ r := by omega
  have hj_ne_i1 : j ≠ i + 1 := by
    intro heq; subst heq
    have hmod : (i + 1) % r = i + 1 := Nat.mod_eq_of_lt hj
    exact hstep_ne i hi (by simpa [hmod] using hij)
  have hnot_wrap : ¬ (i = 0 ∧ j = r - 1) := by
    rintro ⟨rfl, rfl⟩
    have hmod : (r - 1 + 1) % r = 0 := by rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    exact hstep_ne (r - 1) (by omega) (by simpa [hmod] using hij.symm)
  let p1 := i
  let p2 := (i + 1) % r
  let p3 := j
  let p4 := (j + 1) % r
  have hp2_eq : p2 = i + 1 := Nat.mod_eq_of_lt (by omega)
  have hp1_lt : p1 < E.length := by omega
  have hp2_lt : p2 < E.length := by rw [hElen]; exact Nat.mod_lt _ hpos
  have hp3_lt : p3 < E.length := by omega
  have hp4_lt : p4 < E.length := by rw [hElen]; exact Nat.mod_lt _ hpos
  have h12 : p1 ≠ p2 := by omega
  have h13 : p1 ≠ p3 := by omega
  have h23 : p2 ≠ p3 := by omega
  have h34 : p3 ≠ p4 := by
    by_cases hlast : j + 1 = r
    · have : p4 = 0 := by dsimp [p4]; rw [hlast, Nat.mod_self]
      omega
    · have : p4 = j + 1 := Nat.mod_eq_of_lt (by omega)
      omega
  have h14 : p1 ≠ p4 := by
    by_cases hlast : j + 1 = r
    · have : p4 = 0 := by dsimp [p4]; rw [hlast, Nat.mod_self]
      intro h; apply hnot_wrap; exact ⟨by omega, by omega⟩
    · have : p4 = j + 1 := Nat.mod_eq_of_lt (by omega)
      omega
  have h24 : p2 ≠ p4 := by
    by_cases hlast : j + 1 = r
    · have : p4 = 0 := by dsimp [p4]; rw [hlast, Nat.mod_self]
      omega
    · have : p4 = j + 1 := Nat.mod_eq_of_lt (by omega)
      omega
  have hprev_adj : ∀ (t : ℕ) (ht : t < r), baseAdj (bs[t]'ht) (if h0 : t = 0 then lastB else bs[t - 1]'(by omega)) = true := by
    intro t ht; split_ifs with h0
    · subst h0; have h1 := hadj (r - 1) (by omega)
      have hmod : (r - 1 + 1) % bs.length = 0 := by rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      exact baseAdj_symm (by simpa only [hmod] using h1)
    · have h1 := hadj (t - 1) (by omega)
      have hmod : (t - 1 + 1) % bs.length = t := by rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt ht
      exact baseAdj_symm (by simpa only [hmod] using h1)
  have hget_in : ∀ (t : ℕ) (ht : t < r), bs[t]'ht = b → ∃ s : Fin 3, E[t]'(by omega) = interEdge b (baseRot b s) := by
    intro t ht htb; have h1 := hprev_adj t ht; rw [htb] at h1
    rcases (baseAdj_eq_true_iff b _).mp h1 with ⟨s, hs⟩
    refine ⟨s, ?_⟩; rw [interEdges_getElem lastB bs t ht, htb, hs, interEdge_symm]
  have hget_out : ∀ (t : ℕ) (ht : t < r), bs[t]'ht = b → ∃ s : Fin 3, E[(t + 1) % r]'(by rw [hElen]; exact Nat.mod_lt _ hpos) = interEdge b (baseRot b s) := by
    intro t ht htb; have h1 := hadj t ht; rw [htb] at h1
    rcases (baseAdj_eq_true_iff b _).mp h1 with ⟨s, hs⟩
    refine ⟨s, ?_⟩; rw [interEdges_getElem lastB bs ((t + 1) % r) (Nat.mod_lt _ hpos)]
    by_cases hlast : t + 1 = r
    · have hmod : (t + 1) % r = 0 := by rw [hlast, Nat.mod_self]
      have hprev_eq : (if h0 : (t + 1) % r = 0 then lastB else bs[(t + 1) % r - 1]'(by omega)) = b := by
        rw [dif_pos hmod]; dsimp [lastB]; convert htb using 2; omega
      rw [hprev_eq, hs]
    · have hmod : (t + 1) % r = t + 1 := Nat.mod_eq_of_lt (by omega)
      have hprev_eq : (if h0 : (t + 1) % r = 0 then lastB else bs[(t + 1) % r - 1]'(by omega)) = b := by
        rw [dif_neg (by omega)]; convert htb using 2; omega
      rw [hprev_eq, hs]
  obtain ⟨s1, hs1⟩ := hget_in i hi rfl
  obtain ⟨s2, hs2⟩ := hget_out i hi rfl
  obtain ⟨s3, hs3⟩ := hget_in j hj hij.symm
  obtain ⟨s4, hs4⟩ := hget_out j hj hij.symm
  have hnd_inj := (List.nodup_iff_injective_getElem.mp he_nd)
  have hneq : ∀ (a c : ℕ) (ha : a < E.length) (hc : c < E.length), a ≠ c → E[a]'ha ≠ E[c]'hc := by
    intro a c ha hc hne_ac heq; exact hne_ac (congrArg Fin.val (hnd_inj (a₁ := ⟨a, ha⟩) (a₂ := ⟨c, hc⟩) heq))
  have hs12 : s1 ≠ s2 := fun h => hneq p1 p2 hp1_lt hp2_lt h12 (by rw [hs1, hs2, h])
  have hs13 : s1 ≠ s3 := fun h => hneq p1 p3 hp1_lt hp3_lt h13 (by rw [hs1, hs3, h])
  have hs14 : s1 ≠ s4 := fun h => hneq p1 p4 hp1_lt hp4_lt h14 (by rw [hs1, hs4, h])
  have hs23 : s2 ≠ s3 := fun h => hneq p2 p3 hp2_lt hp3_lt h23 (by rw [hs2, hs3, h])
  have hs24 : s2 ≠ s4 := fun h => hneq p2 p4 hp2_lt hp4_lt h24 (by rw [hs2, hs4, h])
  have hs34 : s3 ≠ s4 := fun h => hneq p3 p4 hp3_lt hp4_lt h34 (by rw [hs3, hs4, h])
  have : s1.val < 3 ∧ s2.val < 3 ∧ s3.val < 3 ∧ s4.val < 3 := ⟨s1.isLt, s2.isLt, s3.isLt, s4.isLt⟩
  have h12v : s1.val ≠ s2.val := fun h => hs12 (Fin.ext h)
  have h13v : s1.val ≠ s3.val := fun h => hs13 (Fin.ext h)
  have h14v : s1.val ≠ s4.val := fun h => hs14 (Fin.ext h)
  have h23v : s2.val ≠ s3.val := fun h => hs23 (Fin.ext h)
  have h24v : s2.val ≠ s4.val := fun h => hs24 (Fin.ext h)
  have h34v : s3.val ≠ s4.val := fun h => hs34 (Fin.ext h)
  omega

private def segsValid (prevB : Fin 14) : List (Fin 14 × ℕ) → Fin 14 → Prop
  | [], _ => True
  | [(b, l)], nextB =>
      baseAdj prevB b = true ∧ baseAdj b nextB = true ∧ prevB ≠ nextB ∧ cornerMin prevB b nextB ≤ l
  | (b, l) :: (b', l') :: rest, nextB =>
      baseAdj prevB b = true ∧ baseAdj b b' = true ∧ prevB ≠ b' ∧ cornerMin prevB b b' ≤ l ∧ segsValid b ((b', l') :: rest) nextB

private lemma decompose_walk_blocks :
    ∀ (n : ℕ) {u v : Fin 82} (w : deVallibusToroidal82.Walk u v), w.length ≤ n →
    ∀ (prevB nextB : Fin 14),
      baseAdj prevB (block u) = true → baseAdj (block v) nextB = true →
      u = port (block u) prevB → v = port (block v) nextB →
      w.support.Nodup → w.edges.Nodup →
      interEdge prevB (block u) ∉ w.edges → interEdge (block v) nextB ∉ w.edges →
      (block u = block v → prevB ≠ nextB) →
      ∃ (segs : List (Fin 14 × ℕ)),
        segs ≠ [] ∧ (segs.map Prod.fst).head? = some (block u) ∧ (segs.map Prod.fst).getLast? = some (block v) ∧
        (segs.map (fun x => 1 + x.2)).sum = 1 + w.length ∧ segsValid prevB segs nextB ∧
        (interEdges prevB (segs.map Prod.fst)).Sublist (interEdge prevB (block u) :: w.edges) := by
  intro n; induction n with
  | zero =>
    intro u v w hlen prevB nextB hprev hnext hu hv hsnd _ _ _ hne_same
    cases w with
    | nil =>
      have hne : prevB ≠ nextB := hne_same rfl
      have hmin := intra_block_walk_ge_cornerMin hprev hnext hne hu hv Walk.nil (by simp)
      exact ⟨[(block u, 0)], by simp, rfl, rfl, by simp, ⟨hprev, hnext, hne, hmin⟩, by simp [interEdges]⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro u v w hlen prevB nextB hprev hnext hu hv hsnd hnd hnotprev hnotnext hne_same
    cases hsp : splitAtFirstExit w with
    | stays hstay =>
      have hbv : block v = block u := hstay v (Walk.end_mem_support w)
      have hne : prevB ≠ nextB := hne_same hbv.symm
      have hmin := intra_block_walk_ge_cornerMin hprev (hbv ▸ hnext) hne hu (hbv ▸ hv) w hstay
      exact ⟨[(block u, w.length)], by simp, rfl, by simp [hbv], by simp, ⟨hprev, hbv ▸ hnext, hne, hmin⟩, by simp [interEdges]⟩
    | exits p q w1 h w2 heq hstay hdiff =>
      have hbp : block p = block u := hstay p (Walk.end_mem_support w1)
      obtain ⟨hq, hp_eq, hq_eq⟩ := inter_block_adj_spec h hdiff
      have hq' : baseAdj (block u) (block q) = true := hbp ▸ hq
      have hp_eq' : p = port (block u) (block q) := hbp ▸ hp_eq
      have hq_eq' : q = port (block q) (block u) := hbp ▸ hq_eq
      have hedges : w.edges = w1.edges ++ s(p, q) :: w2.edges := by rw [heq, Walk.edges_append, Walk.edges_cons]
      have hlen_eq : w.length = w1.length + (1 + w2.length) := by rw [heq, Walk.length_append, Walk.length_cons]; omega
      have hsup : w.support = w1.support ++ w2.support := by rw [heq, Walk.support_append, Walk.support_cons, List.tail_cons]
      have hsnd_w1 : w1.support.Nodup := (List.nodup_append.mp (hsup ▸ hsnd)).1
      have hsnd_w2 : w2.support.Nodup := (List.nodup_append.mp (hsup ▸ hsnd)).2.1
      have hnd_rest : (s(p, q) :: w2.edges).Nodup := (List.nodup_append.mp (hedges ▸ hnd)).2.1
      have hnd_w2 : w2.edges.Nodup := (List.nodup_cons.mp hnd_rest).2
      have hnot_pq_w2 : s(p, q) ∉ w2.edges := (List.nodup_cons.mp hnd_rest).1
      have hspq : s(p, q) = interEdge (block u) (block q) := congrArg₂ (fun a b => s(a, b)) hp_eq' hq_eq'
      have hprev_ne_q : prevB ≠ block q := by
        intro he; apply hnotprev; rw [hedges, List.mem_append]; right; rw [hspq, ← he, interEdge_symm]; exact List.mem_cons_self
      have hnot_next_w2 : interEdge (block v) nextB ∉ w2.edges := by
        intro hm; apply hnotnext; rw [hedges, List.mem_append]; right; exact List.mem_cons_of_mem _ hm
      have hne_same_w2 : block q = block v → block u ≠ nextB := by
        intro hbv hbu; apply hnotnext; rw [hedges, List.mem_append]; right; rw [hspq, hbv, hbu, interEdge_symm]; exact List.mem_cons_self
      have hnot_uq_w2 : interEdge (block u) (block q) ∉ w2.edges := hspq ▸ hnot_pq_w2
      obtain ⟨segs2, hne2, hhead2, hlast2, hsum2, hval2, hsub2⟩ :=
        ih w2 (by omega) (block u) nextB hq' hnext hq_eq' hv hsnd_w2 hnd_w2 hnot_uq_w2 hnot_next_w2 hne_same_w2
      have hw1_min := intra_block_walk_ge_cornerMin hprev hq' hprev_ne_q hu hp_eq' w1 hstay
      cases hs2_eq : segs2 with
      | nil => exact absurd hs2_eq hne2
      | cons s2 tl2 =>
        rcases s2 with ⟨bq, lq⟩
        have hbq : bq = block q := by rw [hs2_eq] at hhead2; simpa using hhead2
        subst hbq
        refine ⟨(block u, w1.length) :: (block q, lq) :: tl2, by simp, rfl, ?_, ?_, ?_, ?_⟩
        · simpa [hs2_eq] using hlast2
        · rw [hs2_eq] at hsum2; simp only [List.map_cons, List.sum_cons] at hsum2 ⊢; omega
        · rw [hs2_eq] at hval2; exact ⟨hprev, hq', hprev_ne_q, hw1_min, hval2⟩
        · rw [hs2_eq] at hsub2; simp only [List.map_cons, interEdges]
          apply List.Sublist.cons_cons; rw [hedges, hspq]; exact hsub2.trans (List.sublist_append_right _ _)

private lemma segsValid_sum_ge_minStep : ∀ (segs : List (Fin 14 × ℕ)) (prevB nextB : Fin 14), segsValid prevB segs nextB → 2 * segs.length ≤ (segs.map (fun x => 1 + x.2)).sum := by
  intro segs; induction segs with
  | nil => intro _ _ _; simp
  | cons s tl ih =>
    rcases s with ⟨b, l⟩; intro prevB nextB hval
    cases tl with
    | nil =>
      simp only [segsValid] at hval
      rcases (baseAdj_eq_true_iff b prevB).mp (baseAdj_symm hval.1) with ⟨ia, hia⟩
      rcases (baseAdj_eq_true_iff b nextB).mp hval.2.1 with ⟨ic, hic⟩
      have hne : ia ≠ ic := fun h => hval.2.2.1 (by rw [← hia, ← hic, h])
      have hm := cornerMin_ge_minStep_dart b ia ic hne; rw [hia, hic] at hm
      have hle : cornerMin prevB b nextB ≤ l := hval.2.2.2
      simp only [List.length_singleton, List.map_singleton, List.sum_singleton]; omega
    | cons s' tl' =>
      rcases s' with ⟨b', l'⟩; simp only [segsValid] at hval
      rcases (baseAdj_eq_true_iff b prevB).mp (baseAdj_symm hval.1) with ⟨ia, hia⟩
      rcases (baseAdj_eq_true_iff b b').mp hval.2.1 with ⟨ic, hic⟩
      have hne : ia ≠ ic := fun h => hval.2.2.1 (by rw [← hia, ← hic, h])
      have hm := cornerMin_ge_minStep_dart b ia ic hne; rw [hia, hic] at hm
      have hle : cornerMin prevB b b' ≤ l := hval.2.2.2.1
      have hih := ih b nextB hval.2.2.2.2
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hih ⊢; omega

private def cycValid (segs : List (Fin 14 × ℕ)) : Prop :=
  ∃ hpos : 0 < segs.length, ∀ t : ℕ, (ht : t < segs.length) →
    let a := (segs[(t + segs.length - 1) % segs.length]'(Nat.mod_lt _ hpos)).1
    let b := (segs[t]'ht).1
    let l := (segs[t]'ht).2
    let c := (segs[(t + 1) % segs.length]'(Nat.mod_lt _ hpos)).1
    baseAdj a b = true ∧ baseAdj b c = true ∧ a ≠ c ∧ cornerMin a b c ≤ l

private lemma segsValid_to_cycValid (segs : List (Fin 14 × ℕ)) (prevB nextB : Fin 14) (hne : segs ≠ [])
    (hfirst : ∀ (h0 : 0 < segs.length), (segs[0]'h0).1 = nextB)
    (hlast : ∀ (h0 : 0 < segs.length), (segs[segs.length - 1]'(by omega)).1 = prevB)
    (hval : segsValid prevB segs nextB) : cycValid segs := by
  have hpos : 0 < segs.length := List.length_pos_of_ne_nil hne
  have hpt : ∀ (ls : List (Fin 14 × ℕ)) (pB nB : Fin 14), segsValid pB ls nB → ∀ (t : ℕ) (ht : t < ls.length),
      let a := if h0 : t = 0 then pB else (ls[t - 1]'(by omega)).1
      let b := (ls[t]'ht).1
      let l := (ls[t]'ht).2
      let c := if h1 : t + 1 < ls.length then (ls[t + 1]'h1).1 else nB
      baseAdj a b = true ∧ baseAdj b c = true ∧ a ≠ c ∧ cornerMin a b c ≤ l := by
    intro ls; induction ls with
    | nil => intro _ _ _ t ht; simp at ht
    | cons x tl ih =>
      rcases x with ⟨b, l⟩; intro pB nB hv t ht
      cases tl with
      | nil => have ht0 : t = 0 := by simp at ht; omega
               subst ht0; simpa [segsValid] using hv
      | cons x' tl' =>
        rcases x' with ⟨b', l'⟩; cases t with
        | zero => simp only [segsValid] at hv
                  simpa using (⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩ : baseAdj pB b = true ∧ baseAdj b b' = true ∧ pB ≠ b' ∧ cornerMin pB b b' ≤ l)
        | succ k => simp only [segsValid] at hv
                    have hrec := ih b nB hv.2.2.2.2 k (by simpa using ht)
                    cases k with
                    | zero => simpa using hrec
                    | succ m => simpa using hrec
  refine ⟨hpos, fun t ht => ?_⟩
  have h0 := hpt segs prevB nextB hval t ht
  have ha : (if h : t = 0 then prevB else (segs[t - 1]'(by omega)).1) = (segs[(t + segs.length - 1) % segs.length]'(Nat.mod_lt _ hpos)).1 := by
    split_ifs with hz
    · subst hz; have hm : (0 + segs.length - 1) % segs.length = segs.length - 1 := by simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [← hlast hpos]; simp only [hm]
    · have hm : (t + segs.length - 1) % segs.length = t - 1 := by
        have hadd : t + segs.length - 1 = (t - 1) + segs.length := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hm]
  have hc : (if h : t + 1 < segs.length then (segs[t + 1]'h).1 else nextB) = (segs[(t + 1) % segs.length]'(Nat.mod_lt _ hpos)).1 := by
    split_ifs with hlt
    · have hm : (t + 1) % segs.length = t + 1 := Nat.mod_eq_of_lt hlt
      simp only [hm]
    · have hm : (t + 1) % segs.length = 0 := by have hteq : t + 1 = segs.length := (by omega); rw [hteq, Nat.mod_self]
      rw [← hfirst hpos]; simp only [hm]
  simpa only [ha, hc] using h0

private lemma cycValid_rotate (segs : List (Fin 14 × ℕ)) (h : cycValid segs) (k : ℕ) : cycValid (segs.rotate k) := by
  rcases h with ⟨hpos, hstep⟩
  have hlen : (segs.rotate k).length = segs.length := List.length_rotate segs k
  refine ⟨by omega, fun t ht => ?_⟩
  set r := segs.length; have ht' : t < r := by omega
  set idx := (t + k) % r; have hidx : idx < r := Nat.mod_lt _ hpos
  have h1 : (segs.rotate k)[t]'ht = segs[idx]'hidx := by rw [List.getElem_rotate]
  have h2 : (segs.rotate k)[(t + 1) % (segs.rotate k).length]'(Nat.mod_lt _ (by omega)) = segs[(idx + 1) % r]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]; congr 1; rw [hlen]; dsimp [idx]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  have h3 : (segs.rotate k)[(t + (segs.rotate k).length - 1) % (segs.rotate k).length]'(Nat.mod_lt _ (by omega)) = segs[(idx + r - 1) % r]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]; congr 1; rw [hlen]; dsimp [idx]
    have hmod_step : ∀ a b : ℕ, (a + r - 1 + b) % r = ((a + b) % r + r - 1) % r := by
      intro a b
      have ha1 : (a + r - 1 + b) + 1 = (a + b) + r := by omega
      have hb1 : ((a + b) % r + r - 1) + 1 = (a + b) % r + r := by omega
      have h3 : ((a + r - 1 + b) + 1) % r = (((a + b) % r + r - 1) + 1) % r := by
        rw [ha1, hb1, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_mod]
      have hx := Nat.mod_lt (a + r - 1 + b) hpos
      have hy := Nat.mod_lt ((a + b) % r + r - 1) hpos
      rw [Nat.add_mod, Nat.add_mod ((a + b) % r + r - 1)] at h3
      by_cases hxr : (a + r - 1 + b) % r + 1 < r <;> by_cases hyr : ((a + b) % r + r - 1) % r + 1 < r
      · have h1m : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1m, Nat.mod_eq_of_lt hxr, Nat.mod_eq_of_lt hyr] at h3; omega
      · have h1m : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
        have hyeq : ((a + b) % r + r - 1) % r + 1 = r := by omega
        rw [h1m, Nat.mod_eq_of_lt hxr, hyeq, Nat.mod_self] at h3; omega
      · have h1m : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
        have hxeq : (a + r - 1 + b) % r + 1 = r := by omega
        rw [h1m, hxeq, Nat.mod_self, Nat.mod_eq_of_lt hyr] at h3; omega
      · omega
    rw [Nat.mod_add_mod]; exact hmod_step t k
  simpa only [h1, h2, h3] using hstep idx hidx

private lemma exists_min_index (l : List (Fin 14 × ℕ)) (hpos : 0 < l.length) :
    ∃ (k : ℕ) (hk : k < l.length), ∀ j : ℕ, (hj : j < l.length) → (l[k]'hk).1.val ≤ (l[j]'hj).1.val := by
  induction l with
  | nil => simp at hpos
  | cons x tl ih =>
    cases tl with
    | nil => exact ⟨0, by simp, fun j hj => by have hj0 : j = 0 := (by simp at hj; omega); subst hj0; exact le_rfl⟩
    | cons y tl' =>
      obtain ⟨k, hk, hmin⟩ := ih (by simp)
      by_cases hxy : x.1.val ≤ ((y :: tl')[k]'hk).1.val
      · refine ⟨0, by simp, fun j hj => ?_⟩
        cases j with
        | zero => exact le_rfl
        | succ j' => exact hxy.trans (hmin j' (by simpa using hj))
      · refine ⟨k + 1, by simp only [List.length_cons] at hk ⊢; omega, fun j hj => ?_⟩
        cases j with
        | zero => simp; omega
        | succ j' => simpa using hmin j' (by simpa using hj)

private lemma crossing_cycle_canonical_segs {u : Fin 82} (p : deVallibusToroidal82.Walk u u) (hp : p.IsCycle)
    (hcross : ∃ w ∈ p.support, block w ≠ block u) :
    ∃ (segs : List (Fin 14 × ℕ)),
      3 ≤ segs.length ∧ (segs.map Prod.fst).Nodup ∧ cycValid segs ∧
      (segs.map (fun x => 1 + x.2)).sum = p.length ∧ 2 * segs.length ≤ p.length ∧
      (∀ j : ℕ, (hj : j < segs.length) → j ≠ 0 → (segs[0]'(by omega)).1.val < (segs[j]'hj).1.val) := by
  cases hsp : splitAtFirstExit p with
  | stays hstay => rcases hcross with ⟨w, hw, hne⟩; exact absurd (hstay w hw) hne
  | exits x y w1 h0 w2 heq _ hdiff =>
    let r : deVallibusToroidal82.Walk y x := w2.append w1
    have hlen_p : p.length = 1 + r.length := by
      rw [heq, Walk.length_append, Walk.length_cons]; simp [r, Walk.length_append]; omega
    have hedges_perm : (s(x, y) :: r.edges).Perm p.edges := by
      simp only [r, heq, Walk.edges_append, Walk.edges_cons]
      simpa using List.perm_append_comm (l₁ := s(x, y) :: w2.edges) (l₂ := w1.edges)
    have hnd_q : (s(x, y) :: r.edges).Nodup := hedges_perm.nodup_iff.mpr hp.edges_nodup
    have hnd_r : r.edges.Nodup := (List.nodup_cons.mp hnd_q).2
    have hnot_xy_r : s(x, y) ∉ r.edges := (List.nodup_cons.mp hnd_q).1
    have hsup_perm : r.support.Perm p.support.tail := by
      have hp_sup : p.support = w1.support ++ w2.support := by
        rw [heq, Walk.support_append, Walk.support_cons, List.tail_cons]
      have hp_tail : p.support.tail = w1.support.tail ++ w2.support := by
        rw [hp_sup, ← Walk.cons_tail_support w1]; rfl
      have hr_sup : r.support = w2.support ++ w1.support.tail := Walk.support_append w2 w1
      rw [hr_sup, hp_tail]; exact List.perm_append_comm
    have hsnd_r : r.support.Nodup := hsup_perm.nodup_iff.mpr hp.support_nodup
    obtain ⟨hq_xy, hx_eq, hy_eq⟩ := inter_block_adj_spec h0 hdiff
    have hsxy : s(x, y) = interEdge (block x) (block y) := congrArg₂ (fun a b => s(a, b)) hx_eq hy_eq
    have hnot_prev : interEdge (block x) (block y) ∉ r.edges := hsxy ▸ hnot_xy_r
    have hne_same : block y = block x → block x ≠ block y := fun h => absurd h.symm hdiff
    obtain ⟨segs0, hne0, hhead0, hlast0, hsum0, hval0, hsub0⟩ :=
      decompose_walk_blocks r.length r le_rfl (block x) (block y) hq_xy hq_xy hy_eq hx_eq hsnd_r hnd_r hnot_prev hnot_prev hne_same
    have hpos0 : 0 < segs0.length := List.length_pos_of_ne_nil hne0
    have hfirst0 : ∀ (h0 : 0 < segs0.length), (segs0[0]'h0).1 = block y := by
      intro h0; have := @List.head?_eq_getElem? _ (segs0.map Prod.fst)
      rw [hhead0, List.getElem?_eq_getElem (by simp; omega)] at this
      simpa using Option.some.inj this.symm
    have hlast0_eq : ∀ (h0 : 0 < segs0.length), (segs0[segs0.length - 1]'(by omega)).1 = block x := by
      intro h0; have := @List.getLast?_eq_getElem? _ (segs0.map Prod.fst)
      rw [hlast0, List.getElem?_eq_getElem (by simp; omega)] at this
      simpa using Option.some.inj this.symm
    have hcyc0 := segsValid_to_cycValid segs0 (block x) (block y) hne0 hfirst0 hlast0_eq hval0
    have hmin_step0 := segsValid_sum_ge_minStep segs0 (block x) (block y) hval0
    have hbs0_nd : (segs0.map Prod.fst).Nodup := by
      have hne_bs : segs0.map Prod.fst ≠ [] := by simpa using hne0
      have hlast_bs : (segs0.map Prod.fst)[(segs0.map Prod.fst).length - 1]'(by simp; omega) = block x := by simpa using hlast0_eq hpos0
      have he_nd : (interEdges (block x) (segs0.map Prod.fst)).Nodup := hsub0.nodup (hsxy ▸ hnd_q)
      apply cycle_blocks_nodup (segs0.map Prod.fst) hne_bs
      · intro t ht; rcases hcyc0 with ⟨_, hst⟩; simpa using (hst t (by simpa using ht)).2.1
      · simpa only [hlast_bs] using he_nd
    have hlen3 : 3 ≤ segs0.length := by
      rcases hcyc0 with ⟨_, hst⟩; have h0 := hst 0 hpos0; by_contra hlt3
      have h12 : segs0.length = 1 ∨ segs0.length = 2 := by omega
      rcases h12 with h1 | h2
      · have hne := h0.2.2.1; simp only [h1] at hne; exact hne rfl
      · have hne := h0.2.2.1; simp only [h2] at hne; exact hne rfl
    obtain ⟨rotK, hrotK_lt, hrotK_min⟩ := exists_min_index segs0 hpos0
    let segs := segs0.rotate rotK
    have hlen_rot : segs.length = segs0.length := List.length_rotate segs0 rotK
    have hperm_rot : segs.Perm segs0 := List.rotate_perm segs0 rotK
    refine ⟨segs, by omega, (hperm_rot.map Prod.fst).nodup_iff.mpr hbs0_nd, cycValid_rotate segs0 hcyc0 rotK, ?_, ?_, ?_⟩
    · have := (hperm_rot.map (fun x => 1 + x.2)).sum_eq; omega
    · omega
    · intro j hj hj0
      have h0_eq : (segs[0]'(by omega)).1 = (segs0[rotK]'hrotK_lt).1 := by
        simp [segs, List.getElem_rotate, Nat.mod_eq_of_lt hrotK_lt]
      have hj_eq : (segs[j]'hj).1 = (segs0[(j + rotK) % segs0.length]'(Nat.mod_lt _ hpos0)).1 := by
        simp [segs, List.getElem_rotate]
      have hle := hrotK_min ((j + rotK) % segs0.length) (Nat.mod_lt _ hpos0)
      have hne_val : (segs[0]'(by omega)).1 ≠ (segs[j]'hj).1 := by
        have hnd := (hperm_rot.map Prod.fst).nodup_iff.mpr hbs0_nd
        intro heq; have hinj := List.nodup_iff_injective_getElem.mp hnd
        have := congrArg Fin.val (hinj (a₁ := ⟨0, by simp; omega⟩) (a₂ := ⟨j, by simp; omega⟩) (by simpa using heq))
        exact hj0 this.symm
      have hne_nat : (segs[0]'(by omega)).1.val ≠ (segs[j]'hj).1.val := fun h => hne_val (Fin.ext h)
      rw [h0_eq, hj_eq] at hne_nat ⊢; omega

/-! ### 4.3a Crossing Lower-Bound Checker (`length ≥ 17` for all crossing cycles) -/

private def checkShortCyclesLB (target : ℕ) (start second : Fin 14) :
    ℕ → Fin 14 → Fin 14 → ℕ → List (Fin 14) → Bool
  | 0, prev, cur, acc, _ =>
    if baseAdj cur start && (prev != start) then
      decide (target ≤ acc + (1 + cornerMin prev cur start) + (1 + cornerMin cur start second))
    else true
  | rem + 1, prev, cur, acc, vis =>
    if target ≤ acc then true
    else
      let okClose :=
        if baseAdj cur start && (prev != start) then
          decide (target ≤ acc + (1 + cornerMin prev cur start) + (1 + cornerMin cur start second))
        else true
      let okStep (i : Fin 3) : Bool :=
        let nxt := baseRot cur i
        if start.val < nxt.val && !(vis.elem nxt) then
          checkShortCyclesLB target start second rem cur nxt (acc + (1 + cornerMin prev cur nxt)) (nxt :: vis)
        else true
      okClose && okStep 0 && okStep 1 && okStep 2

private lemma checkShortCyclesLB_sound (target : ℕ) (start second : Fin 14) :
    ∀ (rest : List (Fin 14 × ℕ)) (rem : ℕ) (prev cur : Fin 14) (lCur lStart acc : ℕ) (vis : List (Fin 14)),
      rest.length ≤ rem → start.val < cur.val → (rest = [] → prev ≠ start) →
      (rest.map Prod.fst).Nodup → (∀ x ∈ rest, start.val < x.1.val ∧ x.1 ∉ vis) →
      (∀ i : ℕ, (hi : i < rest.length) → (let b := if _h0 : i = 0 then cur else (rest[i - 1]'(by omega)).1; baseAdj b (rest[i]'hi).1 = true)) →
      (let lastB := if _h0 : rest.length = 0 then cur else (rest[rest.length - 1]'(by omega)).1; baseAdj lastB start = true) →
      (let nxt0 := if _h0 : rest.length = 0 then start else (rest[0]'(by omega)).1; cornerMin prev cur nxt0 ≤ lCur) →
      (let lastB := if _h0 : rest.length = 0 then cur else (rest[rest.length - 1]'(by omega)).1; cornerMin lastB start second ≤ lStart) →
      (∀ i : ℕ, (hi : i < rest.length) → (let a := if _h0 : i = 0 then cur else (rest[i - 1]'(by omega)).1; let c := if h1 : i + 1 < rest.length then (rest[i + 1]'h1).1 else start; cornerMin a (rest[i]'hi).1 c ≤ (rest[i]'hi).2)) →
      checkShortCyclesLB target start second rem prev cur acc vis = true →
      target ≤ acc + (1 + lCur) + (rest.map (fun x => 1 + x.2)).sum + (1 + lStart) := by
  intro rest; induction rest with
  | nil =>
    intro rem prev cur lCur lStart acc vis _ _ hprev _ _ _ hclose hlCur hlStart _ hchk
    have hne : prev ≠ start := hprev rfl
    have hclose' : baseAdj cur start = true := by simpa using hclose
    have hlCur' : cornerMin prev cur start ≤ lCur := by simpa using hlCur
    have hlStart' : cornerMin cur start second ≤ lStart := by simpa using hlStart
    have hbn : (prev != start) = true := by simp [hne]
    cases rem with
    | zero =>
      simp only [checkShortCyclesLB, hclose', hbn, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hchk
      simp; omega
    | succ rem' =>
      by_cases hacc : target ≤ acc
      · omega
      · simp only [checkShortCyclesLB, hacc, ↓reduceIte] at hchk
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
        have hc := hchk.1.1.1; simp only [hclose', hbn, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hc
        simp; omega
  | cons x tl ih =>
    rcases x with ⟨bx, lx⟩
    intro rem prev cur lCur lStart acc vis hle hcur_gt _ hnd hgt hadj hclose hlCur hlStart hlRest hchk
    cases rem with
    | zero => simp at hle
    | succ rem' =>
      by_cases hacc : target ≤ acc
      · omega
      · simp only [checkShortCyclesLB, hacc, ↓reduceIte] at hchk
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
        have hstep0 : baseAdj cur bx = true := by have h := hadj 0 (by simp); exact h
        rcases (baseAdj_eq_true_iff cur bx).mp hstep0 with ⟨ix, hix⟩
        have hok : (if start.val < (baseRot cur ix).val && !(vis.elem (baseRot cur ix)) then checkShortCyclesLB target start second rem' cur (baseRot cur ix) (acc + (1 + cornerMin prev cur (baseRot cur ix))) (baseRot cur ix :: vis) else true) = true := by
          match ix with
          | ⟨0, _⟩ => exact hchk.1.1.2
          | ⟨1, _⟩ => exact hchk.1.2
          | ⟨2, _⟩ => exact hchk.2
        rw [hix] at hok
        have hbx_gt := hgt (bx, lx) (by simp)
        have helem : vis.elem bx = false := by
          cases he : vis.elem bx with
          | false => rfl
          | true => exact absurd (List.elem_iff.mp he) hbx_gt.2
        simp only [hbx_gt.1, decide_true, helem, Bool.not_false, Bool.and_self, ↓reduceIte] at hok
        have hnd_tl : (tl.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
        have hbx_not_tl : bx ∉ tl.map Prod.fst := (List.nodup_cons.mp hnd).1
        have hgt_tl : ∀ y ∈ tl, start.val < y.1.val ∧ y.1 ∉ (bx :: vis) := by
          intro y hy; have h1 := hgt y (by simp [hy])
          refine ⟨h1.1, ?_⟩; simp only [List.mem_cons, not_or]
          exact ⟨fun he => hbx_not_tl (he ▸ List.mem_map_of_mem hy), h1.2⟩
        have hadj_tl : ∀ i : ℕ, (hi : i < tl.length) → (let b := if h0 : i = 0 then bx else (tl[i - 1]'(by omega)).1; baseAdj b (tl[i]'hi).1 = true) := by
          intro i hi; have h1 := hadj (i + 1) (by simpa using hi)
          cases i with
          | zero => simpa using h1
          | succ m => simpa using h1
        have hclose_tl : (let lastB := if h0 : tl.length = 0 then bx else (tl[tl.length - 1]'(by omega)).1; baseAdj lastB start = true) := by
          cases tl with
          | nil => simpa using hclose
          | cons _ _ => simpa using hclose
        have hlx : (let nxt0 := if h0 : tl.length = 0 then start else (tl[0]'(by omega)).1; cornerMin cur bx nxt0 ≤ lx) := by
          have h1 := hlRest 0 (by simp); cases tl with
          | nil => simpa using h1
          | cons _ _ => simpa using h1
        have hlStart_tl : (let lastB := if h0 : tl.length = 0 then bx else (tl[tl.length - 1]'(by omega)).1; cornerMin lastB start second ≤ lStart) := by
          cases tl with
          | nil => simpa using hlStart
          | cons _ _ => simpa using hlStart
        have hlRest_tl : ∀ i : ℕ, (hi : i < tl.length) → (let a := if h0 : i = 0 then bx else (tl[i - 1]'(by omega)).1; let c := if h1 : i + 1 < tl.length then (tl[i + 1]'h1).1 else start; cornerMin a (tl[i]'hi).1 c ≤ (tl[i]'hi).2) := by
          intro i hi; have h1 := hlRest (i + 1) (by simpa using hi)
          by_cases hn : i + 1 < tl.length
          · have hn' : i + 1 + 1 < ((bx, lx) :: tl).length := by simp; omega
            dsimp only at h1 ⊢; rw [dif_pos hn'] at h1; rw [dif_pos hn]
            cases i with
            | zero => simpa using h1
            | succ m => simpa using h1
          · have hn' : ¬ (i + 1 + 1 < ((bx, lx) :: tl).length) := by simp; omega
            dsimp only at h1 ⊢; rw [dif_neg hn'] at h1; rw [dif_neg hn]
            cases i with
            | zero => simpa using h1
            | succ m => simpa using h1
        have hrec := ih rem' cur bx lx lStart (acc + (1 + cornerMin prev cur bx)) (bx :: vis) (by simp at hle; omega) hbx_gt.1 (fun _ he => by rw [he] at hcur_gt; omega) hnd_tl hgt_tl hadj_tl hclose_tl hlx hlStart_tl hlRest_tl hok
        have hlCur' : cornerMin prev cur bx ≤ lCur := by simpa using hlCur
        simp only [List.map_cons, List.sum_cons] at hrec ⊢; omega

private lemma short_cycles_lb_verified : ∀ (start : Fin 14) (i : Fin 3), start.val < (baseRot start i).val → checkShortCyclesLB 17 start (baseRot start i) 6 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

theorem deVallibusToroidal82_crossing_cycle_ge_17 {u : Fin 82} (p : deVallibusToroidal82.Walk u u) (hp : p.IsCycle)
    (hcross : ∃ w ∈ p.support, block w ≠ block u) : 17 ≤ p.length := by
  obtain ⟨segs, hlen3, hnd, hcyc, hsum, hmin, hlt_min⟩ := crossing_cycle_canonical_segs p hp hcross
  by_cases hbig : 8 < segs.length
  · omega
  · rcases hcyc with ⟨hpos, hstep⟩
    match segs with
    | [] | [_] | [_, _] => simp at hlen3
    | (b0, l0) :: (b1, l1) :: rest =>
      have hrest_ne : rest ≠ [] := by intro hr; subst hr; simp at hlen3
      have hlen_eq : ((b0, l0) :: (b1, l1) :: rest).length = rest.length + 2 := rfl
      have hrest_le : rest.length ≤ 6 := by omega
      have hb0_b1 : baseAdj b0 b1 = true := by have h0 := hstep 0 (by omega); simpa using h0.2.1
      rcases (baseAdj_eq_true_iff b0 b1).mp hb0_b1 with ⟨i1, hi1⟩
      have hb1_gt : b0.val < b1.val := hlt_min 1 (by omega) (by decide)
      have hchk := short_cycles_lb_verified b0 i1 (hi1.symm ▸ hb1_gt); rw [hi1] at hchk
      have hnd_rest : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      have hgt_rest : ∀ x ∈ rest, b0.val < x.1.val ∧ x.1 ∉ [b1, b0] := by
        intro x hx; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
        have h1' : b0.val < (rest[idx]'hidx).1.val := hlt_min (idx + 2) (by omega) (by omega)
        have hb0_not := (List.nodup_cons.mp hnd).1
        have hb1_not := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        refine ⟨h1', ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun he => hb1_not (List.mem_map.mpr ⟨rest[idx]'hidx, List.getElem_mem hidx, he⟩), fun he => hb0_not (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨rest[idx]'hidx, List.getElem_mem hidx, he⟩))⟩
      have hadj_rest : ∀ i : ℕ, (hi : i < rest.length) → (let b := if _h0 : i = 0 then b1 else (rest[i - 1]'(by omega)).1; baseAdj b (rest[i]'hi).1 = true) := by
        intro i hi; have h := hstep (i + 1) (by omega)
        have hmod : (i + 1 + 1) % (rest.length + 2) = i + 2 := Nat.mod_eq_of_lt (by omega)
        have hc := h.2.1; simp only [hlen_eq, hmod] at hc
        cases i with
        | zero => exact hc
        | succ m => exact hc
      have hclose_rest : (let lastB := if _h0 : rest.length = 0 then b1 else (rest[rest.length - 1]'(by omega)).1; baseAdj lastB b0 = true) := by
        have hpos_r : 0 < rest.length := List.length_pos_of_ne_nil hrest_ne
        have h := hstep (rest.length + 1) (by omega)
        have hmod : (rest.length + 1 + 1) % (rest.length + 2) = 0 := Nat.mod_self _
        have hc := h.2.1; simp only [hlen_eq, hmod] at hc
        dsimp only; rw [dif_neg (by omega)]
        have hget : (((b0, l0) :: (b1, l1) :: rest)[rest.length + 1]'(by omega)).1 = (rest[rest.length - 1]'(by omega)).1 := by
          have hidx : rest.length + 1 = (rest.length - 1) + 2 := (by omega); simp [hidx]
        rw [hget] at hc; exact hc
      have hl1 : (let nxt0 := if _h0 : rest.length = 0 then b0 else (rest[0]'(by omega)).1; cornerMin b0 b1 nxt0 ≤ l1) := by
        have hpos_r : 0 < rest.length := List.length_pos_of_ne_nil hrest_ne
        have h := hstep 1 (by omega)
        have ha : (1 + (rest.length + 2) - 1) % (rest.length + 2) = 0 := by rw [Nat.add_sub_cancel_left, Nat.mod_self]
        have hc : (1 + 1) % (rest.length + 2) = 2 := Nat.mod_eq_of_lt (by omega)
        have hm := h.2.2.2; simp only [hlen_eq, ha, hc] at hm
        dsimp only; rw [dif_neg (by omega)]; exact hm
      have hl0 : (let lastB := if _h0 : rest.length = 0 then b1 else (rest[rest.length - 1]'(by omega)).1; cornerMin lastB b0 b1 ≤ l0) := by
        have hpos_r : 0 < rest.length := List.length_pos_of_ne_nil hrest_ne
        have h := hstep 0 (by omega)
        have ha : (0 + (rest.length + 2) - 1) % (rest.length + 2) = rest.length + 1 := by simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hc : (0 + 1) % (rest.length + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        have hm := h.2.2.2; simp only [hlen_eq, ha, hc] at hm
        dsimp only; rw [dif_neg (by omega)]
        have hget : (((b0, l0) :: (b1, l1) :: rest)[rest.length + 1]'(by omega)).1 = (rest[rest.length - 1]'(by omega)).1 := by
          have hidx : rest.length + 1 = (rest.length - 1) + 2 := (by omega); simp [hidx]
        rw [hget] at hm; exact hm
      have hlRest : ∀ i : ℕ, (hi : i < rest.length) → (let a := if _h0 : i = 0 then b1 else (rest[i - 1]'(by omega)).1; let c := if h1 : i + 1 < rest.length then (rest[i + 1]'h1).1 else b0; cornerMin a (rest[i]'hi).1 c ≤ (rest[i]'hi).2) := by
        intro i hi; have h := hstep (i + 2) (by omega)
        have hm := h.2.2.2; simp only [hlen_eq] at hm
        have ha : (i + 2 + (rest.length + 2) - 1) % (rest.length + 2) = i + 1 := by
          have hadd : i + 2 + (rest.length + 2) - 1 = (i + 1) + (rest.length + 2) := (by omega)
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [ha] at hm
        by_cases hnext : i + 1 < rest.length
        · have hc : (i + 2 + 1) % (rest.length + 2) = i + 3 := Nat.mod_eq_of_lt (by omega)
          simp only [hc] at hm; dsimp only; rw [dif_pos hnext]
          cases i with
          | zero => exact hm
          | succ m => exact hm
        · have hc : (i + 2 + 1) % (rest.length + 2) = 0 := by have hteq : i + 2 + 1 = rest.length + 2 := (by omega); rw [hteq, Nat.mod_self]
          simp only [hc] at hm; dsimp only; rw [dif_neg hnext]
          cases i with
          | zero => exact hm
          | succ m => exact hm
      have hge := checkShortCyclesLB_sound 17 b0 b1 rest 6 b0 b1 l1 l0 0 [b1, b0] hrest_le hb1_gt (fun hr => absurd hr hrest_ne) hnd_rest hgt_rest hadj_rest hclose_rest hl1 hl0 hlRest hchk
      simp only [List.map_cons, List.sum_cons] at hsum; omega

/-! ### 4.4 Universal Intra-Block Cycle Absence & Final `no_C_k` Theorems -/

private lemma intra_block_cycle_len_le_card {u : Fin 82} (p : deVallibusToroidal82.Walk u u) (hp : p.IsCycle)
    (hstay : ∀ z ∈ p.support, block z = block u) : p.length ≤ blockCard (block u) := by
  have hsub : p.support.tail.toFinset ⊆ Finset.univ.filter (fun v : Fin 82 => block v = block u) := by
    intro z hz; rw [List.mem_toFinset] at hz; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ z, hstay z (List.mem_of_mem_tail hz)⟩
  have hle := Finset.card_le_card hsub
  have heq := List.toFinset_card_of_nodup hp.support_nodup
  have htail : p.support.tail.length = p.length := by simp [Walk.length_support]
  have hbc := block_card_eq (block u)
  omega

theorem deVallibusToroidal82_no_C8 : ∀ (u : Fin 82) (p : deVallibusToroidal82.Walk u u), p.IsCycle → p.length ≠ 8 := by
  intro u p hp hlen
  by_cases hcross : ∃ w ∈ p.support, block w ≠ block u
  · have hge := deVallibusToroidal82_crossing_cycle_ge_17 p hp hcross; omega
  · push Not at hcross
    have hle := intra_block_cycle_len_le_card p hp hcross
    have hmax : blockCard (block u) < 8 := by generalize block u = b; revert b; decide
    omega

theorem deVallibusToroidal82_no_C12 : ∀ (u : Fin 82) (p : deVallibusToroidal82.Walk u u), p.IsCycle → p.length ≠ 12 := by
  intro u p hp hlen
  by_cases hcross : ∃ w ∈ p.support, block w ≠ block u
  · have hge := deVallibusToroidal82_crossing_cycle_ge_17 p hp hcross; omega
  · push Not at hcross
    have hle := intra_block_cycle_len_le_card p hp hcross
    have hmax : blockCard (block u) < 12 := by generalize block u = b; revert b; decide
    omega

theorem deVallibusToroidal82_no_C16 : ∀ (u : Fin 82) (p : deVallibusToroidal82.Walk u u), p.IsCycle → p.length ≠ 16 := by
  intro u p hp hlen
  by_cases hcross : ∃ w ∈ p.support, block w ≠ block u
  · have hge := deVallibusToroidal82_crossing_cycle_ge_17 p hp hcross; omega
  · push Not at hcross
    have hle := intra_block_cycle_len_le_card p hp hcross
    have hmax : blockCard (block u) < 16 := by generalize block u = b; revert b; decide
    omega

theorem deVallibusToroidal82_no_forbidden_cycles : ∀ (u : Fin 82) (p : deVallibusToroidal82.Walk u u), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8 ∧ p.length ≠ 12 ∧ p.length ≠ 16 :=
  fun u p hp => ⟨deVallibusToroidal82_no_C4 u p hp, deVallibusToroidal82_no_C8 u p hp, deVallibusToroidal82_no_C12 u p hp, deVallibusToroidal82_no_C16 u p hp⟩


/-! ## Section 6. Explicit Orientable Toroidal Cellular Embedding (Genus 1, Euler `χ = 0`) -/

abbrev TorusDart := Fin 82 × Fin 3

def torusTwinTriple (u : Fin 82) : TorusDart × TorusDart × TorusDart :=
  if u.val < 41 then
    if u.val < 20 then
      if u.val < 10 then
        if u.val < 5 then
          if u.val < 2 then
            if u.val < 1 then ((⟨68, by decide⟩, ⟨0, by decide⟩), (⟨3, by decide⟩, ⟨0, by decide⟩), (⟨5, by decide⟩, ⟨0, by decide⟩)) else ((⟨50, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨2, by decide⟩), (⟨3, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 3 then
              ((⟨6, by decide⟩, ⟨0, by decide⟩), (⟨3, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 4 then ((⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩)) else ((⟨45, by decide⟩, ⟨0, by decide⟩), (⟨5, by decide⟩, ⟨2, by decide⟩), (⟨6, by decide⟩, ⟨1, by decide⟩))
        else
          if u.val < 7 then
            if u.val < 6 then ((⟨0, by decide⟩, ⟨2, by decide⟩), (⟨6, by decide⟩, ⟨2, by decide⟩), (⟨4, by decide⟩, ⟨1, by decide⟩)) else ((⟨2, by decide⟩, ⟨0, by decide⟩), (⟨4, by decide⟩, ⟨2, by decide⟩), (⟨5, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 8 then
              ((⟨76, by decide⟩, ⟨0, by decide⟩), (⟨10, by decide⟩, ⟨0, by decide⟩), (⟨12, by decide⟩, ⟨0, by decide⟩))
            else
              if u.val < 9 then ((⟨53, by decide⟩, ⟨0, by decide⟩), (⟨9, by decide⟩, ⟨2, by decide⟩), (⟨10, by decide⟩, ⟨1, by decide⟩)) else ((⟨13, by decide⟩, ⟨0, by decide⟩), (⟨10, by decide⟩, ⟨2, by decide⟩), (⟨8, by decide⟩, ⟨1, by decide⟩))
      else
        if u.val < 15 then
          if u.val < 12 then
            if u.val < 11 then ((⟨7, by decide⟩, ⟨1, by decide⟩), (⟨8, by decide⟩, ⟨2, by decide⟩), (⟨9, by decide⟩, ⟨1, by decide⟩)) else ((⟨48, by decide⟩, ⟨0, by decide⟩), (⟨12, by decide⟩, ⟨2, by decide⟩), (⟨13, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 13 then
              ((⟨7, by decide⟩, ⟨2, by decide⟩), (⟨13, by decide⟩, ⟨2, by decide⟩), (⟨11, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 14 then ((⟨9, by decide⟩, ⟨0, by decide⟩), (⟨11, by decide⟩, ⟨2, by decide⟩), (⟨12, by decide⟩, ⟨1, by decide⟩)) else ((⟨58, by decide⟩, ⟨0, by decide⟩), (⟨17, by decide⟩, ⟨0, by decide⟩), (⟨19, by decide⟩, ⟨0, by decide⟩))
        else
          if u.val < 17 then
            if u.val < 16 then ((⟨51, by decide⟩, ⟨0, by decide⟩), (⟨16, by decide⟩, ⟨2, by decide⟩), (⟨17, by decide⟩, ⟨1, by decide⟩)) else ((⟨20, by decide⟩, ⟨0, by decide⟩), (⟨17, by decide⟩, ⟨2, by decide⟩), (⟨15, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 18 then
              ((⟨14, by decide⟩, ⟨1, by decide⟩), (⟨15, by decide⟩, ⟨2, by decide⟩), (⟨16, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 19 then ((⟨46, by decide⟩, ⟨0, by decide⟩), (⟨19, by decide⟩, ⟨2, by decide⟩), (⟨20, by decide⟩, ⟨1, by decide⟩)) else ((⟨14, by decide⟩, ⟨2, by decide⟩), (⟨20, by decide⟩, ⟨2, by decide⟩), (⟨18, by decide⟩, ⟨1, by decide⟩))
    else
      if u.val < 30 then
        if u.val < 25 then
          if u.val < 22 then
            if u.val < 21 then ((⟨16, by decide⟩, ⟨0, by decide⟩), (⟨18, by decide⟩, ⟨2, by decide⟩), (⟨19, by decide⟩, ⟨1, by decide⟩)) else ((⟨65, by decide⟩, ⟨0, by decide⟩), (⟨24, by decide⟩, ⟨0, by decide⟩), (⟨26, by decide⟩, ⟨0, by decide⟩))
          else
            if u.val < 23 then
              ((⟨54, by decide⟩, ⟨0, by decide⟩), (⟨23, by decide⟩, ⟨2, by decide⟩), (⟨24, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 24 then ((⟨27, by decide⟩, ⟨0, by decide⟩), (⟨24, by decide⟩, ⟨2, by decide⟩), (⟨22, by decide⟩, ⟨1, by decide⟩)) else ((⟨21, by decide⟩, ⟨1, by decide⟩), (⟨22, by decide⟩, ⟨2, by decide⟩), (⟨23, by decide⟩, ⟨1, by decide⟩))
        else
          if u.val < 27 then
            if u.val < 26 then ((⟨49, by decide⟩, ⟨0, by decide⟩), (⟨26, by decide⟩, ⟨2, by decide⟩), (⟨27, by decide⟩, ⟨1, by decide⟩)) else ((⟨21, by decide⟩, ⟨2, by decide⟩), (⟨27, by decide⟩, ⟨2, by decide⟩), (⟨25, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 28 then
              ((⟨23, by decide⟩, ⟨0, by decide⟩), (⟨25, by decide⟩, ⟨2, by decide⟩), (⟨26, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 29 then ((⟨52, by decide⟩, ⟨0, by decide⟩), (⟨31, by decide⟩, ⟨0, by decide⟩), (⟨33, by decide⟩, ⟨0, by decide⟩)) else ((⟨69, by decide⟩, ⟨0, by decide⟩), (⟨30, by decide⟩, ⟨2, by decide⟩), (⟨31, by decide⟩, ⟨1, by decide⟩))
      else
        if u.val < 35 then
          if u.val < 32 then
            if u.val < 31 then ((⟨34, by decide⟩, ⟨0, by decide⟩), (⟨31, by decide⟩, ⟨2, by decide⟩), (⟨29, by decide⟩, ⟨1, by decide⟩)) else ((⟨28, by decide⟩, ⟨1, by decide⟩), (⟨29, by decide⟩, ⟨2, by decide⟩), (⟨30, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 33 then
              ((⟨61, by decide⟩, ⟨0, by decide⟩), (⟨33, by decide⟩, ⟨2, by decide⟩), (⟨34, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 34 then ((⟨28, by decide⟩, ⟨2, by decide⟩), (⟨34, by decide⟩, ⟨2, by decide⟩), (⟨32, by decide⟩, ⟨1, by decide⟩)) else ((⟨30, by decide⟩, ⟨0, by decide⟩), (⟨32, by decide⟩, ⟨2, by decide⟩), (⟨33, by decide⟩, ⟨1, by decide⟩))
        else
          if u.val < 38 then
            if u.val < 36 then
              ((⟨55, by decide⟩, ⟨0, by decide⟩), (⟨36, by decide⟩, ⟨2, by decide⟩), (⟨37, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 37 then ((⟨79, by decide⟩, ⟨0, by decide⟩), (⟨37, by decide⟩, ⟨2, by decide⟩), (⟨35, by decide⟩, ⟨1, by decide⟩)) else ((⟨72, by decide⟩, ⟨0, by decide⟩), (⟨35, by decide⟩, ⟨2, by decide⟩), (⟨36, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 39 then
              ((⟨62, by decide⟩, ⟨0, by decide⟩), (⟨41, by decide⟩, ⟨0, by decide⟩), (⟨43, by decide⟩, ⟨0, by decide⟩))
            else
              if u.val < 40 then ((⟨47, by decide⟩, ⟨0, by decide⟩), (⟨40, by decide⟩, ⟨2, by decide⟩), (⟨41, by decide⟩, ⟨1, by decide⟩)) else ((⟨44, by decide⟩, ⟨0, by decide⟩), (⟨41, by decide⟩, ⟨2, by decide⟩), (⟨39, by decide⟩, ⟨1, by decide⟩))
  else
    if u.val < 61 then
      if u.val < 51 then
        if u.val < 46 then
          if u.val < 43 then
            if u.val < 42 then ((⟨38, by decide⟩, ⟨1, by decide⟩), (⟨39, by decide⟩, ⟨2, by decide⟩), (⟨40, by decide⟩, ⟨1, by decide⟩)) else ((⟨75, by decide⟩, ⟨0, by decide⟩), (⟨43, by decide⟩, ⟨2, by decide⟩), (⟨44, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 44 then
              ((⟨38, by decide⟩, ⟨2, by decide⟩), (⟨44, by decide⟩, ⟨2, by decide⟩), (⟨42, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 45 then ((⟨40, by decide⟩, ⟨0, by decide⟩), (⟨42, by decide⟩, ⟨2, by decide⟩), (⟨43, by decide⟩, ⟨1, by decide⟩)) else ((⟨4, by decide⟩, ⟨0, by decide⟩), (⟨46, by decide⟩, ⟨2, by decide⟩), (⟨47, by decide⟩, ⟨1, by decide⟩))
        else
          if u.val < 48 then
            if u.val < 47 then ((⟨18, by decide⟩, ⟨0, by decide⟩), (⟨47, by decide⟩, ⟨2, by decide⟩), (⟨45, by decide⟩, ⟨1, by decide⟩)) else ((⟨39, by decide⟩, ⟨0, by decide⟩), (⟨45, by decide⟩, ⟨2, by decide⟩), (⟨46, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 49 then
              ((⟨11, by decide⟩, ⟨0, by decide⟩), (⟨49, by decide⟩, ⟨2, by decide⟩), (⟨50, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 50 then ((⟨25, by decide⟩, ⟨0, by decide⟩), (⟨50, by decide⟩, ⟨2, by decide⟩), (⟨48, by decide⟩, ⟨1, by decide⟩)) else ((⟨1, by decide⟩, ⟨0, by decide⟩), (⟨48, by decide⟩, ⟨2, by decide⟩), (⟨49, by decide⟩, ⟨1, by decide⟩))
      else
        if u.val < 56 then
          if u.val < 53 then
            if u.val < 52 then ((⟨15, by decide⟩, ⟨0, by decide⟩), (⟨52, by decide⟩, ⟨2, by decide⟩), (⟨53, by decide⟩, ⟨1, by decide⟩)) else ((⟨28, by decide⟩, ⟨0, by decide⟩), (⟨53, by decide⟩, ⟨2, by decide⟩), (⟨51, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 54 then
              ((⟨8, by decide⟩, ⟨0, by decide⟩), (⟨51, by decide⟩, ⟨2, by decide⟩), (⟨52, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 55 then ((⟨22, by decide⟩, ⟨0, by decide⟩), (⟨57, by decide⟩, ⟨0, by decide⟩), (⟨59, by decide⟩, ⟨0, by decide⟩)) else ((⟨35, by decide⟩, ⟨0, by decide⟩), (⟨56, by decide⟩, ⟨2, by decide⟩), (⟨57, by decide⟩, ⟨1, by decide⟩))
        else
          if u.val < 58 then
            if u.val < 57 then ((⟨60, by decide⟩, ⟨0, by decide⟩), (⟨57, by decide⟩, ⟨2, by decide⟩), (⟨55, by decide⟩, ⟨1, by decide⟩)) else ((⟨54, by decide⟩, ⟨1, by decide⟩), (⟨55, by decide⟩, ⟨2, by decide⟩), (⟨56, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 59 then
              ((⟨14, by decide⟩, ⟨0, by decide⟩), (⟨59, by decide⟩, ⟨2, by decide⟩), (⟨60, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 60 then ((⟨54, by decide⟩, ⟨2, by decide⟩), (⟨60, by decide⟩, ⟨2, by decide⟩), (⟨58, by decide⟩, ⟨1, by decide⟩)) else ((⟨56, by decide⟩, ⟨0, by decide⟩), (⟨58, by decide⟩, ⟨2, by decide⟩), (⟨59, by decide⟩, ⟨1, by decide⟩))
    else
      if u.val < 71 then
        if u.val < 66 then
          if u.val < 63 then
            if u.val < 62 then ((⟨32, by decide⟩, ⟨0, by decide⟩), (⟨64, by decide⟩, ⟨0, by decide⟩), (⟨66, by decide⟩, ⟨0, by decide⟩)) else ((⟨38, by decide⟩, ⟨0, by decide⟩), (⟨63, by decide⟩, ⟨2, by decide⟩), (⟨64, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 64 then
              ((⟨67, by decide⟩, ⟨0, by decide⟩), (⟨64, by decide⟩, ⟨2, by decide⟩), (⟨62, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 65 then ((⟨61, by decide⟩, ⟨1, by decide⟩), (⟨62, by decide⟩, ⟨2, by decide⟩), (⟨63, by decide⟩, ⟨1, by decide⟩)) else ((⟨21, by decide⟩, ⟨0, by decide⟩), (⟨66, by decide⟩, ⟨2, by decide⟩), (⟨67, by decide⟩, ⟨1, by decide⟩))
        else
          if u.val < 68 then
            if u.val < 67 then ((⟨61, by decide⟩, ⟨2, by decide⟩), (⟨67, by decide⟩, ⟨2, by decide⟩), (⟨65, by decide⟩, ⟨1, by decide⟩)) else ((⟨63, by decide⟩, ⟨0, by decide⟩), (⟨65, by decide⟩, ⟨2, by decide⟩), (⟨66, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 69 then
              ((⟨0, by decide⟩, ⟨0, by decide⟩), (⟨71, by decide⟩, ⟨0, by decide⟩), (⟨73, by decide⟩, ⟨0, by decide⟩))
            else
              if u.val < 70 then ((⟨29, by decide⟩, ⟨0, by decide⟩), (⟨70, by decide⟩, ⟨2, by decide⟩), (⟨71, by decide⟩, ⟨1, by decide⟩)) else ((⟨74, by decide⟩, ⟨0, by decide⟩), (⟨71, by decide⟩, ⟨2, by decide⟩), (⟨69, by decide⟩, ⟨1, by decide⟩))
      else
        if u.val < 76 then
          if u.val < 73 then
            if u.val < 72 then ((⟨68, by decide⟩, ⟨1, by decide⟩), (⟨69, by decide⟩, ⟨2, by decide⟩), (⟨70, by decide⟩, ⟨1, by decide⟩)) else ((⟨37, by decide⟩, ⟨0, by decide⟩), (⟨73, by decide⟩, ⟨2, by decide⟩), (⟨74, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 74 then
              ((⟨68, by decide⟩, ⟨2, by decide⟩), (⟨74, by decide⟩, ⟨2, by decide⟩), (⟨72, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 75 then ((⟨70, by decide⟩, ⟨0, by decide⟩), (⟨72, by decide⟩, ⟨2, by decide⟩), (⟨73, by decide⟩, ⟨1, by decide⟩)) else ((⟨42, by decide⟩, ⟨0, by decide⟩), (⟨78, by decide⟩, ⟨0, by decide⟩), (⟨80, by decide⟩, ⟨0, by decide⟩))
        else
          if u.val < 79 then
            if u.val < 77 then
              ((⟨7, by decide⟩, ⟨0, by decide⟩), (⟨77, by decide⟩, ⟨2, by decide⟩), (⟨78, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 78 then ((⟨81, by decide⟩, ⟨0, by decide⟩), (⟨78, by decide⟩, ⟨2, by decide⟩), (⟨76, by decide⟩, ⟨1, by decide⟩)) else ((⟨75, by decide⟩, ⟨1, by decide⟩), (⟨76, by decide⟩, ⟨2, by decide⟩), (⟨77, by decide⟩, ⟨1, by decide⟩))
          else
            if u.val < 80 then
              ((⟨36, by decide⟩, ⟨0, by decide⟩), (⟨80, by decide⟩, ⟨2, by decide⟩), (⟨81, by decide⟩, ⟨1, by decide⟩))
            else
              if u.val < 81 then ((⟨75, by decide⟩, ⟨2, by decide⟩), (⟨81, by decide⟩, ⟨2, by decide⟩), (⟨79, by decide⟩, ⟨1, by decide⟩)) else ((⟨77, by decide⟩, ⟨0, by decide⟩), (⟨79, by decide⟩, ⟨2, by decide⟩), (⟨80, by decide⟩, ⟨1, by decide⟩))

def torusSigma (d : TorusDart) : TorusDart :=
  (d.1, match d.2 with
        | ⟨0, _⟩ => ⟨1, by decide⟩
        | ⟨1, _⟩ => ⟨2, by decide⟩
        | ⟨2, _⟩ => ⟨0, by decide⟩)

def torusAlpha (d : TorusDart) : TorusDart :=
  match d.2 with
  | ⟨0, _⟩ => (torusTwinTriple d.1).1
  | ⟨1, _⟩ => (torusTwinTriple d.1).2.1
  | ⟨2, _⟩ => (torusTwinTriple d.1).2.2

def torusPhi (d : TorusDart) : TorusDart := torusSigma (torusAlpha d)

theorem torusAlpha_involutive : ∀ d : TorusDart, torusAlpha (torusAlpha d) = d := by rintro ⟨u, i⟩; revert u i; decide
theorem torusAlpha_no_fixed : ∀ d : TorusDart, torusAlpha d ≠ d := by rintro ⟨u, i⟩; revert u i; decide
theorem torusAlpha_fst_eq_rot : ∀ (u : Fin 82) (i : Fin 3), (torusAlpha (u, i)).1 = rot u i := by decide
theorem torusAlpha_adj : ∀ d : TorusDart, deVallibusToroidal82.Adj d.1 (torusAlpha d).1 := by
  intro ⟨u, i⟩; rw [torusAlpha_fst_eq_rot, adj_iff_exists_rot]; exact ⟨i, rfl⟩
theorem torusSigma_order_three : ∀ d : TorusDart, torusSigma (torusSigma (torusSigma d)) = d := by rintro ⟨u, i⟩; revert u i; decide

def isTorusPhiOrbitBool : List TorusDart → Bool
  | [] => false
  | d0 :: rest =>
    let rec go (prev : TorusDart) : List TorusDart → Bool
      | [] => torusPhi prev == d0
      | nxt :: tl => (torusPhi prev == nxt) && go nxt tl
    go d0 rest

def torusFaces : List (List TorusDart) := [
  [(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨68, by decide⟩, ⟨1, by decide⟩), (⟨71, by decide⟩, ⟨1, by decide⟩), (⟨69, by decide⟩, ⟨0, by decide⟩), (⟨29, by decide⟩, ⟨1, by decide⟩), (⟨30, by decide⟩, ⟨0, by decide⟩), (⟨34, by decide⟩, ⟨1, by decide⟩), (⟨32, by decide⟩, ⟨0, by decide⟩), (⟨61, by decide⟩, ⟨1, by decide⟩), (⟨64, by decide⟩, ⟨1, by decide⟩), (⟨62, by decide⟩, ⟨0, by decide⟩), (⟨38, by decide⟩, ⟨1, by decide⟩), (⟨41, by decide⟩, ⟨1, by decide⟩), (⟨39, by decide⟩, ⟨0, by decide⟩), (⟨47, by decide⟩, ⟨1, by decide⟩), (⟨45, by decide⟩, ⟨0, by decide⟩), (⟨4, by decide⟩, ⟨1, by decide⟩), (⟨5, by decide⟩, ⟨0, by decide⟩)],
  [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨50, by decide⟩, ⟨1, by decide⟩), (⟨48, by decide⟩, ⟨0, by decide⟩), (⟨11, by decide⟩, ⟨1, by decide⟩), (⟨12, by decide⟩, ⟨0, by decide⟩), (⟨7, by decide⟩, ⟨0, by decide⟩), (⟨76, by decide⟩, ⟨1, by decide⟩), (⟨77, by decide⟩, ⟨0, by decide⟩), (⟨81, by decide⟩, ⟨1, by decide⟩), (⟨79, by decide⟩, ⟨0, by decide⟩), (⟨36, by decide⟩, ⟨1, by decide⟩), (⟨37, by decide⟩, ⟨0, by decide⟩), (⟨72, by decide⟩, ⟨1, by decide⟩), (⟨73, by decide⟩, ⟨0, by decide⟩), (⟨68, by decide⟩, ⟨0, by decide⟩)],
  [(⟨0, by decide⟩, ⟨2, by decide⟩), (⟨5, by decide⟩, ⟨1, by decide⟩), (⟨6, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨0, by decide⟩)],
  [(⟨1, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩), (⟨6, by decide⟩, ⟨1, by decide⟩), (⟨4, by decide⟩, ⟨0, by decide⟩), (⟨45, by decide⟩, ⟨1, by decide⟩), (⟨46, by decide⟩, ⟨0, by decide⟩), (⟨18, by decide⟩, ⟨1, by decide⟩), (⟨19, by decide⟩, ⟨0, by decide⟩), (⟨14, by decide⟩, ⟨0, by decide⟩), (⟨58, by decide⟩, ⟨1, by decide⟩), (⟨59, by decide⟩, ⟨0, by decide⟩), (⟨54, by decide⟩, ⟨0, by decide⟩), (⟨22, by decide⟩, ⟨1, by decide⟩), (⟨23, by decide⟩, ⟨0, by decide⟩), (⟨27, by decide⟩, ⟨1, by decide⟩), (⟨25, by decide⟩, ⟨0, by decide⟩), (⟨49, by decide⟩, ⟨1, by decide⟩), (⟨50, by decide⟩, ⟨0, by decide⟩)],
  [(⟨1, by decide⟩, ⟨2, by decide⟩), (⟨3, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨2, by decide⟩)],
  [(⟨4, by decide⟩, ⟨2, by decide⟩), (⟨6, by decide⟩, ⟨2, by decide⟩), (⟨5, by decide⟩, ⟨2, by decide⟩)],
  [(⟨7, by decide⟩, ⟨1, by decide⟩), (⟨10, by decide⟩, ⟨1, by decide⟩), (⟨8, by decide⟩, ⟨0, by decide⟩), (⟨53, by decide⟩, ⟨1, by decide⟩), (⟨51, by decide⟩, ⟨0, by decide⟩), (⟨15, by decide⟩, ⟨1, by decide⟩), (⟨16, by decide⟩, ⟨0, by decide⟩), (⟨20, by decide⟩, ⟨1, by decide⟩), (⟨18, by decide⟩, ⟨0, by decide⟩), (⟨46, by decide⟩, ⟨1, by decide⟩), (⟨47, by decide⟩, ⟨0, by decide⟩), (⟨39, by decide⟩, ⟨1, by decide⟩), (⟨40, by decide⟩, ⟨0, by decide⟩), (⟨44, by decide⟩, ⟨1, by decide⟩), (⟨42, by decide⟩, ⟨0, by decide⟩), (⟨75, by decide⟩, ⟨1, by decide⟩), (⟨78, by decide⟩, ⟨1, by decide⟩), (⟨76, by decide⟩, ⟨0, by decide⟩)],
  [(⟨7, by decide⟩, ⟨2, by decide⟩), (⟨12, by decide⟩, ⟨1, by decide⟩), (⟨13, by decide⟩, ⟨0, by decide⟩), (⟨9, by decide⟩, ⟨1, by decide⟩), (⟨10, by decide⟩, ⟨0, by decide⟩)],
  [(⟨8, by decide⟩, ⟨1, by decide⟩), (⟨9, by decide⟩, ⟨0, by decide⟩), (⟨13, by decide⟩, ⟨1, by decide⟩), (⟨11, by decide⟩, ⟨0, by decide⟩), (⟨48, by decide⟩, ⟨1, by decide⟩), (⟨49, by decide⟩, ⟨0, by decide⟩), (⟨25, by decide⟩, ⟨1, by decide⟩), (⟨26, by decide⟩, ⟨0, by decide⟩), (⟨21, by decide⟩, ⟨0, by decide⟩), (⟨65, by decide⟩, ⟨1, by decide⟩), (⟨66, by decide⟩, ⟨0, by decide⟩), (⟨61, by decide⟩, ⟨0, by decide⟩), (⟨32, by decide⟩, ⟨1, by decide⟩), (⟨33, by decide⟩, ⟨0, by decide⟩), (⟨28, by decide⟩, ⟨0, by decide⟩), (⟨52, by decide⟩, ⟨1, by decide⟩), (⟨53, by decide⟩, ⟨0, by decide⟩)],
  [(⟨8, by decide⟩, ⟨2, by decide⟩), (⟨10, by decide⟩, ⟨2, by decide⟩), (⟨9, by decide⟩, ⟨2, by decide⟩)],
  [(⟨11, by decide⟩, ⟨2, by decide⟩), (⟨13, by decide⟩, ⟨2, by decide⟩), (⟨12, by decide⟩, ⟨2, by decide⟩)],
  [(⟨14, by decide⟩, ⟨1, by decide⟩), (⟨17, by decide⟩, ⟨1, by decide⟩), (⟨15, by decide⟩, ⟨0, by decide⟩), (⟨51, by decide⟩, ⟨1, by decide⟩), (⟨52, by decide⟩, ⟨0, by decide⟩), (⟨28, by decide⟩, ⟨1, by decide⟩), (⟨31, by decide⟩, ⟨1, by decide⟩), (⟨29, by decide⟩, ⟨0, by decide⟩), (⟨69, by decide⟩, ⟨1, by decide⟩), (⟨70, by decide⟩, ⟨0, by decide⟩), (⟨74, by decide⟩, ⟨1, by decide⟩), (⟨72, by decide⟩, ⟨0, by decide⟩), (⟨37, by decide⟩, ⟨1, by decide⟩), (⟨35, by decide⟩, ⟨0, by decide⟩), (⟨55, by decide⟩, ⟨1, by decide⟩), (⟨56, by decide⟩, ⟨0, by decide⟩), (⟨60, by decide⟩, ⟨1, by decide⟩), (⟨58, by decide⟩, ⟨0, by decide⟩)],
  [(⟨14, by decide⟩, ⟨2, by decide⟩), (⟨19, by decide⟩, ⟨1, by decide⟩), (⟨20, by decide⟩, ⟨0, by decide⟩), (⟨16, by decide⟩, ⟨1, by decide⟩), (⟨17, by decide⟩, ⟨0, by decide⟩)],
  [(⟨15, by decide⟩, ⟨2, by decide⟩), (⟨17, by decide⟩, ⟨2, by decide⟩), (⟨16, by decide⟩, ⟨2, by decide⟩)],
  [(⟨18, by decide⟩, ⟨2, by decide⟩), (⟨20, by decide⟩, ⟨2, by decide⟩), (⟨19, by decide⟩, ⟨2, by decide⟩)],
  [(⟨21, by decide⟩, ⟨1, by decide⟩), (⟨24, by decide⟩, ⟨1, by decide⟩), (⟨22, by decide⟩, ⟨0, by decide⟩), (⟨54, by decide⟩, ⟨1, by decide⟩), (⟨57, by decide⟩, ⟨1, by decide⟩), (⟨55, by decide⟩, ⟨0, by decide⟩), (⟨35, by decide⟩, ⟨1, by decide⟩), (⟨36, by decide⟩, ⟨0, by decide⟩), (⟨79, by decide⟩, ⟨1, by decide⟩), (⟨80, by decide⟩, ⟨0, by decide⟩), (⟨75, by decide⟩, ⟨0, by decide⟩), (⟨42, by decide⟩, ⟨1, by decide⟩), (⟨43, by decide⟩, ⟨0, by decide⟩), (⟨38, by decide⟩, ⟨0, by decide⟩), (⟨62, by decide⟩, ⟨1, by decide⟩), (⟨63, by decide⟩, ⟨0, by decide⟩), (⟨67, by decide⟩, ⟨1, by decide⟩), (⟨65, by decide⟩, ⟨0, by decide⟩)],
  [(⟨21, by decide⟩, ⟨2, by decide⟩), (⟨26, by decide⟩, ⟨1, by decide⟩), (⟨27, by decide⟩, ⟨0, by decide⟩), (⟨23, by decide⟩, ⟨1, by decide⟩), (⟨24, by decide⟩, ⟨0, by decide⟩)],
  [(⟨22, by decide⟩, ⟨2, by decide⟩), (⟨24, by decide⟩, ⟨2, by decide⟩), (⟨23, by decide⟩, ⟨2, by decide⟩)],
  [(⟨25, by decide⟩, ⟨2, by decide⟩), (⟨27, by decide⟩, ⟨2, by decide⟩), (⟨26, by decide⟩, ⟨2, by decide⟩)],
  [(⟨28, by decide⟩, ⟨2, by decide⟩), (⟨33, by decide⟩, ⟨1, by decide⟩), (⟨34, by decide⟩, ⟨0, by decide⟩), (⟨30, by decide⟩, ⟨1, by decide⟩), (⟨31, by decide⟩, ⟨0, by decide⟩)],
  [(⟨29, by decide⟩, ⟨2, by decide⟩), (⟨31, by decide⟩, ⟨2, by decide⟩), (⟨30, by decide⟩, ⟨2, by decide⟩)],
  [(⟨32, by decide⟩, ⟨2, by decide⟩), (⟨34, by decide⟩, ⟨2, by decide⟩), (⟨33, by decide⟩, ⟨2, by decide⟩)],
  [(⟨35, by decide⟩, ⟨2, by decide⟩), (⟨37, by decide⟩, ⟨2, by decide⟩), (⟨36, by decide⟩, ⟨2, by decide⟩)],
  [(⟨38, by decide⟩, ⟨2, by decide⟩), (⟨43, by decide⟩, ⟨1, by decide⟩), (⟨44, by decide⟩, ⟨0, by decide⟩), (⟨40, by decide⟩, ⟨1, by decide⟩), (⟨41, by decide⟩, ⟨0, by decide⟩)],
  [(⟨39, by decide⟩, ⟨2, by decide⟩), (⟨41, by decide⟩, ⟨2, by decide⟩), (⟨40, by decide⟩, ⟨2, by decide⟩)],
  [(⟨42, by decide⟩, ⟨2, by decide⟩), (⟨44, by decide⟩, ⟨2, by decide⟩), (⟨43, by decide⟩, ⟨2, by decide⟩)],
  [(⟨45, by decide⟩, ⟨2, by decide⟩), (⟨47, by decide⟩, ⟨2, by decide⟩), (⟨46, by decide⟩, ⟨2, by decide⟩)],
  [(⟨48, by decide⟩, ⟨2, by decide⟩), (⟨50, by decide⟩, ⟨2, by decide⟩), (⟨49, by decide⟩, ⟨2, by decide⟩)],
  [(⟨51, by decide⟩, ⟨2, by decide⟩), (⟨53, by decide⟩, ⟨2, by decide⟩), (⟨52, by decide⟩, ⟨2, by decide⟩)],
  [(⟨54, by decide⟩, ⟨2, by decide⟩), (⟨59, by decide⟩, ⟨1, by decide⟩), (⟨60, by decide⟩, ⟨0, by decide⟩), (⟨56, by decide⟩, ⟨1, by decide⟩), (⟨57, by decide⟩, ⟨0, by decide⟩)],
  [(⟨55, by decide⟩, ⟨2, by decide⟩), (⟨57, by decide⟩, ⟨2, by decide⟩), (⟨56, by decide⟩, ⟨2, by decide⟩)],
  [(⟨58, by decide⟩, ⟨2, by decide⟩), (⟨60, by decide⟩, ⟨2, by decide⟩), (⟨59, by decide⟩, ⟨2, by decide⟩)],
  [(⟨61, by decide⟩, ⟨2, by decide⟩), (⟨66, by decide⟩, ⟨1, by decide⟩), (⟨67, by decide⟩, ⟨0, by decide⟩), (⟨63, by decide⟩, ⟨1, by decide⟩), (⟨64, by decide⟩, ⟨0, by decide⟩)],
  [(⟨62, by decide⟩, ⟨2, by decide⟩), (⟨64, by decide⟩, ⟨2, by decide⟩), (⟨63, by decide⟩, ⟨2, by decide⟩)],
  [(⟨65, by decide⟩, ⟨2, by decide⟩), (⟨67, by decide⟩, ⟨2, by decide⟩), (⟨66, by decide⟩, ⟨2, by decide⟩)],
  [(⟨68, by decide⟩, ⟨2, by decide⟩), (⟨73, by decide⟩, ⟨1, by decide⟩), (⟨74, by decide⟩, ⟨0, by decide⟩), (⟨70, by decide⟩, ⟨1, by decide⟩), (⟨71, by decide⟩, ⟨0, by decide⟩)],
  [(⟨69, by decide⟩, ⟨2, by decide⟩), (⟨71, by decide⟩, ⟨2, by decide⟩), (⟨70, by decide⟩, ⟨2, by decide⟩)],
  [(⟨72, by decide⟩, ⟨2, by decide⟩), (⟨74, by decide⟩, ⟨2, by decide⟩), (⟨73, by decide⟩, ⟨2, by decide⟩)],
  [(⟨75, by decide⟩, ⟨2, by decide⟩), (⟨80, by decide⟩, ⟨1, by decide⟩), (⟨81, by decide⟩, ⟨0, by decide⟩), (⟨77, by decide⟩, ⟨1, by decide⟩), (⟨78, by decide⟩, ⟨0, by decide⟩)],
  [(⟨76, by decide⟩, ⟨2, by decide⟩), (⟨78, by decide⟩, ⟨2, by decide⟩), (⟨77, by decide⟩, ⟨2, by decide⟩)],
  [(⟨79, by decide⟩, ⟨2, by decide⟩), (⟨81, by decide⟩, ⟨2, by decide⟩), (⟨80, by decide⟩, ⟨2, by decide⟩)]
]

theorem torusFaces_length : torusFaces.length = 41 := by decide
theorem torusFaces_all_phi_orbits : torusFaces.all isTorusPhiOrbitBool = true := by decide
private lemma torusFaces_cover_all_darts : ∀ (u : Fin 82) (i : Fin 3), torusFaces.any (fun f => f.elem (u, i)) = true := by decide
private lemma torusFaces_length_sum : (torusFaces.map List.length).sum = 246 := by decide

theorem torusFaces_partition_darts : torusFaces.flatten.Nodup ∧ torusFaces.flatten.length = 246 := by
  have hlen : torusFaces.flatten.length = 246 := by
    rw [List.length_flatten]; exact torusFaces_length_sum
  have hmem : ∀ d : TorusDart, d ∈ torusFaces.flatten := by
    rintro ⟨u, i⟩
    have hcov := torusFaces_cover_all_darts u i
    rw [List.any_eq_true] at hcov
    rcases hcov with ⟨f, hf, hmem_f⟩
    rw [List.mem_flatten]
    exact ⟨f, hf, List.elem_iff.mp hmem_f⟩
  have hsub : (Finset.univ : Finset TorusDart) ⊆ torusFaces.flatten.toFinset := fun d _ => List.mem_toFinset.mpr (hmem d)
  have hcard_ge : 246 ≤ torusFaces.flatten.toFinset.card := by
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.univ : Finset TorusDart).card = 246 := by simp [TorusDart]
    omega
  have hcard_le : torusFaces.flatten.toFinset.card ≤ torusFaces.flatten.length := List.toFinset_card_le torusFaces.flatten
  have hcard_eq : torusFaces.flatten.toFinset.card = torusFaces.flatten.length := by omega
  have hnodup : torusFaces.flatten.Nodup := by
    have hdedup : torusFaces.flatten.dedup.length = torusFaces.flatten.length := by simpa [List.card_toFinset] using hcard_eq
    exact List.dedup_eq_self.mp (List.Sublist.eq_of_length (List.dedup_sublist _) hdedup)
  exact ⟨hnodup, hlen⟩

theorem deVallibusToroidal82_euler_torus : (82 : ℤ) - (deVallibusToroidal82.edgeFinset.card : ℤ) + (torusFaces.length : ℤ) = 0 := by
  rw [deVallibusToroidal82_card_edges, torusFaces_length]; decide

end DeVallibusToroidalMult4_16_N82

-- Axiom audit of all main theorems:
#print axioms DeVallibusToroidalMult4_16_N82.deVallibusToroidal82_cubic
#print axioms DeVallibusToroidalMult4_16_N82.deVallibusToroidal82_card_edges
#print axioms DeVallibusToroidalMult4_16_N82.deVallibusToroidal82_connected
#print axioms DeVallibusToroidalMult4_16_N82.deVallibusToroidal82_no_C4
#print axioms DeVallibusToroidalMult4_16_N82.deVallibusToroidal82_no_C8
#print axioms DeVallibusToroidalMult4_16_N82.deVallibusToroidal82_no_C12
#print axioms DeVallibusToroidalMult4_16_N82.deVallibusToroidal82_no_C16
#print axioms DeVallibusToroidalMult4_16_N82.deVallibusToroidal82_no_forbidden_cycles

#print axioms DeVallibusToroidalMult4_16_N82.deVallibusToroidal82_euler_torus
#print axioms DeVallibusToroidalMult4_16_N82.torusFaces_partition_darts
