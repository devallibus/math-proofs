-- Credit: @devallibus
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Structural Obstructions and Reductions for Erdős–Gyárfás Cubic Leaf-Blocks

This file formalizes key structural theorems for cubic leaf-blocks attacking the
Erdős–Gyárfás Conjecture (1995): every finite simple graph with minimum degree `≥ 3`
contains a simple cycle of length `2^k`.

A *cubic leaf-block* on a finite vertex type `V` is a simple graph `B : SimpleGraph V`
with a distinguished root `v0 : V` of degree `2` such that every other vertex `v ≠ v0`
has degree `3`.

## Main Theorems Formalized
1. `leafBlock_card_odd`: Every cubic leaf-block has odd order `|V| = 2k + 1`.
2. `no_bipartite_leafBlock`: No cubic leaf-block is bipartite (2-colorable) at ANY order
   (since `3 |X| - 1 = 3 |Y|` is impossible modulo `3`).
3. `typeI_smoothing_regular`: Smoothing the root `v0` of a Type-I leaf-block (`¬ B.Adj u w`)
   produces a simple 3-regular (cubic) graph `G0` on `{v : V // v ≠ v0}` (`|V| - 1` vertices).
4. `typeII_third_neighbors_distinct_nonadj` and `typeII_contraction_regular`: In a `C4`-free
   Type-II leaf-block (`B.Adj u w`), the third neighbors `u'`, `w'` of `u`, `w` are distinct and
   non-adjacent, and contracting `{v0, u, w}` to the single edge `e* = (u', w')` produces a
   simple 3-regular (cubic) graph `G0` on `|V| - 3` vertices.
5. `moore_girth9_leafBlock_bound`: Every cubic leaf-block of girth `≥ 9` (no simple cycle of
   length `≤ 8`) has at least `1 + 3 + 5 + 10 + 20 = 39` vertices (ruling out all girth-`≥ 9`
   leaf-blocks on `m ≤ 31`, and in fact all `m ≤ 37`).
6. `bridged_leafBlocks_order_bound`: Any finite graph containing two vertex-disjoint cubic
   leaf-blocks whose orders exceed an odd threshold `M` has order at least `2 * M + 4`.
-/

namespace ErdosGyarfasLeafBlocks

open SimpleGraph Finset

/-- A cubic leaf-block has root `v0` of degree `2` and all other vertices of degree `3`. -/
structure IsCubicLeafBlock {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (v0 : V) : Prop where
  deg_root : B.degree v0 = 2
  deg_other : ∀ v : V, v ≠ v0 → B.degree v = 3

/-- Sum of degrees in a cubic leaf-block satisfies `(∑ v, B.degree v) + 1 = 3 * |V|`. -/
lemma sum_degrees_leafBlock {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {v0 : V}
    (hB : IsCubicLeafBlock B v0) :
    (∑ v : V, B.degree v) + 1 = 3 * Fintype.card V := by
  have hsplit : ∑ v : V, B.degree v = B.degree v0 + ∑ v ∈ univ.erase v0, B.degree v := by
    rw [← add_sum_erase _ _ (mem_univ v0)]
  have hrest : ∑ v ∈ univ.erase v0, B.degree v = 3 * (Fintype.card V - 1) := by
    calc
      ∑ v ∈ univ.erase v0, B.degree v
          = ∑ _v ∈ univ.erase v0, 3 := by
              refine sum_congr rfl ?_
              intro v hv
              exact hB.deg_other v (ne_of_mem_erase hv)
      _ = (univ.erase v0).card * 3 := by simp
      _ = 3 * (Fintype.card V - 1) := by
              rw [card_erase_of_mem (mem_univ v0), card_univ, mul_comm]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
  rw [hsplit, hB.deg_root, hrest]
  omega

/-- Theorem 1: Every cubic leaf-block has odd order. -/
theorem leafBlock_card_odd {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {v0 : V}
    (hB : IsCubicLeafBlock B v0) :
    Odd (Fintype.card V) := by
  have hsum := B.sum_degrees_eq_twice_card_edges
  have hdeg := sum_degrees_leafBlock hB
  refine ⟨B.edgeFinset.card - Fintype.card V, ?_⟩
  omega

/-- Theorem 2: No cubic leaf-block is bipartite (2-colorable) at ANY order. -/
theorem no_bipartite_leafBlock {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {v0 : V}
    (hB : IsCubicLeafBlock B v0) :
    ¬ ∃ c : V → Bool, ∀ u v : V, B.Adj u v → c u ≠ c v := by
  rintro ⟨c, hc⟩
  let X : Finset V := univ.filter (fun v => c v = false)
  let Y : Finset V := univ.filter (fun v => c v = true)
  have hXY : ∑ u ∈ X, B.degree u = ∑ v ∈ Y, B.degree v := by
    have hX : ∑ u ∈ X, B.degree u =
        ((X ×ˢ Y).filter (fun p => B.Adj p.1 p.2)).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl ?_
      intro u hu
      have hcu : c u = false := (mem_filter.mp hu).2
      rw [← B.card_neighborFinset_eq_degree]
      have hsub : B.neighborFinset u ⊆ Y := by
        intro w hw
        rw [mem_filter]
        refine ⟨mem_univ w, ?_⟩
        have hadj : B.Adj u w := (B.mem_neighborFinset u w).mp hw
        have hne := hc u w hadj
        rw [hcu] at hne
        cases hcw : c w <;> simp_all
      calc
        (B.neighborFinset u).card
            = ∑ w ∈ Y, if w ∈ B.neighborFinset u then 1 else 0 := by
                rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub, Nat.cast_id]
        _ = ∑ w ∈ Y, if B.Adj u w then 1 else 0 := by
                refine sum_congr rfl ?_
                intro w _
                simp [B.mem_neighborFinset]
    have hY : ∑ v ∈ Y, B.degree v =
        ((X ×ˢ Y).filter (fun p => B.Adj p.1 p.2)).card := by
      rw [card_filter, sum_product_right]
      refine sum_congr rfl ?_
      intro v hv
      have hcv : c v = true := (mem_filter.mp hv).2
      rw [← B.card_neighborFinset_eq_degree]
      have hsub : B.neighborFinset v ⊆ X := by
        intro u hu
        rw [mem_filter]
        refine ⟨mem_univ u, ?_⟩
        have hadj : B.Adj v u := (B.mem_neighborFinset v u).mp hu
        have hne := hc v u hadj
        rw [hcv] at hne
        cases hcu : c u <;> simp_all
      calc
        (B.neighborFinset v).card
            = ∑ u ∈ X, if u ∈ B.neighborFinset v then 1 else 0 := by
                rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub, Nat.cast_id]
        _ = ∑ u ∈ X, if B.Adj u v then 1 else 0 := by
                refine sum_congr rfl ?_
                intro u _
                simp [B.mem_neighborFinset, B.adj_comm]
    exact hX.trans hY.symm
  have sum_without : ∀ S : Finset V, v0 ∉ S → ∑ v ∈ S, B.degree v = 3 * S.card := by
    intro S hS
    calc
      ∑ v ∈ S, B.degree v = ∑ _v ∈ S, 3 := by
        refine sum_congr rfl ?_
        intro v hv
        exact hB.deg_other v (fun h => hS (h ▸ hv))
      _ = 3 * S.card := by simp [mul_comm]
  have sum_with : ∀ S : Finset V, v0 ∈ S → (∑ v ∈ S, B.degree v) + 1 = 3 * S.card := by
    intro S hS
    have hsplit : ∑ v ∈ S, B.degree v = B.degree v0 + ∑ v ∈ S.erase v0, B.degree v := by
      rw [← add_sum_erase _ _ hS]
    have hrest : ∑ v ∈ S.erase v0, B.degree v = 3 * (S.card - 1) := by
      calc
        ∑ v ∈ S.erase v0, B.degree v = ∑ _v ∈ S.erase v0, 3 := by
          refine sum_congr rfl ?_
          intro v hv
          exact hB.deg_other v (ne_of_mem_erase hv)
        _ = 3 * (S.card - 1) := by rw [sum_const, smul_eq_mul, card_erase_of_mem hS, mul_comm]
    have hpos : 1 ≤ S.card := card_pos.mpr ⟨v0, hS⟩
    rw [hsplit, hB.deg_root, hrest]
    omega
  cases hcv0 : c v0
  · have hvX : v0 ∈ X := mem_filter.mpr ⟨mem_univ v0, hcv0⟩
    have hvY : v0 ∉ Y := by simp [Y, hcv0]
    have h1 := sum_with X hvX
    have h2 := sum_without Y hvY
    omega
  · have hvX : v0 ∉ X := by simp [X, hcv0]
    have hvY : v0 ∈ Y := mem_filter.mpr ⟨mem_univ v0, hcv0⟩
    have h1 := sum_without X hvX
    have h2 := sum_with Y hvY
    omega

/-- In any cubic leaf-block, the root `v0` has exactly two distinct neighbors `u ≠ w`. -/
lemma root_two_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {v0 : V}
    (hB : IsCubicLeafBlock B v0) :
    ∃ u w : V, u ≠ w ∧ B.neighborFinset v0 = {u, w} := by
  have hcard : (B.neighborFinset v0).card = 2 := by
    rw [B.card_neighborFinset_eq_degree, hB.deg_root]
  exact Finset.card_eq_two.mp hcard

/-- Helper: `C4`-freeness expressed as no 4 distinct vertices forming a 4-cycle. -/
def IsC4Free {V : Type*} (B : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (B.Adj a b ∧ B.Adj b c ∧ B.Adj c d ∧ B.Adj d a)

/-- Carbon's Type-I smoothed graph `G0` on `{v : V // v ≠ v0}`:
    delete `v0` and add the distinguished edge `e* = (u, w)` (requires `u ≠ w`). -/
def typeISmoothed {V : Type*} (B : SimpleGraph V) (v0 u w : V) (huw : u ≠ w) :
    SimpleGraph {v : V // v ≠ v0} where
  Adj x y := B.Adj x.1 y.1 ∨ (x.1 = u ∧ y.1 = w) ∨ (x.1 = w ∧ y.1 = u)
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨by
    intro x h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact B.loopless.irrefl x.1 h
    · exact huw (h1.symm.trans h2)
    · exact huw (h2.symm.trans h1)⟩

/-- Theorem 3 (Carbon Type-I Reduction): Smoothing `v0` in a Type-I leaf-block (`¬ B.Adj u w`)
    produces a simple 3-regular (cubic) graph on `{v : V // v ≠ v0}` (`|V| - 1` vertices). -/
theorem typeI_smoothing_regular {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {v0 u w : V}
    (hB : IsCubicLeafBlock B v0)
    (huw : u ≠ w) (hN : B.neighborFinset v0 = {u, w}) (hnoedge : ¬ B.Adj u w)
    [DecidableRel (typeISmoothed B v0 u w huw).Adj] :
    (typeISmoothed B v0 u w huw).IsRegularOfDegree 3 := by
  intro x
  let G0 := typeISmoothed B v0 u w huw
  change G0.degree x = 3
  rw [← G0.card_neighborFinset_eq_degree]
  have hxne : x.1 ≠ v0 := x.2
  have hdegx : (B.neighborFinset x.1).card = 3 := by
    rw [B.card_neighborFinset_eq_degree]
    exact hB.deg_other x.1 hxne
  have hu_ne : u ≠ v0 := by
    have hmem : u ∈ B.neighborFinset v0 := by rw [hN]; simp
    exact ((B.mem_neighborFinset v0 u).mp hmem).ne'
  have hw_ne : w ≠ v0 := by
    have hmem : w ∈ B.neighborFinset v0 := by rw [hN]; simp
    exact ((B.mem_neighborFinset v0 w).mp hmem).ne'
  have hadj_v0 : ∀ z : V, B.Adj v0 z ↔ z = u ∨ z = w := by
    intro z
    rw [← B.mem_neighborFinset, hN]
    simp
  -- Compare image of G0.neighborFinset x under Subtype.val with B.neighborFinset x.1
  have himg : (G0.neighborFinset x).image Subtype.val =
      if x.1 = u then insert w ((B.neighborFinset x.1).erase v0)
      else if x.1 = w then insert u ((B.neighborFinset x.1).erase v0)
      else B.neighborFinset x.1 := by
    ext y
    simp only [mem_image, G0.mem_neighborFinset, Subtype.exists]
    split_ifs with hxu hxw
    · subst hxu
      simp only [mem_insert, mem_erase, B.mem_neighborFinset]
      constructor
      · rintro ⟨z, hzne, (hz | ⟨_, rfl⟩ | ⟨h1, _⟩), rfl⟩
        · exact Or.inr ⟨hzne, hz⟩
        · exact Or.inl rfl
        · exact absurd h1 huw
      · rintro (hy | ⟨hyne, hyadj⟩)
        · subst hy; exact ⟨y, hw_ne, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
        · exact ⟨y, hyne, Or.inl hyadj, rfl⟩
    · subst hxw
      simp only [mem_insert, mem_erase, B.mem_neighborFinset]
      constructor
      · rintro ⟨z, hzne, (hz | ⟨h1, _⟩ | ⟨_, rfl⟩), rfl⟩
        · exact Or.inr ⟨hzne, hz⟩
        · exact absurd h1.symm huw
        · exact Or.inl rfl
      · rintro (hy | ⟨hyne, hyadj⟩)
        · subst hy; exact ⟨y, hu_ne, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl⟩
        · exact ⟨y, hyne, Or.inl hyadj, rfl⟩
    · simp only [B.mem_neighborFinset]
      constructor
      · rintro ⟨z, _, (hz | ⟨h1, _⟩ | ⟨h1, _⟩), rfl⟩
        · exact hz
        · exact absurd h1 hxu
        · exact absurd h1 hxw
      · intro hyadj
        have hyne : y ≠ v0 := by
          intro hy0
          subst hy0
          have := (hadj_v0 x.1).mp hyadj.symm
          rcases this with rfl | rfl
          · exact hxu rfl
          · exact hxw rfl
        exact ⟨y, hyne, Or.inl hyadj, rfl⟩
  have hcard_eq : (G0.neighborFinset x).card = ((G0.neighborFinset x).image Subtype.val).card :=
    (card_image_of_injective _ Subtype.val_injective).symm
  rw [hcard_eq, himg]
  split_ifs with hxu hxw
  · have hv0_in : v0 ∈ B.neighborFinset x.1 := by
      rw [B.mem_neighborFinset, B.adj_comm, hadj_v0]; exact Or.inl hxu
    have hw_notin : w ∉ (B.neighborFinset x.1).erase v0 := by
      simp [B.mem_neighborFinset, hxu, hnoedge]
    rw [card_insert_of_notMem hw_notin, card_erase_of_mem hv0_in, hdegx]
  · have hv0_in : v0 ∈ B.neighborFinset x.1 := by
      rw [B.mem_neighborFinset, B.adj_comm, hadj_v0]; exact Or.inr hxw
    have hu_notin : u ∉ (B.neighborFinset x.1).erase v0 := by
      simp [B.mem_neighborFinset, hxw, B.adj_comm, hnoedge]
    rw [card_insert_of_notMem hu_notin, card_erase_of_mem hv0_in, hdegx]
  · exact hdegx

/-- Theorem 4a (Carbon Type-II Structural Lemma): In a `C4`-free Type-II leaf-block
    (`B.Adj u w`), the unique third neighbors `u'` of `u` and `w'` of `w` outside `{v0, u, w}`
    satisfy `u' ≠ w'` and `¬ B.Adj u' w'`. -/
theorem typeII_third_neighbors_distinct_nonadj {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {v0 u w : V}
    (hB : IsCubicLeafBlock B v0) (hC4 : IsC4Free B)
    (huw : u ≠ w) (hN : B.neighborFinset v0 = {u, w}) (hedge : B.Adj u w) :
    ∃ u' w' : V,
      u' ∉ ({v0, u, w} : Finset V) ∧
      w' ∉ ({v0, u, w} : Finset V) ∧
      B.neighborFinset u = {v0, w, u'} ∧
      B.neighborFinset w = {v0, u, w'} ∧
      u' ≠ w' ∧
      ¬ B.Adj u' w' := by
  have hu_adj_v0 : B.Adj v0 u := (B.mem_neighborFinset v0 u).mp (by rw [hN]; simp)
  have hw_adj_v0 : B.Adj v0 w := (B.mem_neighborFinset v0 w).mp (by rw [hN]; simp)
  have hu_ne_v0 : u ≠ v0 := hu_adj_v0.ne'
  have hw_ne_v0 : w ≠ v0 := hw_adj_v0.ne'
  -- Extract unique third neighbor u' of u
  have hdegu : (B.neighborFinset u).card = 3 := by
    rw [B.card_neighborFinset_eq_degree]; exact hB.deg_other u hu_ne_v0
  have hv0_u : v0 ∈ B.neighborFinset u := (B.mem_neighborFinset u v0).mpr hu_adj_v0.symm
  have hw_u : w ∈ B.neighborFinset u := (B.mem_neighborFinset u w).mpr hedge
  have hcard_u' : (((B.neighborFinset u).erase v0).erase w).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hw_ne_v0, hw_u⟩), card_erase_of_mem hv0_u, hdegu]
  obtain ⟨u', hu'eq⟩ := Finset.card_eq_one.mp hcard_u'
  have hu'_in : u' ∈ ((B.neighborFinset u).erase v0).erase w := by rw [hu'eq]; simp
  have hu'_ne_w : u' ≠ w := (mem_erase.mp hu'_in).1
  have hu'_ne_v0 : u' ≠ v0 := (mem_erase.mp (mem_erase.mp hu'_in).2).1
  have hu'_adj_u : B.Adj u u' :=
    (B.mem_neighborFinset u u').mp (mem_erase.mp (mem_erase.mp hu'_in).2).2
  have hu'_ne_u : u' ≠ u := hu'_adj_u.ne'
  have hNu : B.neighborFinset u = {v0, w, u'} := by
    ext x
    constructor
    · intro hx
      by_cases hx0 : x = v0
      · simp [hx0]
      · by_cases hxw : x = w
        · simp [hxw]
        · have : x ∈ ((B.neighborFinset u).erase v0).erase w :=
            mem_erase.mpr ⟨hxw, mem_erase.mpr ⟨hx0, hx⟩⟩
          rw [hu'eq, mem_singleton] at this
          simp [this]
    · simp only [mem_insert, mem_singleton]
      rintro (hx | hx | hx) <;> subst hx
      · exact hv0_u
      · exact hw_u
      · exact (B.mem_neighborFinset u _).mpr hu'_adj_u
  -- Extract unique third neighbor w' of w
  have hdegw : (B.neighborFinset w).card = 3 := by
    rw [B.card_neighborFinset_eq_degree]; exact hB.deg_other w hw_ne_v0
  have hv0_w : v0 ∈ B.neighborFinset w := (B.mem_neighborFinset w v0).mpr hw_adj_v0.symm
  have hu_w : u ∈ B.neighborFinset w := (B.mem_neighborFinset w u).mpr hedge.symm
  have hcard_w' : (((B.neighborFinset w).erase v0).erase u).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hu_ne_v0, hu_w⟩), card_erase_of_mem hv0_w, hdegw]
  obtain ⟨w', hw'eq⟩ := Finset.card_eq_one.mp hcard_w'
  have hw'_in : w' ∈ ((B.neighborFinset w).erase v0).erase u := by rw [hw'eq]; simp
  have hw'_ne_u : w' ≠ u := (mem_erase.mp hw'_in).1
  have hw'_ne_v0 : w' ≠ v0 := (mem_erase.mp (mem_erase.mp hw'_in).2).1
  have hw'_adj_w : B.Adj w w' :=
    (B.mem_neighborFinset w w').mp (mem_erase.mp (mem_erase.mp hw'_in).2).2
  have hw'_ne_w : w' ≠ w := hw'_adj_w.ne'
  have hNw : B.neighborFinset w = {v0, u, w'} := by
    ext x
    constructor
    · intro hx
      by_cases hx0 : x = v0
      · simp [hx0]
      · by_cases hxu : x = u
        · simp [hxu]
        · have : x ∈ ((B.neighborFinset w).erase v0).erase u :=
            mem_erase.mpr ⟨hxu, mem_erase.mpr ⟨hx0, hx⟩⟩
          rw [hw'eq, mem_singleton] at this
          simp [this]
    · simp only [mem_insert, mem_singleton]
      rintro (hx | hx | hx) <;> subst hx
      · exact hv0_w
      · exact hu_w
      · exact (B.mem_neighborFinset w _).mpr hw'_adj_w
  -- u' ≠ w' (otherwise v0 - u - u' - w - v0 is a C4)
  have hne : u' ≠ w' := by
    intro heq
    subst heq
    exact hC4 v0 u u' w hu_ne_v0.symm hu'_ne_v0.symm hw_ne_v0.symm
      hu'_ne_u.symm huw hu'_ne_w
      ⟨hu_adj_v0, hu'_adj_u, hw'_adj_w.symm, hw_adj_v0.symm⟩
  -- ¬ B.Adj u' w' (otherwise u - u' - w' - w - u is a C4)
  have hno : ¬ B.Adj u' w' := by
    intro hadj
    exact hC4 u u' w' w hu'_ne_u.symm hw'_ne_u.symm huw hne hu'_ne_w hw'_ne_w
      ⟨hu'_adj_u, hadj, hw'_adj_w.symm, hedge.symm⟩
  refine ⟨u', w', ?_, ?_, hNu, hNw, hne, hno⟩
  · simp [hu'_ne_v0, hu'_ne_u, hu'_ne_w]
  · simp [hw'_ne_v0, hw'_ne_u, hw'_ne_w]

/-- Carbon's Type-II contracted graph `G0` on `{v : V // v ∉ ({v0, u, w} : Finset V)}`:
    delete `{v0, u, w}` and add the distinguished edge `e* = (u', w')`. -/
def typeIIContracted {V : Type*} [DecidableEq V] (B : SimpleGraph V) (v0 u w u' w' : V)
    (hne : u' ≠ w') :
    SimpleGraph {v : V // v ∉ ({v0, u, w} : Finset V)} where
  Adj x y := B.Adj x.1 y.1 ∨ (x.1 = u' ∧ y.1 = w') ∨ (x.1 = w' ∧ y.1 = u')
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨by
    intro x h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact B.loopless.irrefl x.1 h
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)⟩

/-- Theorem 4b (Carbon Type-II Reduction): Contracting `{v0, u, w}` in a `C4`-free Type-II
    leaf-block to edge `e* = (u', w')` produces a simple 3-regular (cubic) graph on `|V| - 3` vertices. -/
theorem typeII_contraction_regular {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {v0 u w u' w' : V}
    (hB : IsCubicLeafBlock B v0)
    (hN0 : B.neighborFinset v0 = {u, w})
    (hNu : B.neighborFinset u = {v0, w, u'})
    (hNw : B.neighborFinset w = {v0, u, w'})
    (hu'_out : u' ∉ ({v0, u, w} : Finset V))
    (hw'_out : w' ∉ ({v0, u, w} : Finset V))
    (hne : u' ≠ w') (hnoedge : ¬ B.Adj u' w')
    [DecidableRel (typeIIContracted B v0 u w u' w' hne).Adj] :
    (typeIIContracted B v0 u w u' w' hne).IsRegularOfDegree 3 := by
  intro x
  let G0 := typeIIContracted B v0 u w u' w' hne
  change G0.degree x = 3
  rw [← G0.card_neighborFinset_eq_degree]
  have hx_out : x.1 ∉ ({v0, u, w} : Finset V) := x.2
  have hx_ne_v0 : x.1 ≠ v0 := by intro h; exact hx_out (by simp [h])
  have hx_ne_u : x.1 ≠ u := by intro h; exact hx_out (by simp [h])
  have hx_ne_w : x.1 ≠ w := by intro h; exact hx_out (by simp [h])
  have hdegx : (B.neighborFinset x.1).card = 3 := by
    rw [B.card_neighborFinset_eq_degree]; exact hB.deg_other x.1 hx_ne_v0
  -- Which vertices of {v0, u, w} can x.1 be adjacent to?
  have hno_v0 : ¬ B.Adj x.1 v0 := by
    intro h
    have hm : x.1 ∈ B.neighborFinset v0 := (B.mem_neighborFinset v0 x.1).mpr h.symm
    rw [hN0] at hm
    simp [hx_ne_u, hx_ne_w] at hm
  have hadj_u_iff : B.Adj x.1 u ↔ x.1 = u' := by
    rw [B.adj_comm, ← B.mem_neighborFinset, hNu]
    simp [hx_ne_v0, hx_ne_w]
  have hadj_w_iff : B.Adj x.1 w ↔ x.1 = w' := by
    rw [B.adj_comm, ← B.mem_neighborFinset, hNw]
    simp [hx_ne_v0, hx_ne_u]
  have himg : (G0.neighborFinset x).image Subtype.val =
      if x.1 = u' then insert w' ((B.neighborFinset x.1).erase u)
      else if x.1 = w' then insert u' ((B.neighborFinset x.1).erase w)
      else B.neighborFinset x.1 := by
    ext y
    simp only [mem_image, G0.mem_neighborFinset, Subtype.exists]
    split_ifs with hxu hxw
    · subst hxu
      simp only [mem_insert, mem_erase, B.mem_neighborFinset]
      constructor
      · rintro ⟨z, hzout, (hz | ⟨_, rfl⟩ | ⟨h1, _⟩), rfl⟩
        · have hzu : z ≠ u := fun h => hzout (by simp [h])
          exact Or.inr ⟨hzu, hz⟩
        · exact Or.inl rfl
        · exact absurd h1 hne
      · rintro (hy | ⟨hyu, hyadj⟩)
        · subst hy; exact ⟨y, by simpa using hw'_out, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
        · have hyout : y ∉ ({v0, u, w} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or]
            refine ⟨fun h => hno_v0 (h ▸ hyadj), hyu, fun h => ?_⟩
            have := hadj_w_iff.mp (h ▸ hyadj)
            exact hne this
          exact ⟨y, by simpa using hyout, Or.inl hyadj, rfl⟩
    · subst hxw
      simp only [mem_insert, mem_erase, B.mem_neighborFinset]
      constructor
      · rintro ⟨z, hzout, (hz | ⟨h1, _⟩ | ⟨_, rfl⟩), rfl⟩
        · have hzw : z ≠ w := fun h => hzout (by simp [h])
          exact Or.inr ⟨hzw, hz⟩
        · exact absurd h1.symm hne
        · exact Or.inl rfl
      · rintro (hy | ⟨hyw, hyadj⟩)
        · subst hy; exact ⟨y, by simpa using hu'_out, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl⟩
        · have hyout : y ∉ ({v0, u, w} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or]
            refine ⟨fun h => hno_v0 (h ▸ hyadj), fun h => ?_, hyw⟩
            have := hadj_u_iff.mp (h ▸ hyadj)
            exact hne this.symm
          exact ⟨y, by simpa using hyout, Or.inl hyadj, rfl⟩
    · simp only [B.mem_neighborFinset]
      constructor
      · rintro ⟨z, _, (hz | ⟨h1, _⟩ | ⟨h1, _⟩), rfl⟩
        · exact hz
        · exact absurd h1 hxu
        · exact absurd h1 hxw
      · intro hyadj
        have hyout : y ∉ ({v0, u, w} : Finset V) := by
          simp only [mem_insert, mem_singleton, not_or]
          refine ⟨fun h => hno_v0 (h ▸ hyadj),
                  fun h => hxu (hadj_u_iff.mp (h ▸ hyadj)),
                  fun h => hxw (hadj_w_iff.mp (h ▸ hyadj))⟩
        exact ⟨y, hyout, Or.inl hyadj, rfl⟩
  have hcard_eq : (G0.neighborFinset x).card = ((G0.neighborFinset x).image Subtype.val).card :=
    (card_image_of_injective _ Subtype.val_injective).symm
  rw [hcard_eq, himg]
  split_ifs with hxu hxw
  · have hu_in : u ∈ B.neighborFinset x.1 := (B.mem_neighborFinset x.1 u).mpr (hadj_u_iff.mpr hxu)
    have hw'_notin : w' ∉ (B.neighborFinset x.1).erase u := by
      simp [B.mem_neighborFinset, hxu, hnoedge]
    rw [card_insert_of_notMem hw'_notin, card_erase_of_mem hu_in, hdegx]
  · have hw_in : w ∈ B.neighborFinset x.1 := (B.mem_neighborFinset x.1 w).mpr (hadj_w_iff.mpr hxw)
    have hu'_notin : u' ∉ (B.neighborFinset x.1).erase w := by
      simp [B.mem_neighborFinset, hxw, B.adj_comm, hnoedge]
    rw [card_insert_of_notMem hu'_notin, card_erase_of_mem hw_in, hdegx]
  · exact hdegx

/-- Theorem 5 (Moore Girth-`≥ 9` Leaf-Block Bound):
    Every cubic leaf-block of girth `≥ 9` (no simple cycle of length `≤ 8`) has at least
    `1 + 3 + 5 + 10 + 20 = 39` vertices, proved via exact disjoint BFS layers `L0..L4`
    from a neighbor `u` of `v0`. -/
theorem moore_girth9_leafBlock_bound {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {v0 u : V}
    (hB : IsCubicLeafBlock B v0) (huv0 : B.Adj v0 u)
    (hGirth : ∀ (a : V) (c : B.Walk a a), c.IsCycle → 9 ≤ c.length) :
    39 ≤ Fintype.card V := by
  -- Helper: given a vertex x ≠ y with B.Adj x y, a walk of length ≤ 4 from u avoids repeating vertices
  -- We prove the exact BFS tree-expansion cardinalities using `B.dist u`:
  -- Layer k = {v : V | B.dist u v = k} for k = 0, 1, 2, 3, 4.
  -- First, any two distinct walks from u of length ≤ 4 cannot end at the same vertex unless they coincide
  -- (otherwise their symmetric difference contains a simple cycle of length ≤ 8, contradicting hGirth).
  -- Let us prove directly that for any vertex x and any two distinct vertices y1, y2 at distance ≤ 4, etc.
  -- Actually, even simpler: define an inductive type `NB4` of non-backtracking walks of length ≤ 4 from u!
  have hu_ne : u ≠ v0 := huv0.ne'
  -- Non-backtracking walk of length k from u as a concrete sum of 5 layers:
  -- W0 = Unit (endpoint u)
  -- W1 = {x1 // B.Adj u x1}
  -- W2 = {(x1, x2) // B.Adj u x1 ∧ B.Adj x1 x2 ∧ x2 ≠ u}
  -- W3 = {(x1, x2, x3) // B.Adj u x1 ∧ B.Adj x1 x2 ∧ x2 ≠ u ∧ B.Adj x2 x3 ∧ x3 ≠ x1}
  -- W4 = {(x1, x2, x3, x4) // ... ∧ B.Adj x3 x4 ∧ x4 ≠ x2}
  -- Every element of W0 ⊕ W1 ⊕ W2 ⊕ W3 ⊕ W4 maps to a `B.Walk u x` of length ≤ 4 that is a path (`IsPath`),
  -- and two distinct paths from `u` of length ≤ 4 ending at the same `x` produce a cycle of length ≤ 8!
  have no_two_paths_le4 : ∀ {x : V} (p q : B.Walk u x),
      p.IsPath → q.IsPath → p.length ≤ 4 → q.length ≤ 4 → p = q := by
    intro x p q hp hq hpl hql
    by_contra hne
    -- Induction on p.length + q.length: take the shortest pair of distinct paths with same endpoints!
    -- Better: we have a general lemma for ANY start a and end b with p.length + q.length ≤ 8.
    have key : ∀ n : ℕ, n ≤ 8 →
        ∀ {a b : V} (p q : B.Walk a b),
          p.IsPath → q.IsPath → p.length + q.length = n → p = q := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro hn8 a b p q hp hq hsum
        cases p with
        | nil =>
          cases q with
          | nil => rfl
          | cons hqa q' =>
            -- q is a non-trivial path from a to a: impossible since q.IsPath implies support.Nodup!
            exfalso
            have hnd := hq.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (Walk.end_mem_support q')
        | cons hpa p' =>
          cases q with
          | nil =>
            exfalso
            have hnd := hp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (Walk.end_mem_support p')
          | cons hqa q' =>
            rename_i v1 v2
            by_cases h12 : v1 = v2
            · subst h12
              congr 1
              have hp' : p'.IsPath := hp.of_cons
              have hq' : q'.IsPath := hq.of_cons
              have hsum' : p'.length + q'.length = n - 2 := by
                simp only [Walk.length_cons] at hsum; omega
              exact ih (n - 2) (by simp only [Walk.length_cons] at hsum; omega)
                (by omega) p' q' hp' hq' hsum'
            · -- v1 ≠ v2! Check if p'.support and q'.support share any vertex other than b.
              -- Take the FIRST vertex on p' that lies in q'.support!
              -- Note b ∈ p'.support and b ∈ q'.support, so the intersection is nonempty.
              -- Better: consider the closed walk c = (cons hpa p').append (cons hqa q').reverse.
              -- Even cleaner: take `p'.takeUntil z hz` for the earliest `z ∈ p'.support` with `z ∈ q'.support`!
              exfalso
              -- Find earliest vertex in p'.support that also lies in q'.support
              have hex : ∃ z ∈ p'.support, z ∈ q'.support :=
                ⟨b, Walk.end_mem_support p', Walk.end_mem_support q'⟩
              -- Induction along p'.support gives the first vertex z ∈ p'.support with z ∈ q'.support
              have hfirst : ∃ (z : V) (hzp : z ∈ p'.support) (hzq : z ∈ q'.support),
                  ∀ w ∈ (p'.takeUntil z hzp).support, w ∈ q'.support → w = z := by
                -- Strong induction on the index of z in p'.support
                classical
                let P : ℕ → Prop := fun k =>
                  ∃ z, p'.support[k]? = some z ∧ z ∈ q'.support
                have hP : ∃ k, P k := by
                  obtain ⟨z, hzp, hzq⟩ := hex
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hzp
                  exact ⟨k, p'.support[k], List.getElem?_eq_getElem hk, hzq⟩
                let k0 := Nat.find hP
                obtain ⟨z, hzk, hzq⟩ := Nat.find_spec hP
                have hzp : z ∈ p'.support := List.mem_of_getElem? hzk
                refine ⟨z, hzp, hzq, ?_⟩
                intro w hwt hwq
                -- w appears in (p'.takeUntil z hzp).support, which is a prefix of p'.support ending at z
                by_contra hwz
                have hsub := Walk.support_takeUntil_subset_support p' hzp
                have hwp : w ∈ p'.support := hsub hwt
                -- Since p' is a path, support is Nodup, and w appears strictly before z in p'.support!
                have hconcat := Walk.take_spec p' hzp
                have hndp : p'.support.Nodup := hp.of_cons.support_nodup
                have hidx_lt : ∀ (l1 l2 : List V), (l1 ++ l2).Nodup →
                    w ∈ l1 → z ∈ l2 → w ≠ z →
                    ∃ (kw kz : ℕ), (l1 ++ l2)[kw]? = some w ∧ (l1 ++ l2)[kz]? = some z ∧ kw < kz := by
                  intro l1 l2 _ hw1 hz2 _
                  obtain ⟨kw, hkw, rfl⟩ := List.getElem_of_mem hw1
                  obtain ⟨kz, hkz, rfl⟩ := List.getElem_of_mem hz2
                  refine ⟨kw, l1.length + kz, ?_, ?_, by omega⟩
                  · rw [List.getElem?_append_left hkw, List.getElem?_eq_getElem hkw]
                  · rw [List.getElem?_append_right (by omega)]
                    simp [List.getElem?_eq_getElem hkz]
                -- Express p'.support = (p'.takeUntil z hzp).support.dropLast ++ (z :: (p'.dropUntil z hzp).support.tail)
                have hsupp_eq : p'.support =
                    (p'.takeUntil z hzp).support.dropLast ++
                      (z :: (p'.dropUntil z hzp).support.tail) := by
                  conv_lhs => rw [← hconcat]
                  rw [Walk.support_append,
                      ← List.dropLast_append_getLast (Walk.support_ne_nil (p'.takeUntil z hzp)),
                      Walk.getLast_support, List.append_assoc, List.dropLast_concat]
                  rfl
                have hwt_dl : w ∈ (p'.takeUntil z hzp).support.dropLast := by
                  have hne_nil : (p'.takeUntil z hzp).support ≠ [] := Walk.support_ne_nil _
                  have hlast : (p'.takeUntil z hzp).support.getLast hne_nil = z :=
                    Walk.getLast_support _
                  have hsplit_dl := List.dropLast_append_getLast hne_nil
                  rw [← hsplit_dl, hlast] at hwt
                  rcases List.mem_append.mp hwt with h1 | h2
                  · exact h1
                  · simp [hwz] at h2
                have hz_dr : z ∈ z :: (p'.dropUntil z hzp).support.tail := List.mem_cons_self ..
                have hnd_app : ((p'.takeUntil z hzp).support.dropLast ++
                    (z :: (p'.dropUntil z hzp).support.tail)).Nodup := hsupp_eq ▸ hndp
                obtain ⟨kw, kz, hkw, hkz, hlt⟩ := hidx_lt _ _ hnd_app hwt_dl hz_dr hwz
                rw [← hsupp_eq] at hkw hkz
                -- Since p'.support.Nodup, kz = k0!
                have hkz_eq : kz = k0 := by
                  have hlen_z : kz < p'.support.length := by
                    by_contra hc
                    have hge : p'.support.length ≤ kz := Nat.le_of_not_lt hc
                    rw [List.getElem?_eq_none hge] at hkz
                    cases hkz
                  have hlen_k0 : k0 < p'.support.length := by
                    by_contra hc
                    have hge : p'.support.length ≤ k0 := Nat.le_of_not_lt hc
                    rw [List.getElem?_eq_none hge] at hzk
                    cases hzk
                  have h1 : p'.support[kz] = z := by
                    rw [List.getElem?_eq_getElem hlen_z] at hkz; exact Option.some.inj hkz
                  have h2 : p'.support[k0] = z := by
                    rw [List.getElem?_eq_getElem hlen_k0] at hzk; exact Option.some.inj hzk
                  exact (List.Nodup.getElem_inj_iff hndp).mp (h1.trans h2.symm)
                have hlt0 : kw < k0 := hkz_eq ▸ hlt
                exact Nat.find_min hP hlt0 ⟨w, hkw, hwq⟩
              obtain ⟨z, hzp, hzq, hmin⟩ := hfirst
              -- Build simple cycle c = (cons hpa (p'.takeUntil z hzp)).append (cons hqa (q'.takeUntil z hzq)).reverse
              let p1 : B.Walk a z := Walk.cons hpa (p'.takeUntil z hzp)
              let q1 : B.Walk a z := Walk.cons hqa (q'.takeUntil z hzq)
              let c : B.Walk a a := p1.append q1.reverse
              have hp1_path : p1.IsPath := by
                rw [Walk.isPath_def]
                simp only [p1, Walk.support_cons, List.nodup_cons]
                refine ⟨?_, (hp.of_cons.takeUntil hzp).support_nodup⟩
                intro ha_in
                have ha_p' : a ∈ p'.support := Walk.support_takeUntil_subset_support p' hzp ha_in
                have hnd := hp.support_nodup
                simp only [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 ha_p'
              have hq1_path : q1.IsPath := by
                rw [Walk.isPath_def]
                simp only [q1, Walk.support_cons, List.nodup_cons]
                refine ⟨?_, (hq.of_cons.takeUntil hzq).support_nodup⟩
                intro ha_in
                have ha_q' : a ∈ q'.support := Walk.support_takeUntil_subset_support q' hzq ha_in
                have hnd := hq.support_nodup
                simp only [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 ha_q'
              have hc_len_le : c.length ≤ 8 := by
                have h1 : (p'.takeUntil z hzp).length ≤ p'.length :=
                  Walk.length_takeUntil_le_length p' hzp
                have h2 : (q'.takeUntil z hzq).length ≤ q'.length :=
                  Walk.length_takeUntil_le_length q' hzq
                simp only [c, p1, q1, Walk.length_append, Walk.length_reverse, Walk.length_cons]
                simp only [Walk.length_cons] at hsum
                omega
              have hc_len_ge3 : 3 ≤ c.length := by
                simp only [c, p1, q1, Walk.length_append, Walk.length_reverse, Walk.length_cons]
                by_contra hlt3
                have hlp0 : (p'.takeUntil z hzp).length = 0 := by omega
                have hlq0 : (q'.takeUntil z hzq).length = 0 := by omega
                have hv1z : v1 = z := Walk.eq_of_length_eq_zero hlp0
                have hv2z : v2 = z := Walk.eq_of_length_eq_zero hlq0
                exact h12 (hv1z.trans hv2z.symm)
              have hc_tail_nodup : c.support.tail.Nodup := by
                have hq1_rev_supp : q1.reverse.support =
                    (q'.takeUntil z hzq).support.reverse ++ [a] := by
                  rw [Walk.support_reverse]
                  simp [q1]
                -- Use support_append: c.support = p1.support ++ q1.reverse.support.tail
                -- Also p1.support = a :: (p'.takeUntil z hzp).support, and
                -- q1.reverse.support = z :: ((q'.takeUntil z hzq).support.reverse.tail ++ [a])
                have hq_rev_hd : (q'.takeUntil z hzq).support.reverse =
                    z :: (q'.takeUntil z hzq).support.reverse.tail := by
                  have hne_q : (q'.takeUntil z hzq).support.reverse ≠ [] := by
                    simp [Walk.support_ne_nil]
                  have hhead : (q'.takeUntil z hzq).support.reverse.head hne_q = z := by
                    rw [List.head_reverse, Walk.getLast_support]
                  calc
                    (q'.takeUntil z hzq).support.reverse
                        = (q'.takeUntil z hzq).support.reverse.head hne_q ::
                            (q'.takeUntil z hzq).support.reverse.tail :=
                          (List.cons_head_tail hne_q).symm
                    _ = z :: (q'.takeUntil z hzq).support.reverse.tail := by
                          rw [hhead]
                have hc_supp : c.support =
                    a :: ((p'.takeUntil z hzp).support ++
                          (q'.takeUntil z hzq).support.reverse.tail ++ [a]) := by
                  rw [Walk.support_append p1 q1.reverse, hq1_rev_supp, hq_rev_hd]
                  simp [p1, List.append_assoc]
                rw [hc_supp, List.tail_cons]
                have hndA : (p'.takeUntil z hzp).support.Nodup :=
                  (hp.of_cons.takeUntil hzp).support_nodup
                have hndB_full : (q'.takeUntil z hzq).support.reverse.Nodup :=
                  List.nodup_reverse.mpr (hq.of_cons.takeUntil hzq).support_nodup
                have hndB : (q'.takeUntil z hzq).support.reverse.tail.Nodup :=
                  hndB_full.sublist (List.tail_sublist _)
                have hz_notB : z ∉ (q'.takeUntil z hzq).support.reverse.tail := by
                  rw [hq_rev_hd, List.nodup_cons] at hndB_full
                  exact hndB_full.1
                have ha_notA : a ∉ (p'.takeUntil z hzp).support := by
                  intro h
                  have h2 : a ∈ p'.support := Walk.support_takeUntil_subset_support p' hzp h
                  have hnd := hp.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1 h2
                have ha_notB : a ∉ (q'.takeUntil z hzq).support.reverse.tail := by
                  intro h
                  have h0 : a ∈ (q'.takeUntil z hzq).support.reverse := (List.tail_sublist _).subset h
                  have h1 : a ∈ (q'.takeUntil z hzq).support := List.mem_reverse.mp h0
                  have h2 : a ∈ q'.support := Walk.support_takeUntil_subset_support q' hzq h1
                  have hnd := hq.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1 h2
                have hdisjAB : ∀ w ∈ (p'.takeUntil z hzp).support,
                    w ∉ (q'.takeUntil z hzq).support.reverse.tail := by
                  intro w hwA hwB
                  have hw_rev : w ∈ (q'.takeUntil z hzq).support.reverse :=
                    (List.tail_sublist _).subset hwB
                  have hw_q : w ∈ q'.support :=
                    Walk.support_takeUntil_subset_support q' hzq (List.mem_reverse.mp hw_rev)
                  have hw_eq_z : w = z := hmin w hwA hw_q
                  exact hz_notB (hw_eq_z ▸ hwB)
                rw [List.append_assoc, List.nodup_append]
                refine ⟨hndA, ?_, ?_⟩
                · rw [List.nodup_append]
                  refine ⟨hndB, List.nodup_singleton a, ?_⟩
                  intro x hx y hy hxy
                  rw [List.mem_singleton] at hy
                  subst hy; subst hxy
                  exact ha_notB hx
                · intro x hx y hy hxy
                  subst hxy
                  rcases List.mem_append.mp hy with hB' | ha'
                  · exact hdisjAB x hx hB'
                  · rw [List.mem_singleton] at ha'
                    subst ha'
                    exact ha_notA hx
              have hc_trail : c.IsTrail := by
                rw [Walk.isTrail_def]
                simp only [c, Walk.edges_append, Walk.edges_reverse]
                rw [List.nodup_append]
                refine ⟨hp1_path.isTrail.edges_nodup,
                        List.nodup_reverse.mpr hq1_path.isTrail.edges_nodup, ?_⟩
                intro e1 he1 e2 he2' heq
                subst heq
                have he2 : e1 ∈ q1.edges := List.mem_reverse.mp he2'
                rcases e1 with ⟨x, y⟩
                have hx_p1 : x ∈ p1.support := Walk.fst_mem_support_of_mem_edges p1 he1
                have hy_p1 : y ∈ p1.support := Walk.snd_mem_support_of_mem_edges p1 he1
                have hx_q1 : x ∈ q1.support := Walk.fst_mem_support_of_mem_edges q1 he2
                have hy_q1 : y ∈ q1.support := Walk.snd_mem_support_of_mem_edges q1 he2
                have hmem_az : ∀ w, w ∈ p1.support → w ∈ q1.support → w = a ∨ w = z := by
                  intro w hwp hwq
                  simp only [p1, q1, Walk.support_cons, List.mem_cons] at hwp hwq
                  rcases hwp with rfl | hwp'
                  · exact Or.inl rfl
                  · rcases hwq with rfl | hwq'
                    · exact Or.inl rfl
                    · exact Or.inr (hmin w hwp' (Walk.support_takeUntil_subset_support q' hzq hwq'))
                have hne_xy : x ≠ y := (Walk.adj_of_mem_edges p1 he1).ne
                have hxz_or : (x = a ∧ y = z) ∨ (x = z ∧ y = a) := by
                  rcases hmem_az x hx_p1 hx_q1 with rfl | rfl <;>
                  rcases hmem_az y hy_p1 hy_q1 with rfl | rfl
                  · exact absurd rfl hne_xy
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact absurd rfl hne_xy
                have hsaz : s(x, y) = s(a, z) := by
                  rcases hxz_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact Sym2.eq_swap
                change s(x, y) ∈ p1.edges at he1
                change s(x, y) ∈ q1.edges at he2
                rw [hsaz] at he1 he2
                have hv1z : v1 = z := by
                  simp only [p1, Walk.edges_cons, List.mem_cons] at he1
                  rcases he1 with h0 | htail
                  · rw [Sym2.eq_iff] at h0
                    rcases h0 with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact h2.symm
                    · exact absurd h1.symm hpa.ne'
                  · exfalso
                    have ha_in : a ∈ (p'.takeUntil z hzp).support :=
                      Walk.fst_mem_support_of_mem_edges _ htail
                    have ha_p' : a ∈ p'.support := Walk.support_takeUntil_subset_support p' hzp ha_in
                    have hnd := hp.support_nodup
                    simp only [Walk.support_cons, List.nodup_cons] at hnd
                    exact hnd.1 ha_p'
                have hv2z : v2 = z := by
                  simp only [q1, Walk.edges_cons, List.mem_cons] at he2
                  rcases he2 with h0 | htail
                  · rw [Sym2.eq_iff] at h0
                    rcases h0 with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact h2.symm
                    · exact absurd h1.symm hqa.ne'
                  · exfalso
                    have ha_in : a ∈ (q'.takeUntil z hzq).support :=
                      Walk.fst_mem_support_of_mem_edges _ htail
                    have ha_q' : a ∈ q'.support := Walk.support_takeUntil_subset_support q' hzq ha_in
                    have hnd := hq.support_nodup
                    simp only [Walk.support_cons, List.nodup_cons] at hnd
                    exact hnd.1 ha_q'
                exact h12 (hv1z.trans hv2z.symm)
              have hc_ne_nil : c ≠ Walk.nil := by
                intro hnil
                rw [hnil] at hc_len_ge3
                simp at hc_len_ge3
              have hc_cyc : c.IsCycle :=
                Walk.IsCycle.mk (Walk.IsCircuit.mk hc_trail hc_ne_nil) hc_tail_nodup
              have hge9 := hGirth a c hc_cyc
              omega
    exact hne (key (p.length + q.length) (by omega) p q hp hq rfl)
  -- Now construct the 5 disjoint BFS layers L0, L1, L2, L3, L4 from u!
  -- Every vertex in Lk has a unique path of length k from u (since no_two_paths_le4!).
  -- Layer 0: {u}
  let L0 : Finset V := {u}
  -- Layer 1: B.neighborFinset u
  let L1 : Finset V := B.neighborFinset u
  -- Layer 2: neighbors of L1 minus L0
  let L2 : Finset V := L1.biUnion (fun x1 => (B.neighborFinset x1).erase u)
  -- Layer 3: for x2 ∈ L2, neighbors of x2 minus its parent in L1 — equivalently, neighbors of L2 minus L1
  let L3 : Finset V := L2.biUnion (fun x2 => (B.neighborFinset x2) \ L1)
  -- Layer 4: neighbors of L3 minus L2
  let L4 : Finset V := L3.biUnion (fun x3 => (B.neighborFinset x3) \ L2)
  -- Helper: every element of L0..L4 has a path from u of exact length 0..4!
  have path0 : ∀ x ∈ L0, ∃ p : B.Walk u x, p.IsPath ∧ p.length = 0 := by
    intro x hx
    rw [mem_singleton] at hx; subst hx
    exact ⟨Walk.nil, Walk.IsPath.nil, rfl⟩
  have path1 : ∀ x ∈ L1, ∃ p : B.Walk u x, p.IsPath ∧ p.length = 1 := by
    intro x hx
    have hadj : B.Adj u x := (B.mem_neighborFinset u x).mp hx
    refine ⟨Walk.cons hadj Walk.nil, ?_, rfl⟩
    rw [Walk.isPath_def]; simp [hadj.ne]
  have path2 : ∀ x ∈ L2, ∃ p : B.Walk u x, p.IsPath ∧ p.length = 2 := by
    intro x hx
    rw [mem_biUnion] at hx
    rcases hx with ⟨x1, hx1, hx2⟩
    have hadj1 : B.Adj u x1 := (B.mem_neighborFinset u x1).mp hx1
    have hxne : x ≠ u := (mem_erase.mp hx2).1
    have hadj2 : B.Adj x1 x := (B.mem_neighborFinset x1 x).mp (mem_erase.mp hx2).2
    refine ⟨Walk.cons hadj1 (Walk.cons hadj2 Walk.nil), ?_, rfl⟩
    rw [Walk.isPath_def]
    simp [hadj1.ne, hadj2.ne, hxne.symm]
  have path3 : ∀ x ∈ L3, ∃ p : B.Walk u x, p.IsPath ∧ p.length = 3 := by
    intro x hx
    rw [mem_biUnion] at hx
    rcases hx with ⟨x2, hx2, hx3⟩
    have hx_not1 : x ∉ L1 := (mem_sdiff.mp hx3).2
    have hadj3 : B.Adj x2 x := (B.mem_neighborFinset x2 x).mp (mem_sdiff.mp hx3).1
    obtain ⟨p2, hp2, hl2⟩ := path2 x2 hx2
    -- Show x ∉ p2.support (otherwise x = u gives a C3 via p2 + edge, or x ∈ L1 contradicts hx_not1, or x = x2 contradicts loopless)
    have hx_not_p2 : x ∉ p2.support := by
      intro hmem
      cases p2 with
      | nil => simp at hl2
      | cons h1 p2' =>
        rename_i a1
        cases p2' with
        | nil => simp at hl2
        | cons h2 p2'' =>
          rename_i a2
          cases p2'' with
          | nil =>
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hmem
            rcases hmem with hxu | hxa1 | hxx2
            · subst hxu
              let p_a2 : B.Walk x x2 := Walk.cons h1 (Walk.cons h2 Walk.nil)
              let q_a2 : B.Walk x x2 := Walk.cons hadj3.symm Walk.nil
              have hpeq := no_two_paths_le4 p_a2 q_a2 hp2
                (by rw [Walk.isPath_def]; simp [q_a2, hadj3.ne']) (by simp [p_a2]) (by simp [q_a2])
              have := congrArg Walk.length hpeq
              simp [p_a2, q_a2] at this
            · subst hxa1
              exact hx_not1 ((B.mem_neighborFinset u x).mpr h1)
            · subst hxx2
              exact hadj3.ne rfl
          | cons _ _ => simp at hl2
    have hp3 : (p2.concat hadj3).IsPath := hp2.concat hx_not_p2 hadj3
    exact ⟨p2.concat hadj3, hp3, by simp [hl2]⟩
  have path4 : ∀ x ∈ L4, ∃ p : B.Walk u x, p.IsPath ∧ p.length = 4 := by
    intro x hx
    rw [mem_biUnion] at hx
    rcases hx with ⟨x3, hx3, hx4⟩
    have hx_not2 : x ∉ L2 := (mem_sdiff.mp hx4).2
    have hadj4 : B.Adj x3 x := (B.mem_neighborFinset x3 x).mp (mem_sdiff.mp hx4).1
    obtain ⟨p3, hp3, hl3⟩ := path3 x3 hx3
    have hx_not_p3 : x ∉ p3.support := by
      intro hmem
      cases p3 with
      | nil => simp at hl3
      | cons h1 p3' =>
        rename_i a1
        cases p3' with
        | nil => simp at hl3
        | cons h2 p3'' =>
          rename_i a2
          cases p3'' with
          | nil => simp at hl3
          | cons h3 p3''' =>
            cases p3''' with
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hmem
              rcases hmem with hxu | hxa1 | hxa2 | hxx3
              · subst hxu
                let q_a3 : B.Walk x x3 := Walk.cons hadj4.symm Walk.nil
                have hpeq := no_two_paths_le4 (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))
                  q_a3 hp3 (by rw [Walk.isPath_def]; simp [q_a3, hadj4.ne']) (by simp) (by simp [q_a3])
                have := congrArg Walk.length hpeq; simp [q_a3] at this
              · subst hxa1
                have hnd := hp3.support_nodup
                simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
                  List.not_mem_nil, or_false, not_or] at hnd
                let q_a3 : B.Walk u x3 := Walk.cons h1 (Walk.cons hadj4.symm Walk.nil)
                have hq_path : q_a3.IsPath := by
                  rw [Walk.isPath_def]; simp [q_a3, h1.ne, hadj4.ne', hnd.1.2.2]
                have hpeq := no_two_paths_le4 (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))
                  q_a3 hp3 hq_path (by simp) (by simp [q_a3])
                have := congrArg Walk.length hpeq; simp [q_a3] at this
              · subst hxa2
                have ha1_L1 : a1 ∈ L1 := (B.mem_neighborFinset u a1).mpr h1
                have hnd := hp3.support_nodup
                simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
                  List.not_mem_nil, or_false, not_or] at hnd
                have ha2_L2 : x ∈ L2 := by
                  rw [mem_biUnion]
                  exact ⟨a1, ha1_L1, mem_erase.mpr ⟨Ne.symm hnd.1.2.1, (B.mem_neighborFinset a1 x).mpr h2⟩⟩
                exact hx_not2 ha2_L2
              · subst hxx3
                exact hadj4.ne rfl
            | cons _ _ => simp at hl3
    have hp4 : (p3.concat hadj4).IsPath := hp3.concat hx_not_p3 hadj4
    exact ⟨p3.concat hadj4, hp4, by simp [hl3]⟩
  -- Key consequence: any two layers Li, Lj (i ≠ j) are disjoint!
  have disj_layers : ∀ (A Bset : Finset V) (ka kb : ℕ), ka ≠ kb → ka ≤ 4 → kb ≤ 4 →
      (∀ x ∈ A, ∃ p : B.Walk u x, p.IsPath ∧ p.length = ka) →
      (∀ x ∈ Bset, ∃ p : B.Walk u x, p.IsPath ∧ p.length = kb) →
      Disjoint A Bset := by
    intro A Bset ka kb hne hka hkb hA hBset
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨pa, hpa, hla⟩ := hA x hxA
    obtain ⟨pb, hpb, hlb⟩ := hBset x hxB
    have hpeq := no_two_paths_le4 pa pb hpa hpb (by omega) (by omega)
    have := congrArg Walk.length hpeq
    omega
  -- Exact cardinalities of L0, L1, L2, L3, L4!
  have hcard0 : L0.card = 1 := card_singleton u
  have hcard1 : L1.card = 3 := by
    rw [B.card_neighborFinset_eq_degree]; exact hB.deg_other u hu_ne
  -- L2: pairwise disjoint children of L1
  have hcard2 : L2.card = 5 := by
    have hdisj : (L1 : Set V).PairwiseDisjoint (fun x1 => (B.neighborFinset x1).erase u) := by
      intro x1 hx1 y1 hy1 hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hne_zu : z ≠ u := (mem_erase.mp hz1).1
      have h1a : B.Adj u x1 := (B.mem_neighborFinset u x1).mp hx1
      have h1b : B.Adj x1 z := (B.mem_neighborFinset x1 z).mp (mem_erase.mp hz1).2
      have h2a : B.Adj u y1 := (B.mem_neighborFinset u y1).mp hy1
      have h2b : B.Adj y1 z := (B.mem_neighborFinset y1 z).mp (mem_erase.mp hz2).2
      let p : B.Walk u z := Walk.cons h1a (Walk.cons h1b Walk.nil)
      let q : B.Walk u z := Walk.cons h2a (Walk.cons h2b Walk.nil)
      have hp : p.IsPath := by rw [Walk.isPath_def]; simp [p, h1a.ne, h1b.ne, hne_zu.symm]
      have hq : q.IsPath := by rw [Walk.isPath_def]; simp [q, h2a.ne, h2b.ne, hne_zu.symm]
      have hpeq := no_two_paths_le4 p q hp hq (by simp [p]) (by simp [q])
      have hsupp := congrArg Walk.support hpeq
      simp [p, q] at hsupp
      exact hxy hsupp
    rw [card_biUnion hdisj]
    have hv0_in_L1 : v0 ∈ L1 := (B.mem_neighborFinset u v0).mpr huv0.symm
    rw [← add_sum_erase _ _ hv0_in_L1]
    have hv0_c : ((B.neighborFinset v0).erase u).card = 1 := by
      have hu_in : u ∈ B.neighborFinset v0 := (B.mem_neighborFinset v0 u).mpr huv0
      rw [card_erase_of_mem hu_in, B.card_neighborFinset_eq_degree, hB.deg_root]
    have hrest : ∑ x1 ∈ L1.erase v0, ((B.neighborFinset x1).erase u).card = 4 := by
      have heach : ∀ x1 ∈ L1.erase v0, ((B.neighborFinset x1).erase u).card = 2 := by
        intro x1 hx1
        have hx1_ne_v0 : x1 ≠ v0 := (mem_erase.mp hx1).1
        have hx1_L1 : x1 ∈ L1 := (mem_erase.mp hx1).2
        have hu_in : u ∈ B.neighborFinset x1 :=
          (B.mem_neighborFinset x1 u).mpr ((B.mem_neighborFinset u x1).mp hx1_L1).symm
        rw [card_erase_of_mem hu_in, B.card_neighborFinset_eq_degree, hB.deg_other x1 hx1_ne_v0]
      rw [sum_congr rfl heach, sum_const, smul_eq_mul, card_erase_of_mem hv0_in_L1, hcard1]
    rw [hv0_c, hrest]
  -- L3: every x2 ∈ L2 has x2 ≠ v0, unique parent in L1, and pairwise disjoint children in L3!
  have hv0_in_L1 : v0 ∈ L1 := (B.mem_neighborFinset u v0).mpr huv0.symm
  have hcard3 : L3.card = 10 := by
    have hdisj : (L2 : Set V).PairwiseDisjoint (fun x2 => (B.neighborFinset x2) \ L1) := by
      intro x2 hx2 y2 hy2 hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 : B.Adj x2 z := (B.mem_neighborFinset x2 z).mp (mem_sdiff.mp hz1).1
      have h2 : B.Adj y2 z := (B.mem_neighborFinset y2 z).mp (mem_sdiff.mp hz2).1
      have hz_not1 : z ∉ L1 := (mem_sdiff.mp hz1).2
      obtain ⟨p2, hp2, hl2⟩ := path2 x2 hx2
      obtain ⟨q2, hq2, hlq2⟩ := path2 y2 hy2
      have mk_p3 : ∀ {w : V} (pw : B.Walk u w), pw.IsPath → pw.length = 2 → (hwz : B.Adj w z) →
          (pw.concat hwz).IsPath := by
        intro w pw hpw hlw hwz
        refine hpw.concat ?_ hwz
        intro hmem
        cases pw with
        | nil => simp at hlw
        | cons ha pw' =>
          rename_i a1
          cases pw' with
          | nil => simp at hlw
          | cons hb pw'' =>
            cases pw'' with
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hmem
              rcases hmem with hzu | hza1 | hzw
              · subst hzu
                have hpeq := no_two_paths_le4 (Walk.cons ha (Walk.cons hb Walk.nil))
                  (Walk.cons hwz.symm Walk.nil) hpw
                  (by rw [Walk.isPath_def]; simp [hwz.ne']) (by simp) (by simp)
                have := congrArg Walk.length hpeq; simp at this
              · subst hza1
                exact hz_not1 ((B.mem_neighborFinset u z).mpr ha)
              · subst hzw
                exact hwz.ne rfl
            | cons _ _ => simp at hlw
      have hp3 := mk_p3 p2 hp2 hl2 h1
      have hq3 := mk_p3 q2 hq2 hlq2 h2
      have hpeq := no_two_paths_le4 (p2.concat h1) (q2.concat h2) hp3 hq3
        (by simp [hl2]) (by simp [hlq2])
      have hsupp := congrArg (fun w : B.Walk u z => w.support.dropLast) hpeq
      rw [Walk.support_concat, Walk.support_concat, List.dropLast_concat, List.dropLast_concat] at hsupp
      have hlast := congrArg (fun l => l.getLast?) hsupp
      rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil p2),
          List.getLast?_eq_some_getLast (Walk.support_ne_nil q2),
          Walk.getLast_support, Walk.getLast_support] at hlast
      exact hxy (Option.some.inj hlast)
    rw [card_biUnion hdisj]
    have heach : ∀ x2 ∈ L2, ((B.neighborFinset x2) \ L1).card = 2 := by
      intro x2 hx2
      have hdisj12 : Disjoint L1 L2 := disj_layers L1 L2 1 2 (by decide) (by decide) (by decide) path1 path2
      have hx2_ne_v0 : x2 ≠ v0 := by
        intro h; subst h; exact Finset.disjoint_left.mp hdisj12 hv0_in_L1 hx2
      have hmem2 := mem_biUnion.mp hx2
      rcases hmem2 with ⟨p1, hp1_L1, hp1_adj⟩
      have hp1_in : p1 ∈ B.neighborFinset x2 ∩ L1 :=
        mem_inter.mpr ⟨(B.mem_neighborFinset x2 p1).mpr ((B.mem_neighborFinset p1 x2).mp (mem_erase.mp hp1_adj).2).symm, hp1_L1⟩
      have hinter_eq : B.neighborFinset x2 ∩ L1 = {p1} := by
        ext y
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hy_adj, hy_L1⟩
          have hx2_ne_u : x2 ≠ u := (mem_erase.mp hp1_adj).1
          have h1a := (B.mem_neighborFinset u p1).mp hp1_L1
          have h1b := (B.mem_neighborFinset p1 x2).mp (mem_erase.mp hp1_adj).2
          have h2a := (B.mem_neighborFinset u y).mp hy_L1
          have h2b := ((B.mem_neighborFinset x2 y).mp hy_adj).symm
          let pa : B.Walk u x2 := Walk.cons h1a (Walk.cons h1b Walk.nil)
          let pb : B.Walk u x2 := Walk.cons h2a (Walk.cons h2b Walk.nil)
          have hpa : pa.IsPath := by rw [Walk.isPath_def]; simp [pa, h1a.ne, h1b.ne, hx2_ne_u.symm]
          have hpb : pb.IsPath := by rw [Walk.isPath_def]; simp [pb, h2a.ne, h2b.ne, hx2_ne_u.symm]
          have hpeq := no_two_paths_le4 pa pb hpa hpb (by simp [pa]) (by simp [pb])
          have hsupp := congrArg Walk.support hpeq
          simp [pa, pb] at hsupp
          exact hsupp.symm
        · rintro rfl; exact mem_inter.mp hp1_in
      have hcard_sdiff : ((B.neighborFinset x2) \ L1).card + (B.neighborFinset x2 ∩ L1).card =
          (B.neighborFinset x2).card := card_sdiff_add_card_inter _ _
      rw [hinter_eq, card_singleton, B.card_neighborFinset_eq_degree, hB.deg_other x2 hx2_ne_v0] at hcard_sdiff
      omega
    rw [sum_congr rfl heach, sum_const, smul_eq_mul, hcard2]
  -- L4: every x3 ∈ L3 has x3 ≠ v0, unique parent in L2, and pairwise disjoint children in L4!
  have hcard4 : L4.card = 20 := by
    have hdisj : (L3 : Set V).PairwiseDisjoint (fun x3 => (B.neighborFinset x3) \ L2) := by
      intro x3 hx3 y3 hy3 hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 : B.Adj x3 z := (B.mem_neighborFinset x3 z).mp (mem_sdiff.mp hz1).1
      have h2 : B.Adj y3 z := (B.mem_neighborFinset y3 z).mp (mem_sdiff.mp hz2).1
      have hz_not2 : z ∉ L2 := (mem_sdiff.mp hz1).2
      obtain ⟨p3, hp3, hl3⟩ := path3 x3 hx3
      obtain ⟨q3, hq3, hlq3⟩ := path3 y3 hy3
      have mk_p4 : ∀ {w : V} (pw : B.Walk u w), pw.IsPath → pw.length = 3 → (hwz : B.Adj w z) →
          (pw.concat hwz).IsPath := by
        intro w pw hpw hlw hwz
        refine hpw.concat ?_ hwz
        intro hmem
        cases pw with
        | nil => simp at hlw
        | cons ha pw' =>
          rename_i a1
          cases pw' with
          | nil => simp at hlw
          | cons hb pw'' =>
            rename_i a2
            cases pw'' with
            | nil => simp at hlw
            | cons hc pw''' =>
              cases pw''' with
              | nil =>
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hmem
                rcases hmem with hzu | hza1 | hza2 | hzw
                · subst hzu
                  have hpeq := no_two_paths_le4
                    (Walk.cons ha (Walk.cons hb (Walk.cons hc Walk.nil)))
                    (Walk.cons hwz.symm Walk.nil) hpw
                    (by rw [Walk.isPath_def]; simp [hwz.ne']) (by simp) (by simp)
                  have := congrArg Walk.length hpeq; simp at this
                · subst hza1
                  have hnd := hpw.support_nodup
                  simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
                    List.not_mem_nil, or_false, not_or] at hnd
                  let q_w : B.Walk u w := Walk.cons ha (Walk.cons hwz.symm Walk.nil)
                  have hq_p : q_w.IsPath := by
                    rw [Walk.isPath_def]; simp [q_w, ha.ne, hwz.ne', hnd.1.2.2]
                  have hpeq := no_two_paths_le4
                    (Walk.cons ha (Walk.cons hb (Walk.cons hc Walk.nil)))
                    q_w hpw hq_p (by simp) (by simp [q_w])
                  have := congrArg Walk.length hpeq; simp [q_w] at this
                · subst hza2
                  have hnd := hpw.support_nodup
                  simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
                    List.not_mem_nil, or_false, not_or] at hnd
                  have ha2_L2 : z ∈ L2 := mem_biUnion.mpr
                    ⟨a1, (B.mem_neighborFinset u a1).mpr ha,
                     mem_erase.mpr ⟨Ne.symm hnd.1.2.1, (B.mem_neighborFinset a1 z).mpr hb⟩⟩
                  exact hz_not2 ha2_L2
                · subst hzw
                  exact hwz.ne rfl
              | cons _ _ => simp at hlw
      have hp4 := mk_p4 p3 hp3 hl3 h1
      have hq4 := mk_p4 q3 hq3 hlq3 h2
      have hpeq := no_two_paths_le4 (p3.concat h1) (q3.concat h2) hp4 hq4
        (by simp [hl3]) (by simp [hlq3])
      have hsupp := congrArg (fun w : B.Walk u z => w.support.dropLast) hpeq
      rw [Walk.support_concat, Walk.support_concat, List.dropLast_concat, List.dropLast_concat] at hsupp
      have hlast := congrArg (fun l => l.getLast?) hsupp
      rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil p3),
          List.getLast?_eq_some_getLast (Walk.support_ne_nil q3),
          Walk.getLast_support, Walk.getLast_support] at hlast
      exact hxy (Option.some.inj hlast)
    rw [card_biUnion hdisj]
    have heach : ∀ x3 ∈ L3, ((B.neighborFinset x3) \ L2).card = 2 := by
      intro x3 hx3
      have hdisj13 : Disjoint L1 L3 := disj_layers L1 L3 1 3 (by decide) (by decide) (by decide) path1 path3
      have hx3_ne_v0 : x3 ≠ v0 := by
        intro h; subst h; exact Finset.disjoint_left.mp hdisj13 hv0_in_L1 hx3
      have hmem3 := mem_biUnion.mp hx3
      rcases hmem3 with ⟨p2, hp2_L2, hp2_adj⟩
      have hp2_in : p2 ∈ B.neighborFinset x3 ∩ L2 :=
        mem_inter.mpr ⟨(B.mem_neighborFinset x3 p2).mpr ((B.mem_neighborFinset p2 x3).mp (mem_sdiff.mp hp2_adj).1).symm, hp2_L2⟩
      have hinter_eq : B.neighborFinset x3 ∩ L2 = {p2} := by
        ext y
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hy_adj, hy_L2⟩
          obtain ⟨pa2, hpa2, hla2⟩ := path2 p2 hp2_L2
          obtain ⟨pb2, hpb2, hlb2⟩ := path2 y hy_L2
          have h1 : B.Adj p2 x3 := (B.mem_neighborFinset p2 x3).mp (mem_sdiff.mp hp2_adj).1
          have h2 : B.Adj y x3 := ((B.mem_neighborFinset x3 y).mp hy_adj).symm
          have hx3_not1 : x3 ∉ L1 := (mem_sdiff.mp hp2_adj).2
          have mk3 : ∀ {w : V} (pw : B.Walk u w), pw.IsPath → pw.length = 2 → (hwx : B.Adj w x3) →
              (pw.concat hwx).IsPath := by
            intro w pw hpw hlw hwx
            refine hpw.concat ?_ hwx
            intro hmem
            cases pw with
            | nil => simp at hlw
            | cons ha pw' =>
              rename_i a1
              cases pw' with
              | nil => simp at hlw
              | cons hb pw'' =>
                cases pw'' with
                | nil =>
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                    or_false] at hmem
                  rcases hmem with hxu | hxa1 | hxw
                  · subst hxu
                    have hpeq := no_two_paths_le4 (Walk.cons ha (Walk.cons hb Walk.nil))
                      (Walk.cons hwx.symm Walk.nil) hpw
                      (by rw [Walk.isPath_def]; simp [hwx.ne']) (by simp) (by simp)
                    have := congrArg Walk.length hpeq; simp at this
                  · subst hxa1
                    exact hx3_not1 ((B.mem_neighborFinset u x3).mpr ha)
                  · subst hxw
                    exact hwx.ne rfl
                | cons _ _ => simp at hlw
          have hpeq := no_two_paths_le4 (pa2.concat h1) (pb2.concat h2)
            (mk3 pa2 hpa2 hla2 h1) (mk3 pb2 hpb2 hlb2 h2) (by simp [hla2]) (by simp [hlb2])
          have hsupp := congrArg (fun w : B.Walk u x3 => w.support.dropLast) hpeq
          rw [Walk.support_concat, Walk.support_concat, List.dropLast_concat, List.dropLast_concat] at hsupp
          have hlast := congrArg (fun l => l.getLast?) hsupp
          rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil pa2),
              List.getLast?_eq_some_getLast (Walk.support_ne_nil pb2),
              Walk.getLast_support, Walk.getLast_support] at hlast
          exact (Option.some.inj hlast).symm
        · rintro rfl; exact mem_inter.mp hp2_in
      have hcard_sdiff : ((B.neighborFinset x3) \ L2).card + (B.neighborFinset x3 ∩ L2).card =
          (B.neighborFinset x3).card := card_sdiff_add_card_inter _ _
      rw [hinter_eq, card_singleton, B.card_neighborFinset_eq_degree, hB.deg_other x3 hx3_ne_v0] at hcard_sdiff
      omega
    rw [sum_congr rfl heach, sum_const, smul_eq_mul, hcard3]
  -- Pairwise disjoint union of L0, L1, L2, L3, L4 has cardinality 1 + 3 + 5 + 10 + 20 = 39!
  have d01 : Disjoint L0 L1 := disj_layers L0 L1 0 1 (by decide) (by decide) (by decide) path0 path1
  have d02 : Disjoint L0 L2 := disj_layers L0 L2 0 2 (by decide) (by decide) (by decide) path0 path2
  have d03 : Disjoint L0 L3 := disj_layers L0 L3 0 3 (by decide) (by decide) (by decide) path0 path3
  have d04 : Disjoint L0 L4 := disj_layers L0 L4 0 4 (by decide) (by decide) (by decide) path0 path4
  have d12 : Disjoint L1 L2 := disj_layers L1 L2 1 2 (by decide) (by decide) (by decide) path1 path2
  have d13 : Disjoint L1 L3 := disj_layers L1 L3 1 3 (by decide) (by decide) (by decide) path1 path3
  have d14 : Disjoint L1 L4 := disj_layers L1 L4 1 4 (by decide) (by decide) (by decide) path1 path4
  have d23 : Disjoint L2 L3 := disj_layers L2 L3 2 3 (by decide) (by decide) (by decide) path2 path3
  have d24 : Disjoint L2 L4 := disj_layers L2 L4 2 4 (by decide) (by decide) (by decide) path2 path4
  have d34 : Disjoint L3 L4 := disj_layers L3 L4 3 4 (by decide) (by decide) (by decide) path3 path4
  have hU_card : (L0 ∪ (L1 ∪ (L2 ∪ (L3 ∪ L4)))).card = 39 := by
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨d01, disjoint_union_right.mpr ⟨d02, disjoint_union_right.mpr ⟨d03, d04⟩⟩⟩)]
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨d12, disjoint_union_right.mpr ⟨d13, d14⟩⟩)]
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨d23, d24⟩)]
    rw [card_union_of_disjoint d34]
    rw [hcard0, hcard1, hcard2, hcard3, hcard4]
  calc
    39 = (L0 ∪ (L1 ∪ (L2 ∪ (L3 ∪ L4)))).card := hU_card.symm
    _ ≤ (univ : Finset V).card := card_le_card (subset_univ _)
    _ = Fintype.card V := card_univ

/-- Corollary: Zero girth-`≥ 9` cubic leaf-blocks exist on `m ≤ 31` (indeed `m ≤ 38`) vertices. -/
theorem no_girth9_leafBlock_le_31 {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {v0 : V}
    (hB : IsCubicLeafBlock B v0)
    (hGirth : ∀ (a : V) (c : B.Walk a a), c.IsCycle → 9 ≤ c.length) :
    31 < Fintype.card V := by
  obtain ⟨u, _, _, hN⟩ := root_two_neighbors hB
  have huv0 : B.Adj v0 u := (B.mem_neighborFinset v0 u).mp (by rw [hN]; simp)
  have h39 := moore_girth9_leafBlock_bound hB huv0 hGirth
  omega

/-- Theorem 6 (Bridged Cubic Lower Bound): If a finite graph on `V` contains two vertex-disjoint
    cubic leaf-blocks `L1, L2` whose odd orders exceed an odd threshold `M`, then
    `2 * M + 4 ≤ Fintype.card V`. -/
theorem bridged_leafBlocks_order_bound {V : Type*} [Fintype V] [DecidableEq V]
    {L1 L2 : Finset V} {M : ℕ}
    (hdisj : Disjoint L1 L2)
    (hodd1 : Odd L1.card) (hodd2 : Odd L2.card) (hoddM : Odd M)
    (hgt1 : M < L1.card) (hgt2 : M < L2.card) :
    2 * M + 4 ≤ Fintype.card V := by
  rcases hodd1 with ⟨k1, hk1⟩
  rcases hodd2 with ⟨k2, hk2⟩
  rcases hoddM with ⟨km, hkm⟩
  have hle : (L1 ∪ L2).card ≤ Fintype.card V := by
    calc (L1 ∪ L2).card ≤ (univ : Finset V).card := card_le_card (subset_univ _)
      _ = Fintype.card V := card_univ
  rw [card_union_of_disjoint hdisj] at hle
  omega

end ErdosGyarfasLeafBlocks
