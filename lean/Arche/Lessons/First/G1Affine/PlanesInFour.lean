import Arche.Lessons.First.G1Affine.Meet
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false

namespace Arche.Lessons.First.G1Affine.PlanesInFour

/-!
Two planes in a space of four dimensions (`x.geo.affine.planes-in-four.solution`).

Flats, the direction `joinDir P Q U W` of the smallest flat around `P + U` and `Q + W`, and the
theorem on two flats come from the file `Meet`.
-/

open Module Meet

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The five rows of the table for `E = P + U` and `F = Q + W`, numbered from `0` to `4`. Each row
gives `d = dim (U ∩ W)`, the set `E ∩ F` and the dimension of the join. -/
def Row (P Q : X) (U W : Submodule K V) : Fin 5 → Prop
  | 0 => finrank K ↥(U ⊓ W) = 0 ∧ (∃ R, flat P U ∩ flat Q W = {R}) ∧
      finrank K (joinDir P Q U W) = 4
  | 1 => finrank K ↥(U ⊓ W) = 1 ∧
      (∃ (R : X) (L : Submodule K V), finrank K L = 1 ∧ flat P U ∩ flat Q W = flat R L) ∧
      finrank K (joinDir P Q U W) = 3
  | 2 => finrank K ↥(U ⊓ W) = 1 ∧ flat P U ∩ flat Q W = ∅ ∧ finrank K (joinDir P Q U W) = 4
  | 3 => finrank K ↥(U ⊓ W) = 2 ∧ flat P U = flat Q W ∧ finrank K (joinDir P Q U W) = 2
  | 4 => finrank K ↥(U ⊓ W) = 2 ∧ flat P U ∩ flat Q W = ∅ ∧ finrank K (joinDir P Q U W) = 3

/-- Two rows never hold together: `d` and the dimension of the join tell them apart. -/
theorem row_unique {P Q : X} {U W : Submodule K V} {i j : Fin 5} (hi : Row P Q U W i)
    (hj : Row P Q U W j) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | (simp only [Row] at hi hj; omega)

theorem finite_of_plane {U : Submodule K V} (hU : finrank K U = 2) : FiniteDimensional K U :=
  .of_finrank_pos (by omega)

/-- `U ∩ W` is a subspace of `U`, so `d ≤ 2`. -/
theorem d_le_two {U W : Submodule K V} (hU : finrank K U = 2) : finrank K ↥(U ⊓ W) ≤ 2 := by
  have := finite_of_plane hU
  exact hU ▸ Submodule.finrank_mono (inf_le_left : U ⊓ W ≤ U)

/-- For `d = 2` the directions are equal. -/
theorem directions_eq {U W : Submodule K V} (hU : finrank K U = 2) (hW : finrank K W = 2)
    (hd : finrank K ↥(U ⊓ W) = 2) : U = W := by
  have := finite_of_plane hU
  have := finite_of_plane hW
  exact (Submodule.eq_of_le_of_finrank_eq inf_le_left (hd.trans hU.symm)).symm.trans
    (Submodule.eq_of_le_of_finrank_eq inf_le_right (hd.trans hW.symm))

/-- Step 1, planes with a common point: the join has the dimension `4 - d`, and `d` decides the
row. The dimension of the whole space is not used. -/
theorem rows_of_meet {P Q : X} {U W : Submodule K V} (hU : finrank K U = 2)
    (hW : finrank K W = 2) (h : (flat P U ∩ flat Q W).Nonempty) :
    (finrank K ↥(U ⊓ W) = 0 → Row P Q U W 0) ∧ (finrank K ↥(U ⊓ W) = 1 → Row P Q U W 1) ∧
      (finrank K ↥(U ⊓ W) = 2 → Row P Q U W 3) := by
  have := finite_of_plane hU
  have := finite_of_plane hW
  have hJ := finrank_join_of_meet h
  obtain ⟨R, hR⟩ := h
  have hI := inter_eq hR.1 hR.2
  refine ⟨fun hd => ⟨hd, ⟨R, ?_⟩, by omega⟩, fun hd => ⟨hd, ⟨R, _, hd, hI⟩, by omega⟩,
    fun hd => ⟨hd, ?_, by omega⟩⟩
  · rw [hI, Submodule.finrank_eq_zero.1 hd]
    ext S
    rw [mem_flat, Submodule.mem_bot, vsub_eq_zero_iff_eq, Set.mem_singleton_iff]
  · rw [flat_eq_of_mem hR.1, flat_eq_of_mem hR.2, directions_eq hU hW hd]

/-- Step 1, planes without a common point: the join has the dimension `5 - d`. -/
theorem finrank_join_disjoint {P Q : X} {U W : Submodule K V} (hU : finrank K U = 2)
    (hW : finrank K W = 2) (h : ¬ (flat P U ∩ flat Q W).Nonempty) :
    finrank K (joinDir P Q U W) + finrank K ↥(U ⊓ W) = 5 := by
  have := finite_of_plane hU
  have := finite_of_plane hW
  have hJ := finrank_join_of_not_meet h
  omega

theorem rows_of_not_meet {P Q : X} {U W : Submodule K V} (hU : finrank K U = 2)
    (hW : finrank K W = 2) (h : ¬ (flat P U ∩ flat Q W).Nonempty) :
    (finrank K ↥(U ⊓ W) = 1 → Row P Q U W 2) ∧ (finrank K ↥(U ⊓ W) = 2 → Row P Q U W 4) := by
  have hJ := finrank_join_disjoint hU hW h
  have he := Set.not_nonempty_iff_eq_empty.1 h
  exact ⟨fun hd => ⟨hd, he, by omega⟩, fun hd => ⟨hd, he, by omega⟩⟩

/-- Step 1: in a space of dimension at most `4` one of the five rows holds. -/
theorem some_row [FiniteDimensional K V] (hV : finrank K V ≤ 4) {P Q : X} {U W : Submodule K V}
    (hU : finrank K U = 2) (hW : finrank K W = 2) : ∃ i, Row P Q U W i := by
  have hd := d_le_two (W := W) hU
  by_cases h : (flat P U ∩ flat Q W).Nonempty
  · obtain ⟨h0, h1, h2⟩ := rows_of_meet hU hW h
    have : finrank K ↥(U ⊓ W) = 0 ∨ finrank K ↥(U ⊓ W) = 1 ∨ finrank K ↥(U ⊓ W) = 2 := by omega
    rcases this with h' | h' | h'
    exacts [⟨0, h0 h'⟩, ⟨1, h1 h'⟩, ⟨3, h2 h'⟩]
  · obtain ⟨h1, h2⟩ := rows_of_not_meet hU hW h
    -- the dimension `5 - d` of the join is at most `4`, so `d ≠ 0`
    have hJ := finrank_join_disjoint hU hW h
    have hle := (Submodule.finrank_le (joinDir P Q U W)).trans hV
    have : finrank K ↥(U ⊓ W) = 1 ∨ finrank K ↥(U ⊓ W) = 2 := by omega
    rcases this with h' | h'
    exacts [⟨2, h1 h'⟩, ⟨4, h2 h'⟩]

/-- Step 3: in a space of dimension `3` the first and the third row do not occur, because the join
would have the dimension `4`. -/
theorem no_row_in_three (hV : finrank K V = 3) (P Q : X) (U W : Submodule K V) :
    ¬ Row P Q U W 0 ∧ ¬ Row P Q U W 2 := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have hle := Submodule.finrank_le (joinDir P Q U W)
  exact ⟨fun h => by have := h.2.2; omega, fun h => by have := h.2.2; omega⟩

/-! ### The examples of Step 2 -/

section examples
variable {n : ℕ} {e : Fin n → V}

/-- The subspace spanned by the vectors `e_i` with `i ∈ s`. -/
def sp (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (e : Fin n → V)
    (s : Finset (Fin n)) : Submodule K V := Submodule.span K (e '' s)

theorem finrank_sp (he : LinearIndependent K e) (s : Finset (Fin n)) :
    finrank K (sp K e s) = s.card := by
  have h := finrank_span_eq_card (he.comp ((↑) : s → Fin n) Subtype.val_injective)
  rwa [Set.range_comp, Subtype.range_coe_subtype, Fintype.card_coe] at h

theorem sp_sup (s t : Finset (Fin n)) : sp K e s ⊔ sp K e t = sp K e (s ∪ t) := by
  rw [sp, sp, sp, ← Submodule.span_union, ← Set.image_union, Finset.coe_union]

theorem finrank_sp_inf (he : LinearIndependent K e) (s t : Finset (Fin n)) :
    (s ∪ t).card + finrank K ↥(sp K e s ⊓ sp K e t) = s.card + t.card := by
  have hs : FiniteDimensional K (sp K e s) := .span_of_finite K (s.finite_toSet.image e)
  have ht : FiniteDimensional K (sp K e t) := .span_of_finite K (t.finite_toSet.image e)
  have h := finrank_sum (sp K e s) (sp K e t)
  rwa [sp_sup, finrank_sp he, finrank_sp he, finrank_sp he] at h

/-- The planes through `0` meet there. -/
theorem meet_zero (U W : Submodule K V) : (flat (0 : V) U ∩ flat (0 : V) W).Nonempty :=
  ⟨0, self_mem_flat 0 U, self_mem_flat 0 W⟩

/-- If `i` is neither in `s` nor in `t`, then `e_i ∉ U + W`, and the flats do not meet. -/
theorem not_meet (he : LinearIndependent K e) (s t : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ s ∪ t) : ¬ (flat (0 : V) (sp K e s) ∩ flat (e i) (sp K e t)).Nonempty := by
  rw [common_point_iff, vsub_eq_sub, sub_zero, sp_sup]
  exact he.notMem_span_image (by simpa using hi)

end examples

end

/-- The second, the fourth and the fifth example, from three independent vectors `e₁, e₂, e₃` of
any space: `E = Ke₁ + Ke₂`, and `F` is `Ke₂ + Ke₃`, then `E`, then `e₃ + Ke₁ + Ke₂`. -/
theorem three_examples {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    {e : Fin n → V} (he : LinearIndependent K e) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    finrank K (sp K e {a, b}) = 2 ∧ finrank K (sp K e {b, c}) = 2 ∧
    Row (0 : V) 0 (sp K e {a, b}) (sp K e {b, c}) 1 ∧
    Row (0 : V) 0 (sp K e {a, b}) (sp K e {a, b}) 3 ∧
    Row (0 : V) (e c) (sp K e {a, b}) (sp K e {a, b}) 4 := by
  have h1 : finrank K (sp K e {a, b}) = 2 := by rw [finrank_sp he, Finset.card_pair hab]
  have h2 : finrank K (sp K e {b, c}) = 2 := by rw [finrank_sp he, Finset.card_pair hbc]
  have hu : ({a, b} ∪ {b, c} : Finset (Fin n)).card = 3 := by
    have : ({a, b} ∪ {b, c} : Finset (Fin n)) = {a, b, c} := by ext x; simp
    rw [this, Finset.card_eq_three]
    exact ⟨a, b, c, hab, hac, hbc, rfl⟩
  have d1 := finrank_sp_inf he {a, b} {b, c}
  rw [hu, Finset.card_pair hab, Finset.card_pair hbc] at d1
  refine ⟨h1, h2, (rows_of_meet h1 h2 (meet_zero _ _)).2.1 (by omega),
    (rows_of_meet h1 h1 (meet_zero _ _)).2.2 (by rw [inf_idem, h1]),
    (rows_of_not_meet h1 h1 (not_meet he _ _ ?_)).2 (by rw [inf_idem, h1])⟩
  simp [hac.symm, hbc.symm]

/-- `x.geo.affine.planes-in-four.solution`. -/
theorem planes_in_four (K : Type*) [Field K] :
    -- (a) in a space of dimension 4 exactly one row of the table holds; `P + joinDir P Q U W` is
    -- the smallest flat that contains the two planes
    (∀ (V X : Type*) [AddCommGroup V] [Module K V] [AddTorsor V X], finrank K V = 4 →
      ∀ (P Q : X) (U W : Submodule K V), finrank K U = 2 → finrank K W = 2 →
        (∃! i, Row P Q U W i) ∧
        IsLeast {H : Set X | IsFlat K H ∧ flat P U ⊆ H ∧ flat Q W ⊆ H}
          (flat P (joinDir P Q U W))) ∧
    -- (b) every row occurs in `K^4`
    (∀ i, ∃ (P Q : Fin 4 → K) (U W : Submodule K (Fin 4 → K)),
      finrank K U = 2 ∧ finrank K W = 2 ∧ Row P Q U W i) ∧
    -- (c) in a space of dimension 3 the first and the third row do not occur
    (∀ (V X : Type*) [AddCommGroup V] [Module K V] [AddTorsor V X], finrank K V = 3 →
      ∀ (P Q : X) (U W : Submodule K V), finrank K U = 2 → finrank K W = 2 →
        ¬ Row P Q U W 0 ∧ ¬ Row P Q U W 2) ∧
    -- the other three occur there
    (∀ i : Fin 5, i ≠ 0 → i ≠ 2 → ∃ (P Q : Fin 3 → K) (U W : Submodule K (Fin 3 → K)),
      finrank K U = 2 ∧ finrank K W = 2 ∧ Row P Q U W i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V X _ _ _ hV P Q U W hU hW
    have : FiniteDimensional K V := .of_finrank_pos (by omega)
    obtain ⟨i, hi⟩ := some_row (P := P) (Q := Q) hV.le hU hW
    exact ⟨⟨i, hi, fun j hj => row_unique hj hi⟩, join_isLeast P Q U W⟩
  · have he := (Pi.basisFun K (Fin 4)).linearIndependent
    set e := ⇑(Pi.basisFun K (Fin 4))
    obtain ⟨h1, h2, r1, r3, r4⟩ := three_examples he (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide)
    have h3 : finrank K (sp K e {2, 3}) = 2 := finrank_sp he _
    have d0 : 4 + _ = 2 + 2 := finrank_sp_inf he {0, 1} {2, 3}
    have d2 : 3 + _ = 2 + 2 := finrank_sp_inf he {0, 1} {1, 2}
    intro i
    fin_cases i
    · exact ⟨0, 0, _, _, h1, h3, (rows_of_meet h1 h3 (meet_zero _ _)).1 (by omega)⟩
    · exact ⟨0, 0, _, _, h1, h2, r1⟩
    · -- `F = e₄ + Ke₂ + Ke₃`
      exact ⟨0, e 3, _, _, h1, h2,
        (rows_of_not_meet h1 h2 (not_meet he _ _ (by decide))).1 (by omega)⟩
    · exact ⟨0, 0, _, _, h1, h1, r3⟩
    · exact ⟨0, e 2, _, _, h1, h1, r4⟩
  · intro V X _ _ _ hV P Q U W _ _
    exact no_row_in_three hV P Q U W
  · have he := (Pi.basisFun K (Fin 3)).linearIndependent
    obtain ⟨h1, h2, r1, r3, r4⟩ := three_examples he (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide)
    intro i h0 h2'
    fin_cases i
    · exact absurd rfl h0
    · exact ⟨0, 0, _, _, h1, h2, r1⟩
    · exact absurd rfl h2'
    · exact ⟨0, 0, _, _, h1, h1, r3⟩
    · exact ⟨0, _, _, _, h1, h1, r4⟩

/-- The remark: in the third row the planes are not parallel, although they do not meet, but a line
in one of them is parallel to a line in the other. -/
theorem remark {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    {P Q : X} {U W : Submodule K V} (hU : finrank K U = 2) (hW : finrank K W = 2)
    (h : Row P Q U W 2) :
    ¬ Parallel U W ∧ ∃ L : Submodule K V, finrank K L = 1 ∧ flat P L ⊆ flat P U ∧
      flat Q L ⊆ flat Q W := by
  have hd := h.1
  refine ⟨?_, U ⊓ W, hd, fun _ ⟨v, hv, e⟩ => ⟨v, hv.1, e⟩, fun _ ⟨v, hv, e⟩ => ⟨v, hv.2, e⟩⟩
  rintro (h' | h')
  · rw [inf_eq_left.2 h'] at hd; omega
  · rw [inf_eq_right.2 h'] at hd; omega

end Arche.Lessons.First.G1Affine.PlanesInFour
