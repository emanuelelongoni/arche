import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Finset.Sum

set_option autoImplicit false

namespace Arche.Developments.FallingRanks.Claim5

open Module

/-!
Certificate for the claim `m5` of `dev.lin.rank.products.falling-ranks`, stated in the problem
"Clubs in a town".

The inhabitants form a finite set `V`. A club is a subset of `V`, and the clubs form a set `F` of
subsets, so two clubs with the same members are one.
-/

/-- The table of the clubs over the field with two elements: a row for each club, a column for
each inhabitant, and 1 for a member. -/
def table {V : Type*} [DecidableEq V] (F : Finset (Finset V)) : Matrix F V (ZMod 2) :=
  fun c v => if v ∈ c.1 then 1 else 0

/-- The product of the table with its transpose counts the common members, as even or odd. -/
theorem table_mul {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) (c d : F) :
    (table F * (table F).transpose) c d = ((c.1 ∩ d.1).card : ZMod 2) := by
  simp [table, Matrix.mul_apply, ← ite_and, ← Finset.mem_inter, Finset.sum_ite_mem,
    Finset.inter_comm]

/-- Odd clubs with even common parts: there are at most as many as inhabitants. -/
theorem odd_bound {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (h1 : ∀ c ∈ F, Odd c.card) (h2 : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Even (c ∩ d).card) :
    F.card ≤ Fintype.card V := by
  have h : table F * (table F).transpose = 1 := by
    ext c d
    rw [table_mul]
    by_cases e : c = d
    · subst e
      rw [Finset.inter_self, Matrix.one_apply_eq]
      exact ZMod.natCast_eq_one_iff_odd.2 (h1 c.1 c.2)
    · rw [Matrix.one_apply_ne e]
      exact ZMod.natCast_eq_zero_iff_even.2 (h2 c.1 c.2 d.1 d.2 fun e' => e (Subtype.ext e'))
  have h3 := Matrix.rank_mul_le_left (table F) (table F).transpose
  rw [h, Matrix.rank_one, Fintype.card_coe] at h3
  exact h3.trans (Matrix.rank_le_card_width _)

/-- Even clubs with even common parts: there are at most `2 ^ ⌊n / 2⌋`. -/
theorem even_bound {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (h1 : ∀ c ∈ F, Even c.card) (h2 : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Even (c ∩ d).card) :
    F.card ≤ 2 ^ (Fintype.card V / 2) := by
  have h : table F * (table F).transpose = 0 := by
    ext c d
    rw [table_mul, Matrix.zero_apply]
    refine ZMod.natCast_eq_zero_iff_even.2 ?_
    by_cases e : c = d
    · subst e
      rw [Finset.inter_self]
      exact h1 c.1 c.2
    · exact h2 c.1 c.2 d.1 d.2 fun e' => e (Subtype.ext e')
  have h3 := Matrix.rank_add_rank_le_card_of_mul_eq_zero h
  rw [Matrix.rank_transpose] at h3
  let S := Submodule.span (ZMod 2) (Set.range (table F).row)
  have hS : Nat.card S = 2 ^ (table F).rank := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      Matrix.finrank_span_range_row]
  let g : F → S := fun c => ⟨(table F).row c, Submodule.subset_span ⟨c, rfl⟩⟩
  have hg : Function.Injective g := by
    intro c d e
    refine Subtype.ext (Finset.ext fun v => ?_)
    have e' : table F c v = table F d v := congrFun (congrArg Subtype.val e) v
    by_cases hc : v ∈ c.1 <;> by_cases hd : v ∈ d.1 <;> simp_all [table]
  have h4 := Nat.card_le_card_of_injective g hg
  rw [hS, Nat.card_eq_fintype_card, Fintype.card_coe] at h4
  exact h4.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Couples that join or stay away together: `2 ^ (n / 2)` even clubs with even common parts. -/
theorem even_example (V : Type*) [Fintype V] [DecidableEq V] (hV : Even (Fintype.card V)) :
    ∃ F : Finset (Finset V), (∀ c ∈ F, Even c.card) ∧
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Even (c ∩ d).card) ∧ F.card = 2 ^ (Fintype.card V / 2) := by
  obtain ⟨k, hk⟩ := hV
  have e : Fin k ⊕ Fin k ≃ V := Fintype.equivOfCardEq (by simp [hk])
  let g : Finset (Fin k) → Finset V := fun s => (s.disjSum s).map e.toEmbedding
  have hg : Function.Injective g := by
    intro s t h
    have h' := Finset.map_injective _ h
    ext x
    simpa using Finset.ext_iff.1 h' (Sum.inl x)
  have hc : ∀ s, Even (g s).card := fun s => ⟨s.card, by simp [g]⟩
  have hi : ∀ s t, g s ∩ g t = g (s ∩ t) := by
    intro s t
    simp only [g, ← Finset.map_inter]
    congr 1
    ext x
    cases x <;> simp
  refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨s, rfl⟩
    exact hc s
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
    rw [hi]
    exact hc _
  · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, hk]
    congr 1
    omega

/-- The claim `m5`, for every finite set `V`; its number `n` of elements is `Fintype.card V`. -/
theorem certificate (V : Type*) [Fintype V] [DecidableEq V] :
    -- odd members, even common parts: at most `n`
    (∀ F : Finset (Finset V), (∀ c ∈ F, Odd c.card) →
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Even (c ∩ d).card) → F.card ≤ Fintype.card V) ∧
    -- and `n` is possible
    (∃ F : Finset (Finset V), (∀ c ∈ F, Odd c.card) ∧
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Even (c ∩ d).card) ∧ F.card = Fintype.card V) ∧
    -- even members, even common parts: at most `2 ^ ⌊n / 2⌋` (the division rounds down)
    (∀ F : Finset (Finset V), (∀ c ∈ F, Even c.card) →
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Even (c ∩ d).card) → F.card ≤ 2 ^ (Fintype.card V / 2)) ∧
    -- and for even `n` the number `2 ^ (n / 2)` is possible
    (Even (Fintype.card V) → ∃ F : Finset (Finset V), (∀ c ∈ F, Even c.card) ∧
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Even (c ∩ d).card) ∧ F.card = 2 ^ (Fintype.card V / 2)) := by
  refine ⟨odd_bound, ⟨Finset.univ.image fun v => {v}, ?_, ?_, ?_⟩, even_bound, even_example V⟩
  · simp
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ h
    have hvw : v ≠ w := fun e => h (by rw [e])
    simp [Finset.singleton_inter_of_notMem, hvw]
  · rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

end Arche.Developments.FallingRanks.Claim5
