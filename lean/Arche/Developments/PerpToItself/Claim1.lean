import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Developments.PerpToItself.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.nearest.form.perpendicular-to-itself`, stated in the
opening and answered in the section "How large is the perpendicular space?".

The field with two elements is `ZMod 2`, a list of length `n` is a map `Fin n → ZMod 2`, and
`v ⬝ᵥ w` is the standard form `v₁w₁ + ... + vₙwₙ`.
-/

open Module

/-- The lists that are perpendicular to all lists in `U`, for the standard form. -/
def perp {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v | ∀ u ∈ U, v ⬝ᵥ u = 0}
  zero_mem' := fun u _ => zero_dotProduct u
  add_mem' := fun {a b} ha hb u hu => by rw [add_dotProduct, ha u hu, hb u hu, add_zero]
  smul_mem' := fun c a ha u hu => by rw [smul_dotProduct, ha u hu, smul_zero]

/-- The standard form as a bilinear form of Mathlib. -/
def std (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  dotProductBilin (ZMod 2) (ZMod 2)

/-- The standard form is nondegenerate. -/
theorem std_nondegenerate (n : ℕ) : (std n).Nondegenerate :=
  ⟨fun v h => dotProduct_eq_zero v h,
    fun v h => dotProduct_eq_zero v fun w => (dotProduct_comm v w).trans (h w)⟩

/-- `perp` is the orthogonal space of Mathlib. -/
theorem perp_eq {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    perp U = (std n).orthogonal U := by
  ext v
  exact forall₂_congr fun u _ => by rw [dotProduct_comm]; rfl

/-- The dimensions of a subspace and of its perpendicular space add up to the length. -/
theorem finrank_perp {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    finrank (ZMod 2) (perp U) = n - finrank (ZMod 2) U := by
  rw [perp_eq, LinearMap.BilinForm.finrank_orthogonal (std_nondegenerate n), finrank_fin_fun]

/-- A subspace with 4 lists of length five has 8 perpendicular lists. -/
theorem card_perp (U : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hU : Nat.card U = 4) :
    Nat.card (perp U) = 8 := by
  have h2 : finrank (ZMod 2) U = 2 := by
    rw [natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hU
    exact Nat.pow_right_injective le_rfl (hU.trans (by norm_num : 4 = 2 ^ 2))
  rw [natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_perp, h2]
  norm_num

/-- The claim `m1`. -/
theorem certificate :
    -- the lists of length two that are perpendicular to (1, 1)
    (∀ v : Fin 2 → ZMod 2, v ⬝ᵥ ![1, 1] = 0 ↔ v = ![0, 0] ∨ v = ![1, 1]) ∧
    -- so the line of (1, 1) is its own perpendicular line
    perp (Submodule.span (ZMod 2) {(![1, 1] : Fin 2 → ZMod 2)}) =
      Submodule.span (ZMod 2) {![1, 1]} ∧
    -- there are 32 lists of length five
    Nat.card (Fin 5 → ZMod 2) = 32 ∧
    -- for every subspace with 4 lists exactly 8 of them are perpendicular to all of it
    (∀ U : Submodule (ZMod 2) (Fin 5 → ZMod 2), Nat.card U = 4 →
      Nat.card {v : Fin 5 → ZMod 2 // ∀ u ∈ U, v ⬝ᵥ u = 0} = 8) ∧
    -- and there are subspaces with 4 lists
    (∃ U : Submodule (ZMod 2) (Fin 5 → ZMod 2), Nat.card U = 4) := by
  have h2 : ∀ v : Fin 2 → ZMod 2, v ⬝ᵥ ![1, 1] = 0 ↔ v = ![0, 0] ∨ v = ![1, 1] := by decide
  refine ⟨h2, ?_, by simp, fun U hU => card_perp U hU, ?_⟩
  · ext v
    rw [Submodule.mem_span_singleton]
    constructor
    · intro h
      rcases (h2 v).1 (h _ (Submodule.mem_span_singleton_self _)) with rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    · rintro ⟨a, rfl⟩ u hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hu
      have hab : ∀ a b : ZMod 2, a • ![1, 1] ⬝ᵥ b • (![1, 1] : Fin 2 → ZMod 2) = 0 := by decide
      exact hab a b
  · have hli : LinearIndependent (ZMod 2)
        ![(![1, 0, 0, 0, 0] : Fin 5 → ZMod 2), ![0, 1, 0, 0, 0]] := by
      rw [Fintype.linearIndependent_iff]
      decide
    refine ⟨Submodule.span (ZMod 2) (Set.range
      ![(![1, 0, 0, 0, 0] : Fin 5 → ZMod 2), ![0, 1, 0, 0, 0]]), ?_⟩
    rw [natCard_eq_pow_finrank (K := ZMod 2), finrank_span_eq_card hli, Nat.card_zmod,
      Fintype.card_fin]
    norm_num

end Arche.Developments.PerpToItself.Claim1
