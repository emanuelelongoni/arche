import Arche.Lessons.Astra.GrpCrystalPatterns2.Round

/-! The scalar product, in real coordinates, and the diagonal-sign example. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.RoundLattice

open Shared Round
open scoped Classical
noncomputable section

/-- The pullback bilinear form is symmetric and positive definite, and its
diagonal is exactly the squared length used in the squeezing argument. -/
theorem certificate :
    (∀ n : ℕ, 1 ≤ n → ∀ G : Subgroup (IntGL n), Finite G →
      ∃ B : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
        (∀ x, x ≠ 0 → 0 < B x x) ∧
        (∀ g ∈ G, ∀ x, B (linAct g x) (linAct g x) = B x x) ∧
        (∀ z : ZVec n, z ≠ 0 → 1 ≤ B (embedZ z) (embedZ z)) ∧
        Submodule.span ℝ {x | (∃ z, embedZ z = x) ∧ B x x = 1} = ⊤) ∧
    Nat.card signs = 4 ∧
    (∀ c : ℝ, 0 < c →
      (∃ T : OrthCoords 2, ∀ x, sqLen T x = rectangle c x) ∧
      ∀ g ∈ signs, ∀ x, rectangle c (linAct g x) = rectangle c x) ∧
    (∀ z : ZVec 2, z ≠ 0 → 1 ≤ rectangle 4 (embedZ z)) ∧
    (∀ z : ZVec 2, rectangle 4 (embedZ z) = 1 ↔ z = ![1, 0] ∨ z = ![-1, 0]) ∧
    (∃ T : OrthCoords 2, (∀ x, sqLen T x = rectangle 1 x) ∧ RoundForm signs T) ∧
    (∀ c : ℝ, c < 1 → ∃ z : ZVec 2, z ≠ 0 ∧ rectangle c (embedZ z) < 1) := by
  obtain ⟨card, inv, low, four, one, _⟩ := diagonal_example
  refine ⟨?_, card, inv, low, four, one, below_one⟩
  intro n hn G hf
  obtain ⟨T,hT⟩ := Round.round hn G hf
  let B := (innerₗ (EuclideanSpace ℝ (Fin n))).compl₁₂ T.toLinearMap T.toLinearMap
  have diag (x : Vec n) : B x x = sqLen T x := real_inner_self_eq_norm_sq (T x)
  refine ⟨B, fun x y => real_inner_comm (T y) (T x), fun x hx => ?_, ?_, ?_, ?_⟩
  · exact real_inner_self_pos.mpr (T.map_ne_zero_iff.mpr hx)
  · simp only [diag]; exact hT.invariant
  · simp only [diag]; exact hT.lower
  · simp only [diag]; exact hT.spans

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.RoundLattice
