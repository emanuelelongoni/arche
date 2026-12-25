import Arche.Lessons.First.G1Motions.RightAngle
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Developments.SquaredPaper.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.motions.right-angle.squared-paper`, stated in the section
"A corner between two nails".

`X` is a Euclidean space of any dimension with the direction `V`, and `A -ᵥ P` is the vector `A - P`.
`OnLine A B F` says `F = A + t (B - A)` for a real `t`, and `Between A B F` asks `0 ≤ t ≤ 1` besides.
-/

open scoped RealInnerProductSpace
open Arche.Lessons.First.G1Motions.RightAngle (OnLine Between product part_a part_b
  foot_exists_unique remark)

/-- The figure with the square root: in the plane `ℂ` take `A = (0, 0)`, `B = (4, 0)`, `F = (1, 0)`
and `P = (1, √3)`. -/
theorem figure :
    ((⟨0, 0⟩ : ℂ) ≠ ⟨4, 0⟩ ∧ ⟪((⟨0, 0⟩ : ℂ) -ᵥ ⟨1, √3⟩ : ℂ), (⟨4, 0⟩ : ℂ) -ᵥ ⟨1, √3⟩⟫ = 0) ∧
    (OnLine (V := ℂ) (⟨0, 0⟩ : ℂ) ⟨4, 0⟩ ⟨1, 0⟩ ∧
      ⟪((⟨1, √3⟩ : ℂ) -ᵥ ⟨1, 0⟩ : ℂ), (⟨4, 0⟩ : ℂ) -ᵥ ⟨0, 0⟩⟫ = 0) ∧
    dist (⟨0, 0⟩ : ℂ) ⟨1, 0⟩ = 1 ∧ dist (⟨1, 0⟩ : ℂ) ⟨4, 0⟩ = 3 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨⟨1 / 4, ?_⟩, ?_⟩, ?_, ?_⟩
  · have := congrArg Complex.re h
    norm_num at this
  · simp [Complex.inner, h3]; norm_num
  · apply Complex.ext <;> simp
  · simp [Complex.inner]
  · rw [Complex.dist_eq_re_im]; norm_num
  · rw [Complex.dist_eq_re_im, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num

/-- The claim `m3`. -/
theorem certificate :
    (∀ (V X : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
        [NormedAddTorsor V X] (A B : X), A ≠ B →
      ∀ M : X, M = midpoint ℝ A B → ∀ P : X,
        -- `(A - P) · (B - P) = |P - M|² - |A - M|²`
        ⟪(A -ᵥ P : V), B -ᵥ P⟫ = dist P M ^ 2 - dist A M ^ 2 ∧
        -- so the two are perpendicular exactly if `|P - M| = |A - M|`
        (⟪(A -ᵥ P : V), B -ᵥ P⟫ = 0 ↔ dist P M = dist A M) ∧
        (⟪(A -ᵥ P : V), B -ᵥ P⟫ = 0 →
          -- the foot on the line `AB` exists and is unique
          (∃! F : X, OnLine (V := V) A B F ∧ ⟪(P -ᵥ F : V), B -ᵥ A⟫ = 0) ∧
          ∀ F : X, OnLine (V := V) A B F → ⟪(P -ᵥ F : V), B -ᵥ A⟫ = 0 →
            -- it lies between `A` and `B`, and `|PF|² = |AF| |FB|`
            Between (V := V) A B F ∧ dist P F ^ 2 = dist A F * dist F B ∧
            -- with `|AF| = 1` and `|FB| = 3` the height is `√3`
            (dist A F = 1 → dist F B = 3 → dist P F = √3))) ∧
    Irrational √3 ∧
    -- the figure: these lengths do occur, already in the plane
    ∃ A B F P : ℂ, (A ≠ B ∧ ⟪(A -ᵥ P : ℂ), B -ᵥ P⟫ = 0) ∧
      (OnLine (V := ℂ) A B F ∧ ⟪(P -ᵥ F : ℂ), B -ᵥ A⟫ = 0) ∧ dist A F = 1 ∧ dist F B = 3 := by
  refine ⟨?_, by simpa using Nat.prime_three.irrational_sqrt, _, _, _, _, figure⟩
  rintro V X _ _ _ _ A B hAB M rfl P
  refine ⟨product A B P, part_a A B P, fun hP => ⟨foot_exists_unique hAB P, fun F hF hp => ?_⟩⟩
  obtain ⟨-, h1, h2⟩ := part_b hAB hP hF hp
  exact ⟨h1, h2, remark hAB hP hF hp⟩

end Arche.Developments.SquaredPaper.Claim3
