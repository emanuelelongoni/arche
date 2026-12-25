import Arche.Lessons.LinearSecond.ReflectionLength

/-! lin.second.reflections.proof-by-what-moves: at most `n` reflections, read off from the exact
number of reflections in `ReflectionLength.lean`. -/

namespace Arche.Lessons.LinearSecond.WhatMoves
open LinearMap Module Arche.Lessons.Forms.Reflections
open Arche.Lessons.LinearSecond.ReflectionLength
noncomputable section
universe u
variable {K : Type*} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {B : LinearMap.BilinForm K V}

/-- lin.second.reflections.proof-by-what-moves. Every isometry is a product of at most `n`
reflections, and `-1` is not a product of fewer than `n`. -/
theorem reflections (two : (1 : K) + 1 ≠ 0) (s : B.IsSymm) (nd : B.Nondegenerate) :
    (∀ T : V ≃ₗ[K] V, (∀ x, B (T x) (T x) = B x x) →
      ∃ l : List (Normal B), l.length ≤ finrank K V ∧ word l = T) ∧
    ∀ l : List (Normal B), word l = LinearEquiv.neg K → finrank K V ≤ l.length := by
  constructor
  · -- Step 1. The number is `d ≤ n`, or `d + 2`, and then `d + 2 ≤ n`.
    intro T h
    obtain ⟨-, -, b, c⟩ :=
      reflectionLength two s nd T h (moves T) (fixed T) (mem_moves T) (mem_fixed T)
    by_cases usual : moves T = ⊥ ∨ ∃ w ∈ moves T, B w w ≠ 0
    · obtain ⟨l, hl, e⟩ := b usual
      exact ⟨l, hl.trans_le (moves T).finrank_le, e⟩
    · push Not at usual
      obtain ⟨-, le, ⟨l, hl, e⟩, -⟩ := c usual.1 usual.2
      exact ⟨l, hl.trans_le le, e⟩
  · -- Step 2. For `-1` the differences `-2v` fill the whole space.
    intro l e
    have a := (reflectionLength two s nd (LinearEquiv.neg K) (fun x => by simp) _ _
      (mem_moves _) (mem_fixed _)).2.1 l e
    have top : moves (LinearEquiv.neg K : V ≃ₗ[K] V) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      rw [mem_moves]
      refine ⟨-((1 + 1 : K)⁻¹ • v), ?_⟩
      have half : (1 + 1 : K)⁻¹ • v + (1 + 1 : K)⁻¹ • v = v := by
        rw [← add_smul, ← mul_two, ← one_add_one_eq_two, inv_mul_cancel₀ two, one_smul]
      simpa using half
    rwa [top, finrank_top] at a

end
end Arche.Lessons.LinearSecond.WhatMoves
