import Arche.Lessons.Next.N1Circle.FiveHalf

namespace Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Five

open Arche.Lessons.Next.N1Circle.FiveHalf
open Complex (normSq normSq_eq_norm_sq)
noncomputable section

/-- Strengthen FiveHalf.double_near to retain the strict inequality in the reading. -/
lemma double_strict {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2)
    (far : 1 ≤ x ^ 2 + 5 * y ^ 2) :
    ∃ m n : ℤ, (2 * x - m) ^ 2 + 5 * (2 * y - n) ^ 2 < 0.538 := by
  have x2 : x ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have y2 : 3 / 20 ≤ |y| ^ 2 := by rw [sq_abs]; linarith
  have y38 : 0.38 < |y| := by
    by_contra h
    nlinarith [abs_nonneg y, not_lt.mp h]
  have m := abs_sub_round (2 * x)
  have m2 : (2 * x - round (2 * x)) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (2 * x - round (2 * x))]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |2 * y - n| < 0.24 := by
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at y38 hy
    · exact ⟨1, by rw [abs_lt]; push_cast; constructor <;> linarith⟩
    · exact ⟨-1, by rw [abs_lt]; push_cast; constructor <;> linarith⟩
  have n2 : (2 * y - n) ^ 2 < 0.24 ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (2 * y - n)]
  exact ⟨round (2 * x), n, by linarith⟩

theorem near (z : ℂ) : ∃ c : R, ‖z - c‖ < 1 ∨ ‖2*z - c‖^2 < 0.538 := by
  obtain ⟨x, y, hz⟩ := exists_coords z
  let γ := el (round x) (round y)
  have e : z - γ = ((x - round x : ℝ) : ℂ) + ((y - round y : ℝ) : ℂ) * w := by
    rw [hz]; simp only [γ, el]; push_cast; ring
  by_cases close : normSq (z - γ) < 1
  · rw [normSq_eq_norm_sq] at close
    exact ⟨γ,Or.inl ((sq_lt_one_iff₀ (norm_nonneg _)).mp close)⟩
  · rw [e, normSq_add, not_lt] at close
    obtain ⟨m,n,h⟩ := double_strict (abs_sub_round x) (abs_sub_round y) close
    refine ⟨2 * γ + el m n, Or.inr ?_⟩
    have e2 : 2*z - ((2 * γ + el m n : R) : ℂ) =
        ((2 * (x - round x) - m : ℝ) : ℂ) + ((2 * (y - round y) - n : ℝ) : ℂ) * w := by
      rw [hz]
      simp only [γ, el, Subring.coe_add, Subring.coe_mul, two_R]
      push_cast
      ring
    rwa [← normSq_eq_norm_sq, e2, normSq_add]

theorem m5 :
    (∀ z : ℂ, ∃ c : R, ‖z - c‖ < 1 ∨ ‖2*z - c‖^2 < 0.538) ∧
    (∀ I : Ideal R, I ≠ ⊥ →
      (∃ a ∈ I, a ≠ 0 ∧ ∀ b ∈ I, b ≠ 0 → ‖(a : ℂ)‖ ≤ ‖(b : ℂ)‖) ∧
      ∀ a ∈ I, a ≠ 0 → (∀ b ∈ I, b ≠ 0 → ‖(a : ℂ)‖ ≤ ‖(b : ℂ)‖) → ∀ b ∈ I, a ∣ 2*b) ∧
    (∀ J : Ideal H, ∃ g, J = Ideal.span {g}) :=
  ⟨near, fiveHalf.1, principal⟩

