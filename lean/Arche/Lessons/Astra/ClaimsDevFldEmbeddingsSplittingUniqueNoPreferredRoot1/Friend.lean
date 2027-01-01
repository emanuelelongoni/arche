import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevFldEmbeddingsSplittingUniqueNoPreferredRoot1.Friend
open MeasureTheory Set Real
noncomputable section

/-- Pair coordinates p + q y in the basis 1,y, with y² = -c - b y. -/
abbrev R (b c : ℝ) := QuadraticAlgebra ℝ (-c) (-b)

private theorem field_case (b c : ℝ) (h : b^2 < 4*c) : IsField (R b c) := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  rintro ⟨p,q⟩ hn
  let N := p^2 - b*p*q + c*q^2
  have hN : N ≠ 0 := by
    by_cases hq : q = 0
    · subst q
      have hp : p ≠ 0 := by
        intro e
        subst p
        exact hn rfl
      simpa [N] using pow_ne_zero 2 hp
    · have hpos := mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hq)
      unfold N
      nlinarith [sq_nonneg (2*p-b*q)]
  refine ⟨⟨(p-b*q)/N, -q/N⟩, ?_⟩
  apply QuadraticAlgebra.ext
  · change p*((p-b*q)/N) + (-c)*q*(-q/N) = 1
    field_simp
    unfold N
    ring
  · change p*(-q/N) + q*((p-b*q)/N) + (-b)*q*(-q/N) = 0
    field_simp
    ring

/-- The coordinates of (2y+b)/√(4c-b²). -/
def root (b c : ℝ) : R b c :=
  ⟨b / √(4*c-b^2), 2 / √(4*c-b^2)⟩

theorem certificate (b c : ℝ) :
    (b^2 < 4*c → IsField (R b c) ∧ root b c ≠ -root b c ∧
      ∀ z : R b c, z^2 = -1 ↔ z = root b c ∨ z = -root b c) ∧
    (4*c ≤ b^2 → ∀ z : R b c, z^2 ≠ -1) ∧
    (4*c < b^2 → ∃ u v : R b c, u ≠ 0 ∧ v ≠ 0 ∧ u*v = 0) ∧
    (b^2 = 4*c → (⟨b/2,1⟩ : R b c) ≠ 0 ∧ (⟨b/2,1⟩ : R b c)^2 = 0) := by
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · have hf := field_case b c h
    let : IsDomain (R b c) := hf.isDomain
    have hs := Real.sqrt_pos.2 (sub_pos.mpr h)
    have he := Real.sq_sqrt (sub_pos.mpr h).le
    have hr : (root b c)^2 = -1 := by
      rw [sq]
      apply QuadraticAlgebra.ext
      · simp [root, QuadraticAlgebra.re_one]
        field_simp
        nlinarith
      · simp [root, QuadraticAlgebra.im_one]
        field_simp
        ring
    refine ⟨hf, ?_, fun z => ?_⟩
    · intro hneg
      have e := congrArg QuadraticAlgebra.im hneg
      simp [root] at e
      have : 0 < 2 / √(4*c-b^2) := by positivity
      linarith
    · rw [← hr, sq_eq_sq_iff_eq_or_eq_neg]
  · rintro h ⟨p,q⟩ hz
    rw [sq] at hz
    have h1 := congrArg QuadraticAlgebra.re hz
    have h2 := congrArg QuadraticAlgebra.im hz
    change p*p + (-c)*q*q = -1 at h1
    change p*q + q*p + (-b)*q*q = 0 at h2
    have h3 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg q)
    nlinarith [sq_nonneg (2*p-b*q), congrArg (fun x : ℝ => b*x) h2]
  · intro h
    refine ⟨⟨(b+√(b^2-4*c))/2,1⟩, ⟨(b-√(b^2-4*c))/2,1⟩, ?_, ?_, ?_⟩
    · exact fun e => one_ne_zero (α := ℝ) (congrArg QuadraticAlgebra.im e)
    · exact fun e => one_ne_zero (α := ℝ) (congrArg QuadraticAlgebra.im e)
    · apply QuadraticAlgebra.ext
      · simp
        nlinarith [Real.sq_sqrt (sub_pos.mpr h).le]
      · simp
        ring
  · intro h
    refine ⟨fun e => one_ne_zero (α := ℝ) (congrArg QuadraticAlgebra.im e), ?_⟩
    rw [sq]
    apply QuadraticAlgebra.ext <;> simp
    nlinarith

end
end Arche.Lessons.Astra.ClaimsDevFldEmbeddingsSplittingUniqueNoPreferredRoot1.Friend
