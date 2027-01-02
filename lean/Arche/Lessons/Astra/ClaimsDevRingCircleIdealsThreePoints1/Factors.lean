import Arche.Drills.Items.OddNumber

namespace Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints1.Factors

open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Degree
open Arche.Lessons.Next.N1Circle.Gcd Arche.Drills.Items.ThreeWays
open Arche.Drills.Items.OddNumber
open scoped Real

theorem m1 :
    IsRing ∧
    let f := sin 1 * cos 1
    let g := sin 1 * (cos 1 + sin 1 - 1)
    (∀ z : Trig, (∃ x y : Trig, x * f + y * g = z) ↔
      fn z 0 = 0 ∧ fn z (π / 2) = 0 ∧ fn z π = 0) ∧
    sin 1 * (1 - sin 1) = f - g := by
  refine ⟨isRing, ?_, by ring⟩
  intro z
  rw [← Ideal.mem_span_pair, span_pair (mul_ne_zero sin_ne cos_ne)
      (mul_ne_zero sin_ne (ne_of_deg deg_chord)), example_common]
  by_cases hz : z = 0
  · simp [hz]
  have hI : Complex.I ≠ -1 := fun e => by
    have := congrArg Complex.re e
    norm_num at this
  have hd : ({1, Complex.I, -1} : Multiset ℂ).Nodup := by
    simp [one_ne_I, hI]
    norm_num
  have atPt (t : ℝ) : pt t ∈ zeros z ↔ fn z t = 0 := by
    rw [mem_zeros hz (pt_ne t), ← Complex.ofReal_eq_zero, fn_apply]
    rfl
  rw [Ideals.mem_I_iff_le (by simp [Complex.I_ne_zero.symm]) hz, Multiset.le_iff_subset hd,
    ← atPt, ← atPt, ← atPt, pt_zero, pt_half, pt_pi]
  simp

private theorem pair {q : Trig} (hq : deg q = 1) {a b : ℝ}
    (ha : a ∈ Set.Ico 0 (2 * π)) (hb : b ∈ Set.Ico 0 (2 * π)) (hab : a ≠ b)
    (h₁ : fn q a = 0) (h₂ : fn q b = 0) : RealZeros q {a, b} := by
  have h (t : ℝ) (ht : fn q t = 0) : ev (pt t) (pt_ne t) q = 0 := by
    change val t q = 0
    rw [← fn_apply, ht, Complex.ofReal_zero]
  have hz := zeros_of hq (fun e => hab (pt_inj ha hb e)) (pt_ne a) (pt_ne b) (h a h₁) (h b h₂)
  rw [realZeros_iff (ne_of_deg hq), hz]
  · simp [circ, norm_pt]
  · simp
    exact ⟨ha, hb⟩

theorem m4 :
    IsRing ∧
    (∀ t : ℝ,
      Real.sin t * Real.cos t =
        1 / 2 * (Real.cos t + Real.sin t - 1) * (Real.cos t + Real.sin t + 1) ∧
      Real.sin t * Real.cos t =
        -(1 / 2) * (Real.cos t - Real.sin t - 1) * (Real.cos t - Real.sin t + 1)) ∧
    RealZeros (sin 1) {0, π} ∧ RealZeros (cos 1) {π / 2, 3 * π / 2} ∧
    RealZeros (cos 1 + sin 1 - 1) {0, π / 2} ∧
    RealZeros (cos 1 + sin 1 + 1) {π, 3 * π / 2} ∧
    RealZeros (cos 1 - sin 1 - 1) {0, 3 * π / 2} ∧
    RealZeros (cos 1 - sin 1 + 1) {π / 2, π} := by
  have dm : deg (cos 1 - sin 1 - 1 : Trig) = 1 := by
    rw [show cos 1 - sin 1 - 1 = line (-1) 1 (-1) by simp [line]; ring]
    exact deg_line (Or.inl one_ne_zero)
  have dp : deg (cos 1 - sin 1 + 1 : Trig) = 1 := by
    rw [show cos 1 - sin 1 + 1 = 1 + cos 1 - sin 1 by ring]
    exact deg_third
  have hp := Real.pi_pos
  refine ⟨isRing, ?_, pair deg_sin_one mem_zero mem_pi (by linarith) ?_ ?_,
    pair deg_cos_one mem_half mem_three (by linarith) ?_ ?_,
    pair deg_chord mem_zero mem_half (by linarith) ?_ ?_,
    pair (double_angle.2.2.1 3).1 mem_pi mem_three (by linarith) ?_ ?_,
    pair dm mem_zero mem_three (by linarith) ?_ ?_,
    pair dp mem_half mem_pi (by linarith) ?_ ?_⟩
  · intro t
    constructor
    · linear_combination -(1 / 2) * Real.sin_sq_add_cos_sq t
    · linear_combination (1 / 2) * Real.sin_sq_add_cos_sq t
  all_goals
    norm_num [six, fn_sin_one, fn_cos_one, show 3 * π / 2 = 3 * (π / 2) by ring,
      sin_three, cos_three]

end Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints1.Factors
