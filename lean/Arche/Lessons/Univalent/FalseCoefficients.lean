import Arche.Lessons.Univalent.Defs

/-! ana.univalent.false-coefficients: small coefficients do not make a function injective. -/

open Set Metric Filter Topology Complex
noncomputable section
namespace Arche.Lessons.Univalent.FalseCoefficients

open Arche.Lessons.Univalent.Defs Arche.Lessons.ComplexAnalysis

variable {f : ℂ → ℂ}

/-- The polynomial of the counterexample. -/
def poly (z : ℂ) : ℂ := z + 2 * z^2

lemma poly_coeff (n : ℕ) : coeff poly n = if n = 1 then 1 else if n = 2 then 2 else 0 := by
  refine coeff_unique (b := fun n => if n = 1 then 1 else if n = 2 then 2 else 0) one_pos
    (fun z _ => ?_) n
  have : HasSum (fun n : ℕ => (if n = 1 then 1 else if n = 2 then 2 else 0) * z^n)
      (∑ n ∈ Finset.range 3, (if n = 1 then 1 else if n = 2 then 2 else 0) * z^n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by
      have h : 3 ≤ n := by simpa using hn
      simp [show n ≠ 1 by omega, show n ≠ 2 by omega]
  simpa [Finset.sum_range_succ, poly] using this

/-- What is true: the condition `∑ n|aₙ| ≤ 1` over `n ≥ 2` is sufficient. -/
lemma sufficient (d : DifferentiableOn ℂ f D) (f1 : deriv f 0 = 1)
    (sm : Summable fun n : ℕ => ((n+2 : ℕ):ℝ) * ‖coeff f (n+2)‖)
    (le : ∑' n : ℕ, ((n+2 : ℕ):ℝ) * ‖coeff f (n+2)‖ ≤ 1) : InjOn f D := by
  intro z hz w hw e
  by_contra ne
  have dp : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  obtain ⟨s, h1, s1⟩ := exists_between (max_lt (mem_D.mp hz) (mem_D.mp hw))
  have zs := (le_max_left _ _).trans h1.le
  have ws := (le_max_right _ _).trans h1.le
  have s0 : 0 < s := (norm_nonneg z).trans_lt ((le_max_left _ _).trans_lt h1)
  -- `z - w` is minus the sum of the other terms
  have H := (hasSum_nat_add_iff' 2).mpr ((hasSum d hz).sub (hasSum d hw))
  have v : f z - f w - ∑ i ∈ Finset.range 2, (coeff f i * z^i - coeff f i * w^i) = -(z - w) := by
    rw [e]; simp [Finset.sum_range_succ, Defs.coeff_one, f1]
  rw [v] at H
  have term (n : ℕ) : ‖coeff f (n+2) * z^(n+2) - coeff f (n+2) * w^(n+2)‖ ≤
      s * ‖z - w‖ * (((n+2 : ℕ):ℝ) * ‖coeff f (n+2)‖) := by
    have b := PowerSeries.firstBound s0 zs ws (n+2)
    have b' : ‖PowerSeries.Q z w (n+2)‖ ≤ ((n+2 : ℕ):ℝ) * s := by
      have : ((n+2 : ℕ):ℝ) * s^(n+2) = ((n+2 : ℕ):ℝ) * s^(n+1) * s := by ring
      rw [this] at b
      refine (le_of_mul_le_mul_right b s0).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_of_le_one s0.le s1.le (by omega)
    have g : PowerSeries.Q z w (n+2) * (z - w) = z^(n+2) - w^(n+2) := geom_sum₂_mul z w (n+2)
    rw [← mul_sub, ← g, norm_mul, norm_mul]
    calc _ ≤ ‖coeff f (n+2)‖ * (((n+2 : ℕ):ℝ) * s * ‖z - w‖) := by gcongr
      _ = _ := by ring
  have B := tsum_of_norm_bounded (sm.mul_left (s * ‖z - w‖)).hasSum term
  rw [H.tsum_eq, norm_neg, tsum_mul_left] at B
  have : s * ‖z - w‖ * ∑' n : ℕ, ((n+2 : ℕ):ℝ) * ‖coeff f (n+2)‖ ≤ s * ‖z - w‖ :=
    mul_le_of_le_one_right (by positivity) le
  nlinarith

/-- ana.univalent.false-coefficients.witness. The claim is false for `z + 2z²`, which has the
zeros `0` and `-1/2`; it also has the critical point `-1/4`, around which it is `-1/8 + 2h²`.
The last part is the sufficient condition of the text. -/
theorem falseCoefficients :
    (¬ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f D → f 0 = 0 → deriv f 0 = 1 →
      (∀ n ≥ 2, ‖coeff f n‖ ≤ n) → InjOn f D) ∧
    (DifferentiableOn ℂ poly D ∧ poly 0 = 0 ∧ deriv poly 0 = 1 ∧ coeff poly 2 = 2 ∧
      (∀ n ≥ 3, coeff poly n = 0) ∧ -(1/2) ∈ D ∧ poly (-(1/2)) = 0 ∧
      -(1/4) ∈ D ∧ deriv poly (-(1/4)) = 0 ∧ ∀ h, poly (-(1/4) + h) = -(1/8) + 2 * h^2) ∧
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f D → f 0 = 0 → deriv f 0 = 1 →
      (Summable fun n : ℕ => ((n+2 : ℕ):ℝ) * ‖coeff f (n+2)‖) →
      ∑' n : ℕ, ((n+2 : ℕ):ℝ) * ‖coeff f (n+2)‖ ≤ 1 → InjOn f D) := by
  have dv (z : ℂ) : HasDerivAt poly (1 + 4 * z) z := by
    have := (hasDerivAt_id' z).fun_add (((hasDerivAt_id' z).fun_pow 2).const_mul 2)
    have e : 1 + 2 * (((2:ℕ):ℂ) * z^(2-1) * 1) = 1 + 4 * z := by norm_num; ring
    rw [e] at this
    exact this
  have diff : DifferentiableOn ℂ poly D := fun z _ =>
    (dv z).differentiableAt.differentiableWithinAt
  have p0 : poly 0 = 0 := by simp [poly]
  have p1 : deriv poly 0 = 1 := by rw [(dv 0).deriv]; simp
  have half : -(1/2) ∈ D := by rw [mem_D]; norm_num
  have pH : poly (-(1/2)) = 0 := by simp only [poly]; norm_num
  have p3 (n : ℕ) (hn : n ≥ 3) : coeff poly n = 0 := by
    rw [poly_coeff]; simp [show n ≠ 1 by omega, show n ≠ 2 by omega]
  have p2 : coeff poly 2 = 2 := by rw [poly_coeff]; simp
  refine ⟨fun claim => ?_, ⟨diff, p0, p1, p2, p3, half, pH, by rw [mem_D]; norm_num,
    by rw [(dv _).deriv]; norm_num, fun h => by simp only [poly]; ring⟩,
    fun f d _ f1 => sufficient d f1⟩
  have := claim poly diff p0 p1 (fun n hn => by
    rcases eq_or_lt_of_le hn with rfl | lt
    · rw [p2]; simp
    · rw [p3 n lt]; simp) half zero_mem (pH.trans p0.symm)
  norm_num at this

end Arche.Lessons.Univalent.FalseCoefficients
