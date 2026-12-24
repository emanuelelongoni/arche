import Mathlib

namespace Arche.Lessons.HilbertSpaces.LaxMilgram
open InnerProductSpace
open scoped RealInnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- ana.hilbert.lax-milgram.proof. Represent both data by Riesz and iterate the residual. -/
theorem solve (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (f : H →L[ℝ] ℝ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bound : ∀ x y, |a x y| ≤ C * ‖x‖ * ‖y‖)
    (coercive : ∀ x, c * ‖x‖ ^ 2 ≤ a x x) :
    ∃ u, (∀ y, a u y = f y) ∧ (∀ z, (∀ y, a z y = f y) → z = u) ∧
      ‖u‖ ≤ 1 / c * ‖f‖ := by
  let B := a.mkContinuous₂ C (by simpa only [Real.norm_eq_abs] using bound)
  let R := toDual ℝ H
  let v := R.symm f
  let A := fun x => R.symm (B x)
  have rep (x y : H) : ⟪A x, y⟫ = a x y := by
    change R (R.symm (B x)) y = _
    rw [R.apply_symm_apply]
    rfl
  have sub (x y : H) : A (x-y) = A x - A y := by simp [A]
  have estimate (x : H) : ‖A x‖ ≤ C * ‖x‖ := by
    rw [show ‖A x‖ = ‖B x‖ from R.symm.norm_map _]
    exact (B x).opNorm_le_bound (by positivity) (fun y => bound x y)
  let ρ := c / C^2
  have hr : 0 < ρ := by unfold ρ; positivity
  let Φ := fun x => x + ρ • (v - A x)
  have fixed (x : H) : Function.IsFixedPt Φ x ↔ ∀ y, a x y = f y := by
    have eq : Function.IsFixedPt Φ x ↔ v = A x := by
      simp [Function.IsFixedPt, Φ, hr.ne', sub_eq_zero]
    rw [eq]
    constructor
    · intro h y
      rw [← rep]
      change R (A x) y = f y
      rw [← h]
      simp [v]
    · intro h
      apply R.injective
      ext y
      simp only [v, A, R.apply_symm_apply]
      exact (h y).symm
  have shrink (x : H) :
      ‖x - ρ • A x‖ ^ 2 ≤ (1 - c^2/C^2) * ‖x‖^2 := by
    rw [norm_sub_sq_real, real_inner_comm, real_inner_smul_left, rep,
        norm_smul, Real.norm_of_nonneg hr.le]
    calc
      _ ≤ ‖x‖^2 - 2 * (ρ * (c * ‖x‖^2)) + (ρ * (C * ‖x‖))^2 := by
        gcongr
        · exact coercive x
        · exact estimate x
      _ = _ := by unfold ρ; field_simp; ring
  -- In the zero space the factor may be negative. Real.sqrt then gives zero.
  let q : ℝ≥0 := ⟨Real.sqrt (1-c^2/C^2), Real.sqrt_nonneg _⟩
  have contr : ContractingWith q Φ := by
    constructor
    · change Real.sqrt _ < (1 : ℝ)
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
      have : 0 < c^2/C^2 := by positivity
      linarith
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [dist_eq_norm, dist_eq_norm, show Φ x - Φ y = x-y - ρ • A (x-y) by
        unfold Φ; rw [sub]; simp only [smul_sub]; abel]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact (shrink _).trans (mul_le_mul_of_nonneg_right (show 1-c^2/C^2 ≤ (q : ℝ)^2 by
        by_cases e : 0 ≤ 1-c^2/C^2
        · exact (Real.sq_sqrt e).ge
        · exact (le_of_not_ge e).trans (sq_nonneg _)) (sq_nonneg _))
  let u := ContractingWith.fixedPoint Φ contr
  have hu := (fixed u).mp contr.fixedPoint_isFixedPt
  refine ⟨u, hu, fun z hz => contr.fixedPoint_unique ((fixed z).mpr hz), ?_⟩
  have h := coercive u
  rw [hu] at h
  have b := h.trans ((le_abs_self _).trans (f.le_opNorm u))
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact norm_nonneg _
  · apply le_of_mul_le_mul_right _ h0
    nlinarith
end Arche.Lessons.HilbertSpaces.LaxMilgram
