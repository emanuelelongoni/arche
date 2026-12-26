import Arche.Lessons.Next.C4Numeric.Nearby

namespace Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault2.Residual
open Arche.Lessons.Next.C4Numeric.Nearby Matrix
open scoped Matrix.Norms.L2Operator

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem what_follows :
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (_ : IsUnit A)
      (b x y : EuclideanSpace ℝ (Fin n)), b ≠ 0 → act A x = b →
      ‖b - act A y‖ = ‖b‖ / 1000000 →
      (∃ e, act A y = b + e ∧ ‖e‖ = ‖b‖ / 1000000) ∧
      (‖A‖ * ‖A⁻¹‖ ≤ 100 → ‖y - x‖ ≤ ‖x‖ / 10000)) ∧
    (∀ K : ℝ, 1 < K → ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x y z : V),
      IsUnit A ∧ b ≠ 0 ∧ act A x = b ∧ 1 < ‖A‖ * ‖A⁻¹‖ ∧
      ‖b - act A y‖ = ‖b‖ / 1000000 ∧ ‖y - x‖ = K * (‖x‖ / 1000000) ∧
      ‖x‖ / 1000000 < ‖y - x‖ ∧
      ‖b - act A z‖ = ‖b‖ / 1000000 ∧ ‖z - x‖ = ‖x‖ / 1000000) := by
  constructor
  · intro n A hA b x y _ hx hr
    refine ⟨⟨act A y - b, by abel, (norm_sub_rev ..).trans hr⟩, ?_⟩
    intro hc
    have he : ‖act A (y - x)‖ = ‖b‖ / 1000000 := by
      rw [act_sub_right, hx, norm_sub_rev, hr]
    calc
      _ = ‖act A⁻¹ (act A (y-x))‖ := by rw [inv_act hA]
      _ ≤ ‖A⁻¹‖ * ‖act A (y-x)‖ := act_le _ _
      _ = ‖A⁻¹‖ * (‖act A x‖ / 1000000) := by rw [he, hx]
      _ ≤ ‖A⁻¹‖ * ((‖A‖ * ‖x‖) / 1000000) := by gcongr; exact act_le _ _
      _ = ‖A‖ * ‖A⁻¹‖ * ‖x‖ / 1000000 := by ring
      _ ≤ 100 * ‖x‖ / 1000000 := by gcongr
      _ = _ := by ring
  · intro K hK
    have hk : 0 < K := by linarith
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![K,0;0,1]
    let u : V := !₂[1,0]
    let v : V := !₂[0,1]
    have hA : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simp [A, Matrix.det_fin_two, hk.ne']
    have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have au : act A u = K • u := by
      ext i; fin_cases i <;> simp [act_apply, A, u, Fin.sum_univ_two]
    have av : act A v = v := by
      ext i; fin_cases i <;> simp [act_apply, A, v, Fin.sum_univ_two]
    have nb : ‖act A u‖ = K := by rw [au, norm_smul, Real.norm_eq_abs, abs_of_pos hk, hu, mul_one]
    have ai : act A⁻¹ v = v := by simpa only [av] using inv_act hA v
    have h₁ := act_le A u
    have h₂ := act_le A⁻¹ v
    rw [nb, hu, mul_one] at h₁
    rw [ai, hv, mul_one] at h₂
    have hcond : 1 < ‖A‖ * ‖A⁻¹‖ := by nlinarith
    have residual (t : ℝ) (ht : 0 < t) (w : V) :
        ‖act A u - act A (u + t • w)‖ = t * ‖act A w‖ := by
      rw [norm_sub_rev, ← act_sub_right, add_sub_cancel_left]
      change ‖toEuclideanLin A (t • w)‖ = _
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      rfl
    refine ⟨A, act A u, u, u + (K/1000000) • v, u + ((1:ℝ)/1000000) • u, hA,
      norm_pos_iff.mp (nb.symm ▸ hk), rfl, hcond, ?_, ?_, ?_, ?_, ?_⟩
    · rw [residual _ (by positivity), av, hv, nb, mul_one]
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu, hv]
      ring
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu, hv]
      linarith
    · rw [residual _ (by positivity)]; ring
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      ring

end Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault2.Residual
