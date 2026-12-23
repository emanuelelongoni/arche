import Mathlib

/-! Lemmas for the two Hardy inequalities. -/

namespace Arche.Lessons.InequalitiesTwo.SharedA
open Real Filter Topology

variable {p q : ℝ}

/-- The relations between the exponents. -/
lemma exponents (hp : 1 < p) (hq : q = p/(p-1)) :
    1 < q ∧ 1/p + 1/q = 1 ∧ p/q = p-1 ∧ (p-1)/q - p = -1 - 1/q := by
  have h : 0 < p - 1 := by linarith
  have p0 : p ≠ 0 := by linarith
  have h' := h.ne'
  refine ⟨by rw [hq, one_lt_div h]; linarith, ?_, ?_, ?_⟩ <;> rw [hq] <;> field_simp <;> ring

/-- The two limits at the end of `ana.inequalities-two.hardy.proof` and
`ana.inequalities-two.hardy-series.proof`: `L` is the logarithm or the harmonic sum. -/
lemma two_limits {α : Type*} {l : Filter α} [l.NeBot] {L : α → ℝ} (hL : Tendsto L l atTop)
    {C : ℝ} (hp : 1 < p) (hq : q = p/(p-1)) (M : ℕ → ℝ)
    (b : ∀ K : ℕ, 1 < K → ∀ᶠ R in l, q^p * (1 - (K:ℝ)^(-(1/q)))^p * (L R - M K) ≤ C * L R) :
    (p/(p-1))^p ≤ C := by
  have k : 0 < 1/q := one_div_pos.mpr (by linarith [(exponents hp hq).1])
  have one (K : ℕ) (hK : 1 < K) : q^p * (1 - (K:ℝ)^(-(1/q)))^p ≤ C := by
    have t : Tendsto (fun R => q^p * (1 - (K:ℝ)^(-(1/q)))^p * (1 - M K / L R)) l
        (𝓝 (q^p * (1 - (K:ℝ)^(-(1/q)))^p * (1 - 0))) :=
      (tendsto_const_nhds.sub (hL.const_div_atTop (M K))).const_mul _
    rw [sub_zero, mul_one] at t
    refine le_of_tendsto t ?_
    filter_upwards [b K hK, hL.eventually_gt_atTop 0] with R e pos
    rw [← mul_le_mul_iff_left₀ pos]
    refine le_trans (le_of_eq ?_) e
    field_simp
  have t : Tendsto (fun K : ℕ => q^p * (1 - (K:ℝ)^(-(1/q)))^p) atTop (𝓝 (q^p * (1 - 0)^p)) :=
    ((tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop k).comp tendsto_natCast_atTop_atTop)).rpow_const
      (Or.inl (by norm_num))).const_mul _
  rw [sub_zero, one_rpow, mul_one, hq] at t
  rw [hq] at one
  exact le_of_tendsto t ((eventually_gt_atTop 1).mono one)

end Arche.Lessons.InequalitiesTwo.SharedA
