import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Additive

open Filter Metric
open scoped Topology

/-- Finite oscillation at any point bounds increments near zero. Dilating each
increment by a sufficiently large integer proves continuity everywhere. -/
private theorem linear_of_finite (f : ℝ → ℝ) (ha : ∀ x y, f (x+y) = f x + f y)
    (a : ℝ) (h : oscillation f a < ⊤) : ∀ x, f x = x * f 1 := by
  let F : ℝ →+ ℝ := {
    toFun := f
    map_zero' := by have := ha 0 0; rw [zero_add] at this; linarith
    map_add' := ha }
  simp only [oscillation, Filter.mem_map, iInf_lt_iff] at h
  obtain ⟨S, hS, hD⟩ := h
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (diam S / ε)
    have hlt := (div_lt_iff₀ hε).mp hn
    have ht : Tendsto (fun y : ℝ => a + n • (y - x)) (𝓝 x) (𝓝 a) := by
      have hw : ContinuousAt (fun y : ℝ => a + n • (y - x)) x := by fun_prop
      simpa only [sub_self, smul_zero, add_zero] using hw.tendsto
    filter_upwards [ht hS] with y hy
    have hy' : F (a + n • (y - x)) ∈ S := hy
    have ha' : F a ∈ S := (show a ∈ f ⁻¹' S from mem_of_mem_nhds hS)
    have hb := dist_le_diam_of_mem' hD.ne hy' ha'
    rw [Real.dist_eq, map_add, add_sub_cancel_left, map_nsmul, map_sub,
      nsmul_eq_mul, abs_mul, Nat.abs_cast] at hb
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left (hb.trans_lt hlt) (Nat.cast_nonneg n)
  intro x
  change F x = x * F 1
  simpa only [smul_eq_mul, mul_one] using map_real_smul F hc x 1

/-- m4. Additivity forces identically infinite oscillation or an ordinary linear map. -/
theorem m4 (f : ℝ → ℝ) (ha : ∀ x y, f (x+y) = f x + f y) :
    (∀ x, oscillation f x = oscillation f 0) ∧
    (oscillation f 0 = 0 ∨ oscillation f 0 = ⊤) ∧
    (oscillation f 0 = 0 → ∀ x, f x = x * f 1) := by
  by_cases h : ∃ a, oscillation f a < ⊤
  · obtain ⟨a, h⟩ := h
    have hl := linear_of_finite f ha a h
    have hc : Continuous f := by
      exact (show Continuous (fun x => x * f 1) from continuous_id.mul continuous_const).congr (fun x => (hl x).symm)
    have hz (x : ℝ) := (hc.continuousAt (x := x)).oscillation_eq_zero
    exact ⟨fun x => (hz x).trans (hz 0).symm, Or.inl (hz 0), fun _ => hl⟩
  · have hinf (x : ℝ) : oscillation f x = ⊤ :=
      Classical.byContradiction fun hn => h ⟨x, lt_top_iff_ne_top.mpr hn⟩
    exact ⟨fun x => (hinf x).trans (hinf 0).symm, Or.inr (hinf 0),
      fun hz => (ENNReal.top_ne_zero ((hinf 0).symm.trans hz)).elim⟩

/-- m7. The nonzero exponential law is positive, so taking logs reduces it to m4. -/
theorem m7 (g : ℝ → ℝ) (hm : ∀ x y, g (x+y) = g x * g y)
    (hc : ∃ a, ContinuousAt g a) (hn : ∃ b, g b ≠ 0) :
    0 < g 1 ∧ ∀ x : ℝ, g x = g 1 ^ x := by
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, hb⟩ := hn
  have hne (x : ℝ) : g x ≠ 0 := by
    intro hx
    apply hb
    calc
      g b = g (x + (b-x)) := by congr 1; ring
      _ = 0 := by rw [hm, hx, zero_mul]
  have hp (x : ℝ) : 0 < g x := by
    have h := hm (x/2) (x/2)
    rw [add_halves] at h
    rw [h, ← sq]
    exact sq_pos_of_ne_zero (hne _)
  have hl : ContinuousAt (fun x => Real.log (g x)) a := ha.log (hne a)
  have hlog := linear_of_finite (fun x => Real.log (g x))
    (fun x y => by rw [hm, Real.log_mul (hne _) (hne _)]) a
    (by rw [hl.oscillation_eq_zero]; exact ENNReal.zero_lt_top)
  refine ⟨hp 1, fun x => Real.log_injOn_pos (hp x) (Real.rpow_pos_of_pos (hp 1) x) ?_⟩
  rw [Real.log_rpow (hp 1)]
  exact hlog x

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Additive
