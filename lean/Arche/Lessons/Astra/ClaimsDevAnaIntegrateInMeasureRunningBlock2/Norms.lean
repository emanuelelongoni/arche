import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Norms

open MeasureTheory Set

noncomputable def lp (s : Set ℝ) (p : ℕ) :=
  (∫ x in Icc (0:ℝ) 1, |s.indicator (fun _ => (64:ℝ)) x|^p) ^ (1 / (p:ℝ))

lemma value {s : Set ℝ} (hs : NullMeasurableSet s volume) (hi : s ⊆ Icc 0 1)
    (hv : volume.real s = 1 / 64) (p : ℕ) (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a)
    (he : (64:ℝ)^p / 64 = a^p) : lp s p = a := by
  have eq : (fun x => |s.indicator (fun _ => (64:ℝ)) x|^p) =
      s.indicator (fun _ => (64:ℝ)^p) := by
    funext x
    by_cases h : x ∈ s <;> simp [Set.indicator,h,hp.ne']
  rw [lp,eq,integral_indicator₀ (hs.mono Measure.restrict_le_self),setIntegral_const,Measure.real,Measure.restrict_apply' measurableSet_Icc,
    inter_eq_left.mpr hi,← Measure.real,hv,smul_eq_mul,one_div_mul_eq_div,he,one_div]
  exact Real.pow_rpow_inv_natCast ha hp.ne'

theorem norms {s : Set ℝ} (hs : NullMeasurableSet s volume) (hi : s ⊆ Icc 0 1)
    (hv : volume.real s = 1 / 64) :
    lp s 1 = 1 ∧ lp s 2 = 8 ∧ lp s 3 = 16 ∧ lp s 6 = 32 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply value hs hi hv <;> norm_num

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Norms
