import Arche.Lessons.Astra.AnaSpreadHeatWave1.Shared

namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Peak
open Shared Real Filter Topology Set

lemma peak (M : ℝ) {t : ℝ} (ht : 0 < t) :
    IsGreatest (range (fun x => |M * K t x|)) (|M| / √(4*π*t)) := by
  constructor
  · refine ⟨0, ?_⟩
    simp [K, abs_of_nonneg (sqrt_nonneg _), div_eq_mul_inv]
  · rintro _ ⟨x,rfl⟩
    dsimp only
    rw [abs_mul, abs_of_pos (show 0 < K t x by unfold K; positivity), K, ← mul_assoc,← div_eq_mul_one_div]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

lemma rate {t : ℝ} (ht : 0 < t) (M A : ℝ) :
    1/(t*√(8*π*exp 1)) * A / (|M| / √(4*π*t)) =
      1/(|M| * √(2*exp 1*t)) * A := by
  have e : √(4*π*t) * √(2*exp 1*t) = t * √(8*π*exp 1) := by
    rw [← Real.sqrt_mul (by positivity), show 4*π*t*(2*exp 1*t) = t^2*(8*π*exp 1) by ring,
      Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le]
  rw [← e]
  by_cases hm : M = 0
  · simp [hm]
  field_simp

lemma decay (M A : ℝ) :
    Tendsto (fun t : ℝ => 1/(|M| * √(2*exp 1*t)) * A) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (A / (|M| * √(2*exp 1))) / √t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*exp 1)]
  ring

end Arche.Lessons.Astra.AnaSpreadHeatWave1.Peak
