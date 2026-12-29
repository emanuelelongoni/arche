import Mathlib

/-! The first arch integral, the proposed peak and the mesh for the right endpoint sums. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Shared

open Set Metric Filter Topology
open scoped unitInterval
open Real Function MeasureTheory
open scoped Classical
set_option maxHeartbeats 650000


def S : ℝ := ∫ u in (0:ℝ)..π, sinc u
def peak (n : ℕ) : ℝ := 1/(2*((n:ℝ)+1))
def mesh (n : ℕ) : ℝ := π/((n:ℝ)+1)
def freq (n : ℕ) : ℝ := 2*(n:ℝ)+1

lemma freq_ge {n : ℕ} (h : 1 ≤ n) : 3 ≤ freq n := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast h
  unfold freq
  linarith
lemma freq_pos (n) : 0 < freq n := by unfold freq; positivity
lemma peak_pos (n) : 0 < peak n := by unfold peak; positivity
lemma peak_le (n) : peak n ≤ 1/2 := by
  unfold peak
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) n]
lemma mesh_pos (n) : 0 < mesh n := by unfold mesh; positivity
lemma last (n : ℕ) : (n+1 : ℝ) * mesh n = π := by
  rw [mesh,mul_div_cancel₀ _ (by positivity)]

end Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Shared
