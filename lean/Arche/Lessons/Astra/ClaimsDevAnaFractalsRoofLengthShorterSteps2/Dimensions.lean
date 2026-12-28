import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Lower
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Length

/-! The lower and upper box dimensions use arbitrary diameters tending to zero. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Dimensions

open Set Metric Filter Topology
open scoped ENNReal NNReal
open Arche.Lessons.Fractals.Box
open Shared Slopes Upper

def Dimension (r d : ℝ) :=
  lowerBox (graph (roof r)) = (d : EReal) ∧ upperBox (graph (roof r)) = (d : EReal)

lemma exact_dim {r d : ℝ} (l : (d : EReal) ≤ lowerBox (graph (roof r)))
    (u : upperBox (graph (roof r)) ≤ (d : EReal)) : Dimension r d :=
  ⟨le_antisymm ((lower_le_upper _).trans u) l, le_antisymm u (l.trans (lower_le_upper _))⟩

lemma rough {r : ℝ} (h : 1/2 ≤ r) (h1 : r < 1) : Dimension r (2 + Real.logb 2 r) := by
  apply exact_dim (Lower.lower h h1)
  have hp : 0 < r := by linarith
  have neg := Real.logb_neg (by norm_num : (1:ℝ) < 2) hp h1
  have small : (2:ℝ)^(-Real.logb 2 r) * r ≤ 1 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp,
      inv_mul_cancel₀ hp.ne']
  simpa only [sub_neg_eq_add] using upper hp h1 (neg_pos.mpr neg)
    (show -Real.logb 2 r ≤ 1 by linarith [Lower.logBound h]) small

lemma smooth {r : ℝ} (h : 0 < r) (h1 : r < 1/2) : Dimension r 1 := by
  have low := unit_lower (Shared.continuous h.le (show r < 1 by linarith))
  have hi := upper h (show r < 1 by linarith) zero_lt_one le_rfl
    (by rw [Real.rpow_one]; linarith)
  apply exact_dim
  · simpa using low
  · norm_num at hi ⊢
    exact hi

lemma log_two : Real.logb 2 2 = 1 := by
  rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']

lemma half : Dimension (1/2) 1 := by
  have h := rough (r := 1/2) le_rfl (by norm_num)
  rw [show Real.logb 2 (1/2) = -1 by rw [one_div, Real.logb_inv, log_two]] at h
  norm_num at h
  exact h

lemma root : Dimension (1/Real.sqrt 2) (3/2) := by
  have h := rough Length.sqrt_two.1 Length.sqrt_two.2
  have e : Real.logb 2 (1/Real.sqrt 2) = -(1/2) := by
    rw [one_div, Real.logb_inv, Real.sqrt_eq_rpow, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [e, show (2:ℝ) + -(1/2) = 3/2 by norm_num] at h
  exact h

theorem three_dimensions :
    Dimension (1/Real.sqrt 2) (3/2) ∧ Dimension (1/2) 1 ∧ Dimension (1/4) 1 ∧
    Bound (1/4) 2 ∧ 2 + Real.logb 2 (1/4) = 0 ∧
    (∀ r : ℝ, 1/2 ≤ r → r < 1 → Dimension r (2 + Real.logb 2 r)) ∧
    (∀ r : ℝ, 0 < r → r < 1/2 → Dimension r 1) ∧
    (∀ (f : ℝ → ℝ), Continuous f → 1 ≤ lowerBox (graph f)) := by
  refine ⟨root, half, smooth (by norm_num) (by norm_num), ?_, ?_,
    fun _ => rough, fun _ => smooth, fun _ => unit_lower⟩
  · have h := lipschitz (r := 1/4) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · rw [one_div, Real.logb_inv, show (4:ℝ) = 2^2 by norm_num, Real.logb_pow, log_two]
    norm_num

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Dimensions
