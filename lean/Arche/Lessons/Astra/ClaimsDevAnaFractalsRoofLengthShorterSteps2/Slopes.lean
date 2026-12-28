import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Shared

/-! All real chords have the geometric bound. The chords starting at 0 approach it. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Slopes

open Filter Topology Finset
open Shared

def Bound (r c : ℝ) := ∀ x y, |roof r x - roof r y| ≤ c * |x-y|

variable {r : ℝ}

lemma lipschitz (h0 : 0 ≤ r) (h1 : r < 1/2) : Bound r (1/(1-2*r)) := by
  intro x y
  have hr : r < 1 := by linarith
  have g := (hasSum_geometric_of_lt_one (show 0 ≤ 2*r by positivity)
    (by linarith)).mul_right |x-y|
  rw [roof, roof, ← (summable h0 hr x).tsum_sub (summable h0 hr y), ← Real.norm_eq_abs]
  have le (k : ℕ) : ‖term r k x - term r k y‖ ≤ (2*r)^k * |x-y| := by
    simpa only [Real.norm_eq_abs] using term_lip h0 k x y
  have sm := g.summable.of_nonneg_of_le (fun k => norm_nonneg _) le
  refine (norm_tsum_le_tsum_norm sm).trans ((sm.tsum_le_tsum le g.summable).trans_eq ?_)
  rw [g.tsum_eq, one_div]

lemma leftmost (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    slope r n 0 = ∑ k ∈ range n, (2*r)^k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    exact left h0 h1 n 0

lemma least (h0 : 0 ≤ r) (h1 : r < 1/2) :
    IsLeast {c | Bound r c} (1/(1-2*r)) ∧
    Tendsto (fun n => slope r n 0) atTop (𝓝 (1/(1-2*r))) := by
  have t : Tendsto (fun n => slope r n 0) atTop (𝓝 (1/(1-2*r))) := by
    simp_rw [leftmost h0 (by linarith), one_div]
    exact (hasSum_geometric_of_lt_one (by positivity) (by linarith)).tendsto_sum_nat
  refine ⟨⟨lipschitz h0 h1, ?_⟩, t⟩
  intro c hc
  apply le_of_tendsto t
  refine Eventually.of_forall fun n => ?_
  have b := hc (node n (0+1)) (node n 0)
  rw [abs_of_pos (sub_pos.mpr (node_lt n 0)), width] at b
  rw [Shared.slope]
  calc
    _ ≤ (2:ℝ)^n * (c * (1 / 2^n)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans b) (by positivity)
    _ = c := by field_simp

theorem steepest_chord :
    IsLeast {c | Bound (1/3) c} 3 ∧
    (∀ n, Shared.slope (1/3) n 0 = ∑ k ∈ range n, (2/3:ℝ)^k) ∧
    Tendsto (fun n => Shared.slope (1/3) n 0) atTop (𝓝 3) ∧
    (∀ k x y, |term (1/3) k x - term (1/3) k y| ≤ (2/3:ℝ)^k * |x-y|) := by
  obtain ⟨l, t⟩ := least (r := 1/3) (by norm_num) (by norm_num)
  norm_num at l t
  refine ⟨l, ?_, t, ?_⟩
  · intro n
    simpa only [show (2:ℝ) * (1/3) = 2/3 by norm_num] using
      leftmost (r := 1/3) (by norm_num) (by norm_num) n
  · intro k x y
    simpa only [show (2:ℝ) * (1/3) = 2/3 by norm_num] using
      term_lip (r := 1/3) (by norm_num) k x y

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Slopes
