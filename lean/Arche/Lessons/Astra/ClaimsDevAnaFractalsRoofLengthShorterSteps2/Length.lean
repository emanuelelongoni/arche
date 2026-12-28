import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Ridge
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Slopes

/-! Graph length on [0,1] via the Euclidean lengths of all inscribed
polygons, with strictly increasing abscissae and both endpoints present. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Length

open Filter Topology Finset
open Shared Averages Slopes Ridge

def distance (r x y : ℝ) :=
  Real.sqrt ((y-x)^2 + (roof r y - roof r x)^2)

def polygon (r : ℝ) (k : ℕ) (p : ℕ → ℝ) :=
  ∑ j ∈ range k, distance r (p j) (p (j+1))

def BoundedBy (r b : ℝ) :=
  ∀ (k : ℕ) (p : ℕ → ℝ), p 0 = 0 → p k = 1 →
    (∀ i < k, p i < p (i+1)) → polygon r k p ≤ b

def FiniteLength (r : ℝ) := ∃ b, BoundedBy r b

variable {r c : ℝ}

lemma finite_bound (h : Bound r c) : BoundedBy r (Real.sqrt (1+c^2)) := by
  intro k p zero_p one_p inc
  calc
    polygon r k p ≤ ∑ j ∈ range k, Real.sqrt (1+c^2) * (p (j+1) - p j) := by
      apply sum_le_sum
      intro i hi
      have pos := sub_pos.mpr (inc i (mem_range.mp hi))
      have le := h (p (i+1)) (p i)
      rw [abs_of_pos pos] at le
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have upper := sq_le_sq' (abs_le.mp le).1 (abs_le.mp le).2
      linarith
    _ = _ := by rw [← mul_sum, sum_range_sub, zero_p, one_p, sub_zero, mul_one]

lemma beyond (hr : 1/2 ≤ r) (h1 : r < 1) (b : ℝ) :
    ∃ n : ℕ, b < polygon r (2^n) (node n) := by
  obtain ⟨n, hn⟩ := ((grows hr h1).eventually (eventually_gt_atTop b)).exists
  rw [← variation] at hn
  refine ⟨n, hn.trans_le (sum_le_sum fun i _ => ?_)⟩
  rw [distance, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

lemma infinite (hr : 1/2 ≤ r) (h1 : r < 1) : ¬FiniteLength r := by
  rintro ⟨b, hb⟩
  obtain ⟨n, hn⟩ := beyond hr h1 b
  exact hn.not_ge (hb _ _ (by simp [node]) (by simp [node]) fun i _ => node_lt n i)

lemma sqrt_two : 1/2 ≤ 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 1 := by
  have a : 1 < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
  have b : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  constructor
  · exact one_div_le_one_div_of_le (by positivity) b
  · rw [div_lt_iff₀ (by positivity), one_mul]; exact a

theorem which_have_a_length :
    FiniteLength (1/3) ∧ ¬FiniteLength (1/2) ∧ ¬FiniteLength (1/Real.sqrt 2) ∧
    FiniteLength (4/9) ∧
    Bound (1/3) 3 ∧ Bound (4/9) 9 ∧
    HasSum (fun n : ℕ => (2 * (1/3:ℝ))^n) 3 ∧
    HasSum (fun n : ℕ => (2 * (4/9:ℝ))^n) 9 ∧
    (∀ r : ℝ, 1/2 ≤ r → r < 1 → ∀ n j : ℕ,
      1 ≤ (2*r)^n ∧
      Shared.slope r (n+1) (2*j) = Shared.slope r n j + (2*r)^n ∧
      Shared.slope r (n+1) (2*j+1) = Shared.slope r n j - (2*r)^n) := by
  have a := lipschitz (r := 1/3) (by norm_num) (by norm_num)
  have b := lipschitz (r := 4/9) (by norm_num) (by norm_num)
  norm_num at a b
  refine ⟨⟨_, finite_bound a⟩, infinite le_rfl (by norm_num),
    infinite sqrt_two.1 sqrt_two.2, ⟨_, finite_bound b⟩, a, b, ?_, ?_, ?_⟩
  · have g := hasSum_geometric_of_lt_one (r := 2*(1/3)) (by norm_num) (by norm_num)
    rwa [show (1-2*(1/3:ℝ))⁻¹ = 3 by norm_num] at g
  · have g := hasSum_geometric_of_lt_one (r := 2*(4/9)) (by norm_num) (by norm_num)
    rwa [show (1-2*(4/9:ℝ))⁻¹ = 9 by norm_num] at g
  · intro r hr hr' n j
    exact ⟨one_le_pow₀ (by linarith), left (by linarith) hr' n j, right (by linarith) hr' n j⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Length
