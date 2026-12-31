import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Moments
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Slopes

/-! The three bounds for total vertical travel at dyadic scales. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Growth
noncomputable section
open Finset Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Moments

variable {m : ℕ} {r : ℝ}

def uniform (m : ℕ) (_ : Toss m) : ℝ := 1/2^m

lemma as_avg (X : Toss m → ℝ) : E (uniform m) X = avg X := by
  rw [E,avg]
  simp only [uniform,← mul_sum]
  ring

lemma prob (m : ℕ) : law (uniform m) := by
  refine ⟨fun _ => by unfold uniform; positivity,?_⟩
  simpa [E] using (as_avg (m := m) (fun _ => 1)).trans (avg_const m 1)

lemma avg_mono {X Y : Toss m → ℝ} (h : ∀ v, X v ≤ Y v) : avg X ≤ avg Y :=
  div_le_div_of_nonneg_right (sum_le_sum (fun v _ => h v)) (by positivity)

lemma signs_lower (c : ℕ → ℝ) (hc : ∀ i, 1 ≤ c i) (m : ℕ) :
    Real.sqrt (m/3) ≤ avg (fun v : Toss m => |total c v|) := by
  by_cases hm : m = 0
  · subst m
    simp [avg,total]
  have h : (m:ℝ) ≤ A c m := by
    calc
      _ = ∑ _i ∈ range m, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun i _ => one_le_pow₀ (hc i))
  have pos := (show 0 < (m:ℝ) by positivity).trans_le h
  refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 3))).trans ?_
  rw [← as_avg]
  refine lower _ (fun v => total c v) (prob m) pos ?_ ?_ <;> rw [as_avg]
  · exact (second_fourth c m).1
  · exact (second_fourth c m).2.le.trans (fourth_le c m)

lemma slopeBound (hr : 0 < r) (v : Toss m) :
    |total (weights r) v| ≤ ∑ i ∈ range m, (2*r)^i := by
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul, abs_sign, one_mul,weights, abs_of_pos (pow_pos (mul_pos two_pos hr) _)]
  rw [Fin.sum_univ_eq_sum_range]

lemma symmetric (x y : ℝ) : |x| ≤ (|x+y|+|x-y|)/2 := by
  have h := abs_add_le (x+y) (x-y)
  rw [show x+y+(x-y) = 2*x by ring, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

theorem growth (hr : 0 < r) (h1 : r < 1) :
    (∀ m, C r m ≤ C r (m+1)) ∧
    (r < 1/2 → ∀ m, C r m ≤ 1/(1-2*r)) ∧
    (1/2 ≤ r → (∀ m : ℕ, Real.sqrt (m/3) ≤ C r m) ∧ Tendsto (C r) atTop atTop) := by
  have e := fun m => (Slopes.slopes hr h1 m).2
  refine ⟨fun m => ?_,fun h m => ?_,fun h => ?_⟩
  · rw [e m,e (m+1),avg_last]
    apply avg_mono
    intro v
    rw [total_last,total_last,plus,minus,one_mul,neg_one_mul,← sub_eq_add_neg]
    exact symmetric _ _
  · rw [e m]
    have k : 2*r < 1 := by linarith
    calc
      _ ≤ avg (fun _ : Toss m => ∑ i ∈ range m, (2*r)^i) := avg_mono (slopeBound hr)
      _ = _ := avg_const m _
      _ ≤ 1/(1-2*r) := by
        simpa [tsum_geometric_of_lt_one (show 0 ≤ 2*r by positivity) k,one_div] using
          (summable_geometric_of_lt_one (show 0 ≤ 2*r by positivity) k).sum_le_tsum
            (range m) (fun _ _ => by positivity)
  · have l (m : ℕ) : Real.sqrt (m/3) ≤ C r m := by
      rw [e m]
      exact signs_lower _ (fun _ => one_le_pow₀ (show 1 ≤ 2*r by linarith)) m
    exact ⟨l,tendsto_atTop_mono l (Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0:ℝ) < 3)))⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Growth

