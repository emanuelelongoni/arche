import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Projection
import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Totals

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Growth
noncomputable section

open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1 Bounds Mix Projection Totals
open Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Shared
open Finset

def result (m : ℕ) := (m:ℝ) / (Q * (scale:ℝ))

lemma mean_mix (f : ℕ → ℕ) {m : ℕ}
    (h : (Moments.nodes.map (fun p => p.2 * f p.1)).sum = m) :
    mix (fun r => value (f r)) = result m := by
  rw [mix,result,← h,← List.sum_toFinset _ nodup,Nat.cast_sum,sum_div]
  exact sum_congr (show data = _ from rfl) fun p _ => by
    rw [Nat.cast_mul,param,value]; ring

set_option maxHeartbeats 600000 in
lemma both {n M W : ℕ} (h : Total n M W) (hn : n ≤ 10000) :
    |mean n met - result M| ≤ 0.00081 ∧ |mean n reward - result W| ≤ 0.00081 := by
  simp only [Total,sums,List.map_map,Function.comp_def] at h
  obtain ⟨z,m,w⟩ := h
  rw [← List.sum_toFinset _ nodup] at z
  have E (p : ℕ × ℕ) (hp : p ∈ data) :
      |value (sample p.1 n).2.1 - amount (param p.1) 0 (n+1) side| ≤ 0.0004 ∧
      |value (sample p.1 n).2.2 - amount (param p.1) 0 (n+1) tooth| ≤ 0.0004 := by
    have top : (sample p.1 n).1 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z p hp
    have eq : sample p.1 n = (0,(sample p.1 n).2.1,(sample p.1 n).2.2) := by
      exact Prod.ext top rfl
    exact Bounds.read (l := 600) (r := p.1) (j := 0) (n := n+1)
      (d := side) (e := tooth) (low hp) (by decide) (by omega) le_rfl
      (fun i => by unfold side; split <;> omega)
      (fun i => by unfold tooth; split <;> omega) eq
  rw [← mean_mix (fun r => (sample r n).2.1) m,
      ← mean_mix (fun r => (sample r n).2.2) w]
  exact ⟨approximate n hn met side (fun i => by unfold side; split <;> omega)
    fold_met _ (fun p hp => (E p hp).1),
    approximate n hn reward tooth (fun i => by unfold tooth; split <;> omega)
    fold_reward _ (fun p hp => (E p hp).2)⟩

/-- Independent choices at every step. The initial meeting is included.
The strict half-cent bounds avoid any convention about ties. -/
def rounded (n : ℕ) (m w : ℝ) :=
  |mean n met - m| < 0.005 ∧ |mean n reward - w| < 0.005

lemma contributes {x y : ℝ} {M : ℕ} (a : |x - result M| ≤ 0.00081)
    (b : |result M - y| < 0.00419) : |x-y| < 0.005 :=
  (abs_sub_le x (result M) y).trans_lt ((add_lt_add_of_le_of_lt a b).trans_eq (by norm_num))

lemma via_table {n M W : ℕ} {m w : ℝ} (t : Total n M W) (hn : n ≤ 10000)
    (a : |result M - m| < 0.00419) (b : |result W - w| < 0.00419) : rounded n m w :=
  let H := both t hn
  ⟨contributes H.1 a, contributes H.2 b⟩

theorem certificate :
    rounded 10 2.05 1.94 ∧ rounded 100 3.34 2.66 ∧
    rounded 1000 5.39 3.19 ∧ rounded 10000 8.88 3.55 := by
  refine ⟨?_,?_,?_,?_⟩
  · refine via_table t10 (by decide) ?_ ?_ <;> norm_num [result,Q,scale,abs_lt]
  · refine via_table t100 (by decide) ?_ ?_ <;> norm_num [result,Q,scale,abs_lt]
  · refine via_table t1000 (by decide) ?_ ?_ <;> norm_num [result,Q,scale,abs_lt]
  · refine via_table t10000 (by decide) ?_ ?_ <;> norm_num [result,Q,scale,abs_lt]

end
end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Growth
