import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Slopes

/-! The simple random walk. The binomial sum is obtained by splitting
off the final coin. Only a return to the origin produces extra travel. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Walk
noncomputable section
open Finset Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

def S {m : ℕ} (v : Toss m) := ∑ i, sign (v i)

lemma next_sum {m : ℕ} (b : Coin) (v : Toss m) : S (last m (b,v)) = S v + sign b := by
  simpa [S,total] using total_last (fun _ => 1) b v

lemma distribution (m : ℕ) (g : ℝ → ℝ) :
    (∑ v : Toss m, g (S v)) =
    ∑ i ∈ range (m+1), (m.choose i:ℝ) * g (2*i - (m:ℝ)) := by
  induction m generalizing g with
  | zero => simp [S]
  | succ m ih =>
    rw [← Equiv.sum_comp (last m), Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [next_sum, plus, minus]
    rw [ih (fun x => g (x+1)),ih (fun x => g (x+ -1)), add_comm,
      sum_choose_succ_mul (fun i _ => g (2*(i:ℝ)-((m+1:ℕ):ℝ))) m]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> push_cast <;> ring_nf

def travel (m : ℕ) := ∑ v : Toss m, |S v|

/-- Away from zero a pair of opposite steps preserves average absolute
value. At zero its net contribution to the unnormalized sum is two. -/
lemma move (i m : ℕ) :
    |2*(i:ℝ)-m+1|+|2*(i:ℝ)-m-1| =
      2*|2*(i:ℝ)-m| + 2*(if 2*i = m then (1:ℝ) else 0) := by
  split_ifs with k
  · subst m
    push_cast
    ring_nf
    norm_num
  rcases Nat.lt_or_gt_of_ne k with a|a
  · have e : 2*(i:ℝ)+1 ≤ m := by exact_mod_cast (show 2*i+1 ≤ m by omega)
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  · have e : (m:ℝ)+1 ≤ 2*i := by exact_mod_cast (show m+1 ≤ 2*i by omega)
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    ring

lemma step (m : ℕ) : travel (m+1) = 2*travel m +
    2*∑ i ∈ range (m+1), (m.choose i:ℝ)*(if 2*i = m then (1:ℝ) else 0) := by
  rw [travel,← Equiv.sum_comp (last m),Fintype.sum_prod_type,Fin.sum_univ_two,
    ← sum_add_distrib]
  simp only [next_sum,plus,minus,← sub_eq_add_neg]
  rw [distribution m (fun x => |x+1|+|x-1|),travel, distribution m (fun x => |x|),
    mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [move]
  ring

lemma even (q : ℕ) : travel (2*q+1) = 2*travel (2*q)+2*q.centralBinom := by
  rw [step,sum_eq_single q]
  · simp [Nat.centralBinom]
  · intro j _ hj
    rw [ite_eq_right (by omega),mul_zero]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

lemma odd (q : ℕ) : travel (2*q+1+1) = 2*travel (2*q+1) := by
  rw [step,sum_eq_zero (fun i _ => by rw [ite_eq_right (by omega),mul_zero]),mul_zero,add_zero]

lemma binom (q : ℕ) :
    ((q:ℝ)+1)*(q+1).centralBinom = 2*(2*q+1:ℝ)*q.centralBinom := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ q

lemma exact_travel (q : ℕ) : travel (2*q) = 2*(q:ℝ)*q.centralBinom := by
  induction q with
  | zero => simp [travel,S]
  | succ q ih =>
    rw [show 2*(q+1) = 2*q+1+1 by omega,odd,even,ih,Nat.cast_succ]
    linear_combination -2 * binom q

def mean (q : ℕ) := avg (fun v : Toss (2*q) => |S v|)

lemma central (q : ℕ) : mean q = 2*(q:ℝ)*q.centralBinom / 4^q := by
  change travel (2*q) / (2:ℝ)^(2*q) = _
  rw [exact_travel,pow_mul,show (2:ℝ)^2 = 4 by norm_num]

theorem sixteen : 3.14 < avg (fun v : Toss 16 => |∑ i, sign (v i)|) ∧
    avg (fun v : Toss 16 => |∑ i, sign (v i)|) < 3.15 := by
  change 3.14 < mean 8 ∧ mean 8 < 3.15
  rw [central]
  norm_num [Nat.centralBinom,Nat.choose]

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Walk

