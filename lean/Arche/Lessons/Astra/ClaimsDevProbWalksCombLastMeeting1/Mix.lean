import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Bounds
import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Moments
import Arche.Lessons.FiniteChance.Polya

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Mix
noncomputable section

open Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1 Shared Bounds Moments
open Arche.Lessons.FiniteChance
open Finset

def data := nodes.toFinset

lemma nodup : nodes.Nodup := by decide
lemma low {p : ℕ × ℕ} (h : p ∈ data) : p.1 ≤ Q := by
  have b : ∀ t ∈ nodes, t.1 ≤ Q := by decide
  exact b p (List.mem_toFinset.mp h)

lemma norm : ∑ p ∈ data, p.2 = Q := by
  rw [data,List.sum_toFinset _ nodup]
  decide

def mix (f : ℕ → ℝ) := ∑ p ∈ data, param p.2 * f p.1

lemma mix_const (x : ℝ) : mix (fun _ => x) = x := by
  rw [mix,← sum_mul]
  simp only [param,← sum_div,← Nat.cast_sum,norm]
  norm_num [Q]

lemma mix_mul (x : ℝ) (f : ℕ → ℝ) : mix (fun t => x * f t) = x * mix f := by
  rw [mix,mix,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma near (f g : ℕ → ℝ) (δ : ℝ)
    (h : ∀ p ∈ data, |f p.1 - g p.1| ≤ δ) : |mix f - mix g| ≤ δ := by
  rw [mix,mix,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mix_const δ).le)
  apply sum_le_sum
  intro p hp
  rw [← mul_sub, abs_mul, abs_of_nonneg (param_nn _)]
  exact mul_le_mul_of_nonneg_left (h p hp) (param_nn _)

def correct (m k : ℕ) (x : ℝ) := (k:ℝ) ≤ Q*x ∧ (Q:ℝ)*x ≤ k + m

lemma advance {m k : ℕ} {x : ℝ} (h : correct m k x)
    {c d : ℕ} (hc : c ≤ d) (hd : 0 < d) :
    correct (m+1) (k*c/d) (x*(c/d : ℝ)) := by
  have f := floor_bounds (k*c) hd
  rw [Nat.cast_mul] at f
  have le : (c/d:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast hc)
  have nn : (0:ℝ) ≤ (c/d:ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_right h.1 nn
  have h2 := mul_le_mul_of_nonneg_right h.2 nn
  have h3 := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) m) le
  unfold correct
  rw [Nat.cast_succ,← mul_assoc]
  rw [add_mul] at h2
  rw [← mul_div_assoc] at h1
  rw [← mul_div_assoc (k:ℝ)] at h2
  constructor <;> linarith

lemma target_ok (m : ℕ) : correct m (target m) (Polya.a m) := by
  induction m with
  | zero => norm_num [target,Polya.a,Nat.centralBinom,correct]
  | succ m ih =>
    have e : Polya.a (m+1) = Polya.a m * ((↑(2*m+1:ℕ):ℝ)/↑(2*m+2:ℕ)) := by
      push_cast
      rw [← mul_div_assoc, eq_div_iff (by positivity),mul_comm]
      rw [Polya.ratio,mul_comm]
    rw [e,target]
    exact advance (c := 2*m+1) (d := 2*m+2) ih (by omega) (by omega)

lemma power_ok (m : ℕ) {r : ℕ} (h : r ≤ Q) :
    correct m (power r m) (param r ^ (2*m)) := by
  induction m with
  | zero => norm_num [power,correct]
  | succ m ih =>
    have e : param r ^ (2*(m+1)) =
        param r ^ (2*m) * ((↑(r*r:ℕ):ℝ)/↑(Q*Q:ℕ)) := by
      rw [Nat.mul_succ,pow_add]
      simp only [param,sq,div_mul_div_comm,Nat.cast_mul]
    rw [e,power]
    exact advance ih (Nat.mul_le_mul h h) (by decide)

lemma each (m : ℕ) (hm : m ≤ 10000) : test m = true := by
  suffices ∀ n, check n = true → m ≤ n → test m = true from this _ verified hm
  intro n
  induction n with
  | zero =>
    intro h h0
    obtain rfl : m = 0 := by omega
    exact h
  | succ n ih =>
    rw [check,Bool.and_eq_true]
    rintro ⟨a,b⟩ h
    rcases Nat.eq_or_lt_of_le h with rfl | lt
    · exact b
    exact ih a (by omega)

lemma raw (m : ℕ) : mix (fun r => (power r m:ℝ)) = (weighted m:ℝ) / Q := by
  rw [same,← List.sum_toFinset _ nodup,Nat.cast_sum,sum_div,mix]
  exact sum_congr (show data = nodes.toFinset from rfl) fun p _ => by
    rw [Nat.cast_mul,param]; ring

/-- The probability of a horizontal tie is approximated by a positive
mixture of powers. The recurrence for central binomial probabilities
and that for every power were both rounded down in the finite test. -/
lemma moment (m : ℕ) (hm : m ≤ 10000) :
    |Polya.a m - mix (fun r => param r ^ (2*m))| ≤ 0.00000004 := by
  have E := each m hm
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at E
  have X : (weighted m:ℝ) ≤ (Q:ℝ)*target m + Q*3900000 := by exact_mod_cast E.1
  have Y : (Q:ℝ)*target m ≤ (weighted m:ℝ) + Q*3900000 := by exact_mod_cast E.2
  have J := near (fun r => (power r m:ℝ)) (fun r => (Q:ℝ) * param r ^ (2*m)) m
    (by
      intro p hp
      have u := power_ok m (low hp)
      rw [abs_le]
      constructor <;> linarith only [u.1,u.2,Nat.cast_nonneg (α:=ℝ) m])
  rw [raw,mix_mul] at J
  have Z := target_ok m
  have mh : (m:ℝ) ≤ 10000 := by exact_mod_cast hm
  norm_num [correct,Q,abs_le] at X Y Z J
  rw [abs_le]
  constructor <;> linarith

end
end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Mix
