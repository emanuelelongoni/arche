import Mathlib

namespace Arche.Lessons.Astra.ClaimsRank1.Nearly
open Real Finset
noncomputable section

abbrev Toss (N : ℕ) := Fin N → Bool
abbrev Sample (N d : ℕ) := Fin d → Toss N
variable {N d : ℕ}

def sign (x : Bool) : ℝ := if x then 1 else -1

def turn (i : Fin N) : Toss N ≃ Toss N where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by simp
  right_inv x := by simp

lemma moment_one (t : ℝ) (i j : Fin N) (ne : i ≠ j) :
    (∑ x : Toss N, exp (t * (sign (x i) * sign (x j)))) =
      (Fintype.card (Toss N) : ℝ) * cosh t := by
  let f := fun x : Toss N => exp (t * (sign (x i) * sign (x j)))
  have add (x : Toss N) : f x + f (turn i x) = 2 * cosh t := by
    simp only [f,turn,Equiv.coe_fn_mk,Function.update_self,Function.update_of_ne ne.symm]
    cases hi : x i <;> cases hj : x j <;> simp [sign,cosh_eq] <;> ring
  have eq := (turn i).sum_comp f
  have h : (∑ x, f x) + ∑ x, f (turn i x) =
      (Fintype.card (Toss N) : ℝ) * (2 * cosh t) := by
    rw [← sum_add_distrib]
    simp [add]
  rw [eq] at h
  change (∑ x, f x) = _
  linarith

def score (x : Sample N d) (i j : Fin N) :=
  ∑ r, sign (x r i) * sign (x r j)

lemma score_swap (x : Sample N d) (i j : Fin N) : score x i j = score x j i := by
  unfold score
  exact sum_congr rfl fun r _ => mul_comm _ _

lemma moment (t : ℝ) (i j : Fin N) (ne : i ≠ j) :
    (∑ x : Sample N d, exp (t * score x i j)) ≤
      (Fintype.card (Sample N d) : ℝ) * exp (d * (t^2/2)) := by
  simp only [score,Finset.mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (x : Toss N) => exp (t * (sign (x i) * sign (x j))))]
  simp only [moment_one t i j ne,prod_const,card_univ,Fintype.card_fin,mul_pow,Real.exp_natCast_mul]
  have hc : (Fintype.card (Toss N) : ℝ)^d = (Fintype.card (Sample N d) : ℝ) := by
    simp [Sample]
  rw [hc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cosh_pos t).le (cosh_le_exp_half_sq t) _)
    (by positivity)

/-- Use the two orderings of a pair for the positive and negative tails. -/
def weight (ε : ℝ) (x : Sample N d) (i j : Fin N) :=
  if i = j then 0 else exp ((if i < j then ε else -ε) * score x i j)

lemma weight_nonneg (ε : ℝ) (x : Sample N d) (i j : Fin N) : 0 ≤ weight ε x i j := by
  unfold weight
  split
  · exact le_rfl
  · exact (exp_pos _).le

lemma bound (ε : ℝ) (i j : Fin N) :
    (∑ x : Sample N d, weight ε x i j) ≤
      (Fintype.card (Sample N d) : ℝ) * exp (d * (ε^2/2)) := by
  by_cases h : i = j
  · simp only [weight,h,↓reduceIte,sum_const_zero]
    positivity
  simp only [weight,h,↓reduceIte]
  split
  · exact moment _ _ _ h
  · simpa only [neg_sq] using moment (d := d) (-ε) _ _ h

lemma choose (hN : 2 ≤ N) (ε : ℝ) (he : 0 < ε)
    (hd : 4 * log N / ε^2 < d) :
    ∃ x : Sample N d, ∀ i j, i ≠ j → |score x i j| < d * ε := by
  let c : ℝ := Fintype.card (Sample N d)
  have hc : 0 < c := by unfold c; positivity
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have e : (N : ℝ)^2 * exp (d * (ε^2/2)) < exp (d * ε^2) := by
    calc
      _ = exp (log N + log N + d * (ε^2/2)) := by rw [exp_add,exp_add,exp_log hn,sq]
      _ < _ := exp_lt_exp.mpr (by linarith [(div_lt_iff₀ (sq_pos_of_pos he)).mp hd])
  have total : (∑ x : Sample N d, ∑ i, ∑ j, weight ε x i j) <
      ∑ _x : Sample N d, exp (d * ε^2) := by
    calc
      _ = ∑ i, ∑ j, ∑ x : Sample N d, weight ε x i j := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, c * exp (d * (ε^2/2)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => bound ε i j
      _ = c * ((N : ℝ)^2 * exp (d * (ε^2/2))) := by simp; ring
      _ < c * exp (d * ε^2) := mul_lt_mul_of_pos_left e hc
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  obtain ⟨x,_,hx⟩ := exists_lt_of_sum_lt total
  have less (i j : Fin N) : weight ε x i j < exp (d * ε^2) :=
    lt_of_le_of_lt ((single_le_sum (f := weight ε x i) (fun k _ => weight_nonneg ε x i k)
      (mem_univ j)).trans (single_le_sum (f := fun a => ∑ b, weight ε x a b)
        (fun a _ => sum_nonneg fun b _ => weight_nonneg ε x a b) (mem_univ i))) hx
  have both (i j : Fin N) (h : i < j) : |score x i j| < d * ε := by
    have left := less i j
    have right := less j i
    rw [weight,ite_eq_right h.ne,ite_eq_left h,exp_lt_exp] at left
    rw [weight,ite_eq_right h.ne',ite_eq_right h.not_gt,score_swap x j i,exp_lt_exp] at right
    rw [abs_lt]
    constructor <;> apply (mul_lt_mul_iff_right₀ he).mp <;> linarith
  refine ⟨x,fun i j ne => ?_⟩
  rcases ne.lt_or_gt with h|h
  · exact both i j h
  · rw [score_swap]; exact both j i h

theorem certificate (N d : ℕ) (hN : 2 ≤ N) (ε : ℝ) (he : 0 < ε) (_he' : ε < 1)
    (hd : 4 * log N / ε^2 < d) :
    ∃ A : Matrix (Fin N) (Fin N) ℝ, A.rank ≤ d ∧
      (∀ i, A i i = 1) ∧ ∀ i j, i ≠ j → |A i j| < ε := by
  have hp : (0 : ℝ) < d :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num)
      (log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))) (sq_nonneg _)) hd
  obtain ⟨x,hx⟩ := choose hN ε he hd
  let B : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun i r => sign (x r i)
  let A := B * ((d : ℝ)⁻¹ • B.transpose)
  have eq (i j) : A i j = score x i j / d := by
    simp [A,B,Matrix.mul_apply,score,div_eq_mul_inv,mul_comm]
  refine ⟨A,(Matrix.rank_mul_le_left _ _).trans
    (B.rank_le_card_width.trans (Fintype.card_fin d).le),?_,?_⟩
  · intro i
    have one (r : Fin d) : sign (x r i) * sign (x r i) = 1 := by cases x r i <;> simp [sign]
    rw [eq,score]
    simp [one,hp.ne']
  · intro i j ne
    rw [eq,abs_div,abs_of_pos hp,div_lt_iff₀ hp,mul_comm]
    exact hx i j ne

end
end Arche.Lessons.Astra.ClaimsRank1.Nearly
