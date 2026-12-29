import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Fit
open Real Set
noncomputable section

def prob (x : ℝ) := 1 / (1 + exp (-x))
def likelihood (a b : ℝ) :=
  (1-prob (a+b))*prob (a+2*b)*(1-prob (a+3*b))*prob (a+4*b)

def score (b : ℝ) := 3*tanh (3*b/4) + tanh (b/4)
def poly (y : ℝ) := y^4 - 2*y - 3

lemma tanh_form (t : ℝ) :
    tanh t = (exp (t+t)-1)/(exp (t+t)+1) := by
  rw [tanh_eq,exp_add,exp_neg]
  field_simp

lemma eqn (b : ℝ) : score b = 2 ↔ poly (exp (b/2)) = 0 := by
  rw [score,tanh_form,tanh_form,show 3*b/4+3*b/4 = (3:ℕ)*(b/2) by push_cast; ring,
    exp_natCast_mul,show b/4+b/4=b/2 by ring]
  unfold poly
  field_simp
  constructor <;> intro h <;> linarith

lemma root : ∃ r : ℝ, 1.574 ≤ r ∧ r ≤ 1.575 ∧ poly r = 0 := by
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show (1.574:ℝ) ≤ 1.575 by norm_num)
    (show Continuous poly by unfold poly; fun_prop).continuousOn
    (show (0:ℝ) ∈ Icc (poly 1.574) (poly 1.575) by norm_num [poly])
  exact ⟨r,hr.1,hr.2,he⟩

lemma only {r y : ℝ} (hr : 1.574 ≤ r) (hy : 0 < y)
    (er : poly r = 0) (ey : poly y = 0) : y = r := by
  have p : 0 < y^3+y^2*r+y*r^2+r^3-2 := by
    have h : 1.574^3 ≤ r^3 := pow_le_pow_left₀ (by norm_num) hr _
    have h' : 0 < r := by linarith
    linarith [show 0 < y^3+y^2*r+y*r^2 by positivity]
  have e : (y-r)*(y^3+y^2*r+y*r^2+r^3-2) = 0 := by
    unfold poly at *
    linear_combination ey - er
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right p.ne')

lemma bounds : exp (0.90/2) < 1.574 ∧ 1.575 < exp (0.91/2) := by
  have a := (abs_le.mp (Real.exp_bound (x := 0.90/2) (by norm_num) (n := 6) (by decide))).2
  have b := (abs_le.mp (Real.exp_bound (x := 0.91/2) (by norm_num) (n := 6) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at a b
  constructor <;> linarith

lemma flip (t : ℝ) : 1-prob t = prob (-t) := by
  simp only [prob,neg_neg,exp_neg]
  field_simp
  ring

lemma pair (t h : ℝ) : prob (t-h)*prob (t+h) ≤ prob t ^ 2 := by
  simp only [prob,neg_sub,neg_add,exp_sub,exp_add,exp_neg,div_pow,one_pow,
    div_mul_div_comm,one_mul]
  field_simp
  linarith [mul_nonneg (exp_pos t).le (sq_nonneg (exp h - 1))]

def half (y : ℝ) := y^3/((1+y^3)*(1+y))

lemma centered (b : ℝ) : likelihood (-5*b/2) b = half (exp (b/2)) ^ 2 := by
  rw [likelihood,flip,flip,show -(-5*b/2+b) = (3:ℕ)*(b/2) by push_cast;ring,
    show -5*b/2+2*b= -(b/2) by ring,show -(-5*b/2+3*b) = -(b/2) by ring,
    show -5*b/2+4*b=(3:ℕ)*(b/2) by push_cast;ring]
  simp only [prob,neg_neg,exp_neg,exp_natCast_mul,half]
  field_simp
  ring

lemma bestIntercept (a b : ℝ) : likelihood a b ≤ likelihood (-5*b/2) b := by
  have identity (c : ℝ) :
      likelihood c b = (prob (3*b/2-(c+5*b/2))*prob (3*b/2+(c+5*b/2))) *
        (prob (-(b/2)-(c+5*b/2))*prob (-(b/2)+(c+5*b/2))) := by
    rw [likelihood,flip,flip,show 3*b/2-(c+5*b/2) = -(c+b) by ring,
      show 3*b/2+(c+5*b/2)=c+4*b by ring,show -(b/2)-(c+5*b/2)= -(c+3*b) by ring,
      show -(b/2)+(c+5*b/2)=c+2*b by ring]
    ring
  rw [identity,identity,show -5*b/2+5*b/2=0 by ring]
  simp only [sub_zero,add_zero,← sq]
  exact mul_le_mul (pair _ _) (pair _ _) (by unfold prob; positivity) (sq_nonneg _)

lemma optimum {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (er : poly r = 0) :
    half y ≤ half r := by
  unfold half
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have p : 0 ≤ (y-r)^2*(r^3*y^2+(r+2)*y+r) := by positivity
  unfold poly at er
  linear_combination p + y^2*(r-y)*er

lemma chances (b : ℝ) (lo : 1.574 ≤ exp (b/2)) (hi : exp (b/2) ≤ 1.575) :
    let a := -5*b/2
    |prob (a+b) - 0.20| < 0.005 ∧ |prob (a+2*b) - 0.39| < 0.005 ∧
    |prob (a+3*b) - 0.61| < 0.005 ∧ |prob (a+4*b) - 0.80| < 0.005 := by
  intro a
  have hc : |prob (a+b) - 0.20| < 0.005 := by
    rw [prob,show -(a+b) = (3:ℕ)*(b/2) by unfold a;push_cast;ring,exp_natCast_mul,abs_lt]
    have l := pow_le_pow_left₀ (by norm_num) lo 3
    have h := pow_le_pow_left₀ (exp_pos _).le hi 3
    constructor <;> field_simp <;> linarith
  have hd : |prob (a+2*b) - 0.39| < 0.005 := by
    rw [prob,show -(a+2*b) = b/2 by unfold a;ring,abs_lt]
    constructor <;> field_simp <;> linarith
  refine ⟨hc,hd,?_,?_⟩
  · rw [show a+3*b = -(a+2*b) by unfold a;ring,← flip,abs_lt]
    rw [abs_lt] at hd
    constructor <;> linarith
  · rw [show a+4*b = -(a+b) by unfold a;ring,← flip,abs_lt]
    rw [abs_lt] at hc
    constructor <;> linarith

theorem certificate :
    ∃ b : ℝ, score b = 2 ∧ (∀ t, score t = 2 → t = b) ∧ 0.90 < b ∧ b < 0.91 ∧
      (∀ a t, likelihood a t ≤ likelihood (-5*b/2) b) ∧
      (let a := -5*b/2
       |prob (a+b) - 0.20| < 0.005 ∧ |prob (a+2*b) - 0.39| < 0.005 ∧
       |prob (a+3*b) - 0.61| < 0.005 ∧ |prob (a+4*b) - 0.80| < 0.005) := by
  obtain ⟨r,lo,hi,er⟩ := root
  have hr : 0 < r := by linarith
  let b := 2*log r
  have e : exp (b/2) = r := by rw [show b/2=log r by unfold b;ring,exp_log hr]
  refine ⟨b,(eqn b).mpr (by rw [e,er]),?_,?_,?_,?_,chances b (by rw [e];exact lo) (by rw [e];exact hi)⟩
  · intro t ht
    have eq := only lo (exp_pos _) er ((eqn t).mp ht)
    linarith [Real.exp_injective (eq.trans e.symm)]
  · linarith [Real.exp_lt_exp.mp (bounds.1.trans_le (lo.trans_eq e.symm))]
  · linarith [Real.exp_lt_exp.mp ((e.trans_le hi).trans_lt bounds.2)]
  · intro a t
    refine (bestIntercept a t).trans ?_
    rw [centered,centered,e]
    exact pow_le_pow_left₀ (by unfold half; positivity) (optimum hr (exp_pos _) er) 2

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Fit

