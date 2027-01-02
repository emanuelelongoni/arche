import Mathlib

open Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen2.Bells

def bell (a : ℝ) (n : ℤ) := exp (-π * a * (n:ℝ)^2)
def shifted (a : ℝ) (n : ℤ) := exp (-π / a * ((n:ℝ)-1/2)^2)
def signed (a : ℝ) (n : ℤ) := (-1:ℝ)^n * bell a n

lemma twist {a : ℝ} (ha : 0 < a) :
    (∑' n, signed a n) = 1/√a * ∑' n, shifted a n := by
  have H := Complex.tsum_exp_neg_quadratic (a := (a:ℂ)) (by simpa) (Complex.I/2)
  rw [← Complex.ofReal_inj]
  simp only [Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
    Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le,Complex.ofReal_ofNat]
  refine Eq.trans ?_ (H.trans ?_)
  · refine tsum_congr fun n => ?_
    unfold signed bell
    rw [Complex.exp_add]
    push_cast
    rw [show (2:ℂ)*π*(Complex.I/2)*n = n*(π*Complex.I) by ring,Complex.exp_intCast_mul,
      Complex.exp_pi_mul_I,mul_comm]
  · apply congrArg ((1/(a:ℂ)^(1/2:ℂ)) * ·)
    refine tsum_congr fun n => ?_
    unfold shifted
    push_cast
    rw [show Complex.I * (Complex.I/2) = -1/2 by rw [← mul_div_assoc,Complex.I_mul_I]]
    ring_nf

lemma small : exp (-6) ≤ 1/64 := by
  rw [exp_neg,← one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 6
  rw [← Real.exp_natCast_mul] at h
  norm_num at h
  exact h

lemma two_tails (f : ℤ → ℝ)
    (h : ∀ n : ℕ, ‖f (n+1)‖ ≤ exp (-6*((n:ℝ)+1)) ∧ ‖f (-(n+1))‖ ≤ exp (-6*((n:ℝ)+1))) :
    Summable f ∧ |(∑' n, f n) - f 0| ≤ 2/63 := by
  have bd (n : ℕ) : exp (-6*((n:ℝ)+1)) ≤ 1/64 * (1/64:ℝ)^n := by
    rw [show -6*((n:ℝ)+1) = -6 + n*(-6) by ring,exp_add,exp_natCast_mul]
    gcongr <;> exact small
  have geo := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/64 by norm_num)
    (by norm_num)).mul_left (1/64)
  have tail (u : ℕ → ℝ) (hu : ∀ n, ‖u n‖ ≤ exp (-6*((n:ℝ)+1))) :
      Summable u ∧ |∑' n, u n| ≤ 1/63 := by
    have H (n : ℕ) := (hu n).trans (bd n)
    have sm := Summable.of_norm_bounded geo.summable H
    refine ⟨sm,?_⟩
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm sm.norm).trans ?_
    refine (sm.norm.tsum_le_tsum H geo.summable).trans ?_
    rw [geo.tsum_eq]
    norm_num
  obtain ⟨s1,e1⟩ := tail (fun n => f (n+1)) fun n => (h n).1
  obtain ⟨s2,e2⟩ := tail (fun n => f (-(n+1))) fun n => (h n).2
  refine ⟨Summable.of_add_one_of_neg_add_one s1 s2,?_⟩
  rw [tsum_of_add_one_of_neg_add_one s1 s2]
  rw [abs_le] at *
  constructor <;> linarith

lemma wide {a : ℝ} (ha : 2 ≤ a) (n : ℕ) :
    ‖bell a (n+1)‖ ≤ exp (-6*((n:ℝ)+1)) ∧ ‖bell a (-(n+1))‖ ≤ exp (-6*((n:ℝ)+1)) := by
  simp only [bell,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp,Int.cast_add,Int.cast_natCast,
    Int.cast_neg,Int.cast_one,neg_sq,and_self]
  have h : 6 ≤ π*a := by nlinarith [Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ((n:ℝ)+1)),show 0 ≤ (n:ℝ) by positivity]

lemma seven : (∑' n : ℤ, exp (-π * (n:ℝ)^2/49)) = 7 * ∑' n, bell 49 n := by
  have h := Real.tsum_exp_neg_mul_int_sq (a := 1/49) (by norm_num)
  rw [← Real.sqrt_eq_rpow,show √((1:ℝ)/49) = 1/7 by norm_num] at h
  refine Eq.trans (tsum_congr fun n => congrArg Real.exp (by ring)) (h.trans ?_)
  rw [show (1:ℝ)/(1/7) = 7 by norm_num]
  exact congrArg ((7:ℝ) * ·) (tsum_congr fun n => congrArg Real.exp (by ring))

lemma three : (∑' n : ℤ, exp (-π * ((n:ℝ)+1/2)^2/9)) = 3 * ∑' n, signed 9 n := by
  have h := twist (a := 9) (by norm_num)
  rw [show √(9:ℝ) = 3 by norm_num] at h
  rw [h,← mul_assoc,show (3:ℝ)*(1/3)=1 by norm_num,one_mul]
  rw [← (Equiv.neg ℤ).tsum_eq (shifted 9)]
  refine tsum_congr fun n => ?_
  simp only [Equiv.neg_apply,shifted,Int.cast_neg]
  ring_nf

def dual (k : ℤ) := 5 * exp (-25*π*((k:ℝ)-1/2)^2)

lemma alternating :
    (∑' n : ℤ, (-1:ℝ)^n * exp (-π * (n:ℝ)^2/25)) = ∑' k, dual k := by
  have h := twist (a := 1/25) (by norm_num)
  rw [show √((1:ℝ)/25) = 1/5 by norm_num,show (1:ℝ)/(1/5) = 5 by norm_num] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine tsum_congr fun n => ?_
    unfold signed bell
    ring_nf
  · rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold dual shifted
    ring_nf

lemma largest : IsGreatest (Set.range dual) (5 * exp (-25*π/4)) ∧
    5 * exp (-25*π/4) < 1/10^7 := by
  constructor
  · constructor
    · exact ⟨0,by unfold dual; push_cast; ring_nf⟩
    · rintro _ ⟨k,rfl⟩
      have h : 0 ≤ (k:ℝ)*((k:ℝ)-1) := by
        rcases le_or_gt k 0 with l|g
        · have e : (k:ℝ) ≤ 0 := by exact_mod_cast l
          exact mul_nonneg_of_nonpos_of_nonpos e (by linarith)
        · have e : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          exact mul_nonneg (by linarith) (by linarith)
      unfold dual
      gcongr
      nlinarith [mul_nonneg pi_pos.le h]
  · have h : (50000000:ℝ) < exp (25*π/4) := by
      calc
        _ < (2.7:ℝ)^18 := by norm_num
        _ ≤ exp 1 ^ 18 := by gcongr; linarith [exp_one_gt_d9]
        _ ≤ _ := by rw [← exp_natCast_mul,exp_le_exp]; norm_num; linarith [pi_gt_three]
    rw [show -25*π/4 = -(25*π/4) by ring,exp_neg,← div_eq_mul_inv]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

lemma dual_small : 0 < (∑' k, dual k) ∧ |∑' k, dual k| < 1/2 := by
  have h (n : ℕ) : ‖shifted (1/25) (n+1)‖ ≤ exp (-6*((n:ℝ)+1)) ∧
      ‖shifted (1/25) (-(n+1))‖ ≤ exp (-6*((n:ℝ)+1)) := by
    simp only [shifted,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp,Int.cast_add,Int.cast_natCast,
      Int.cast_neg,Int.cast_one]
    have hn : 0 ≤ (n:ℝ) := by positivity
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg ((n:ℝ)+1-1/2))]
    · nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg (-((n:ℝ)+1)-1/2))]
  obtain ⟨sm,e⟩ := two_tails _ h
  have z : shifted (1/25) 0 = exp (-25*π/4) := by unfold shifted; push_cast; ring_nf
  rw [z,abs_le] at e
  have sum : (∑' k, dual k) = 5 * ∑' k, shifted (1/25) k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold dual shifted
    ring_nf
  rw [sum,abs_lt]
  refine ⟨mul_pos (by norm_num) (sm.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)),?_⟩
  constructor <;> linarith [exp_pos (-25*π/4),largest.2]

theorem nearest_whole_number :
    Summable (fun n : ℤ => exp (-π * (n:ℝ)^2/49)) ∧
    Summable (fun n : ℤ => exp (-π * ((n:ℝ)+1/2)^2/9)) ∧
    Summable (fun n : ℤ => (-1:ℝ)^n * exp (-π * (n:ℝ)^2/25)) ∧
    round (∑' n : ℤ, exp (-π * (n:ℝ)^2/49)) = 7 ∧
    round (∑' n : ℤ, exp (-π * ((n:ℝ)+1/2)^2/9)) = 3 ∧
    round (∑' n : ℤ, (-1:ℝ)^n * exp (-π * (n:ℝ)^2/25)) = 0 ∧
    (∑' n : ℤ, (-1:ℝ)^n * exp (-π * (n:ℝ)^2/25)) = ∑' k, dual k ∧
    IsGreatest (Set.range dual) (5 * exp (-25*π/4)) ∧ 5 * exp (-25*π/4) < 1/10^7 := by
  have summ {f : ℤ → ℝ} (pos : 0 < ∑' n, f n) : Summable f := by
    by_contra h
    exact pos.ne (tsum_eq_zero_of_not_summable h).symm
  have h := (two_tails (bell 49) (wide (by norm_num))).2
  rw [show bell 49 0 = 1 by simp [bell],abs_le] at h
  have g := (two_tails (signed 9) (by
    intro n
    simp only [signed,norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
    exact wide (by norm_num) n)).2
  rw [show signed 9 0 = 1 by simp [signed,bell],abs_le] at g
  refine ⟨summ ?_,summ ?_,summ ?_,?_,?_,?_,alternating,largest⟩
  · rw [seven]; linarith
  · rw [three]; linarith
  · rw [alternating]; exact dual_small.1
  · rw [seven,round_eq_iff]
    norm_num
    constructor <;> linarith
  · rw [three,round_eq_iff]
    norm_num
    constructor <;> linarith
  · rw [alternating,round_eq_zero_iff]
    exact ⟨(abs_lt.mp dual_small.2).1.le,(abs_lt.mp dual_small.2).2⟩

end Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen2.Bells
