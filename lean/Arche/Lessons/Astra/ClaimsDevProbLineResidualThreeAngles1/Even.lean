import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Shared
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Even
open Shared Real

def a : ℕ → ℝ
  | 0 => 1
  | n+1 => a n * (2*n+1)/(2*n+2)
def q : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, z => q n z + a (n+1)*z^(n+1)
def prim (n : ℕ) (u : ℝ) := u*q n (1-u^2)

lemma dp (n : ℕ) (u : ℝ) :
    HasDerivAt (prim n) ((2*n+1)*a n*(1-u^2)^n) u := by
  induction n with
  | zero => unfold prim; simpa [q,a] using hasDerivAt_id' u
  | succ n ih =>
    have e : prim (n+1) = fun v => prim n v + v*(a (n+1)*(1-v^2)^(n+1)) := by
      ext
      simp [prim,q,mul_add]
    rw [e]
    have h := ih.add ((hasDerivAt_id' u).mul
      (((((hasDerivAt_id' u).pow 2).const_sub 1).pow (n+1)).const_mul (a (n+1))))
    convert h using 1
    simp only [Pi.pow_apply,Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ (1-u^2) n,a]
    field_simp
    ring

lemma coeff (n : ℕ) :
    Gamma ((n:ℝ)+1/2+1) / (√π * Gamma ((n:ℝ)+1)) = (2*n+1)*a n/2 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add,zero_add,Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
      Gamma_one_half_eq,Gamma_one,a]
    field_simp
    ring
  | succ n ih =>
    rw [Nat.cast_succ,show (n:ℝ)+1+1/2 = n+1/2+1 by ring,
      Gamma_add_one (by positivity : (n:ℝ)+1/2+1 ≠ 0),Gamma_add_one (by positivity : (n:ℝ)+1 ≠ 0),a]
    have hp := Gamma_pos_of_pos (by positivity : (0:ℝ) < n+1)
    field_simp at ih ⊢
    linear_combination (2*n+3) * ih

def u (k t : ℝ) := t / (√k * √(1+t^2/k))
lemma du {k : ℝ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (u k) (1/(√k * √(1+t^2/k) * (1+t^2/k))) t := by
  have ht := hasDerivAt_id' t
  have h := ht.div (((((ht.pow 2).div_const k).const_add 1).sqrt (by change 1 + t^2/k ≠ 0; positivity)).const_mul (√k))
    (by change √k * √(1+t^2/k) ≠ 0; positivity)
  convert h using 1
  · rfl
  have he := sq_sqrt (by positivity : 0 ≤ 1+t^2/k)
  generalize √(1+t^2/k) = z at *
  have hz : z ≠ 0 := by intro hh; rw [hh] at he; nlinarith [show 0 < 1+t^2/k by positivity]
  field_simp
  norm_num
  rw [he]
  field_simp
  ring

lemma usq {k : ℝ} (hk : 0 < k) (t : ℝ) :
    u k t ^ 2 = t^2/(k+t^2) := by
  rw [u,div_pow,mul_pow,sq_sqrt hk.le,sq_sqrt (by positivity)]
  field_simp


lemma deriv {k n : ℕ} (hk : 0 < (k:ℝ)) (h : (k:ℝ) = 2*(n+1 : ℝ)) (t : ℝ) :
    HasDerivAt (fun x => prim n (u k x) / 2) (pdf k t) t := by
  have he := ((dp n (u k t)).comp t (du hk t)).div_const 2
  convert he using 1
  · rfl
  unfold pdf
  have h1 : 0 < 1+t^2/k := by positivity
  have h2 : 1 - u k t ^ 2 = (1 + t^2/k)⁻¹ := by
    rw [usq hk]
    field_simp
    ring
  rw [h2,show ((k:ℝ)+1)/2 = (n:ℝ)+1/2+1 by linarith,
    show (k:ℝ)/2 = n+1 by linarith,sqrt_mul pi_pos.le,
    show Gamma ((n:ℝ)+1/2+1)/(√π*√k*Gamma ((n:ℝ)+1)) =
      Gamma ((n:ℝ)+1/2+1)/(√π*Gamma ((n:ℝ)+1))/√k by ring,
    coeff,rpow_neg h1.le,rpow_add h1,rpow_add h1,rpow_natCast,rpow_one,← sqrt_eq_rpow,inv_pow]
  generalize 1+t^2/k = y at *
  field_simp


lemma mass_sq {k n : ℕ} (hk : 0 < (k:ℝ)) (h : (k:ℝ) = 2*(n+1 : ℝ)) (t : ℝ) :
    (∫ x in (-t)..t, pdf k x)^2 =
      (t^2/(k+t^2))*(q n (1-t^2/(k+t^2)))^2 := by
  have hc : Continuous (pdf k) := by
    unfold pdf
    exact continuous_const.mul (Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv hk h x)
    (hc.intervalIntegrable _ _)]
  have he : u k (-t) = -u k t := by simp [u,neg_div]
  simp only [prim,he,neg_sq,usq hk]
  rw [show ∀ x y : ℝ, x*y/2 - -x*y/2 = x*y by intros;ring,mul_pow,usq hk]

lemma test (k n : ℕ) (hk : 0 < (k:ℝ)) (h : (k:ℝ) = 2*(n+1 : ℝ)) (c : ℝ)
    (hc : 0 < c) (lo : let t := c-0.005
      (t^2/(k+t^2))*(q n (1-t^2/(k+t^2)))^2 < (19/20)^2)
    (hi : let t := c+0.005
      (19/20)^2 < (t^2/(k+t^2))*(q n (1-t^2/(k+t^2)))^2) :
    bracket (pdf k) c := by
  dsimp only at lo hi
  rw [← mass_sq hk h] at lo hi
  have pos : 0 ≤ ∫ x in (-(c+0.005))..(c+0.005), pdf k x := by
    refine intervalIntegral.integral_nonneg (by linarith) (fun x _ => ?_)
    unfold pdf
    exact mul_nonneg (div_nonneg (Gamma_pos_of_pos (by positivity)).le
      (mul_nonneg (sqrt_nonneg _) (Gamma_pos_of_pos (by positivity)).le))
      (rpow_nonneg (by positivity) _)
  constructor
  · nlinarith
  · nlinarith

set_option maxHeartbeats 1500000 in
theorem endpoints : bracket (pdf 2) 4.30 ∧ bracket (pdf 4) 2.78 ∧
    bracket (pdf 10) 2.23 ∧ bracket (pdf 30) 2.04 := by
  refine ⟨test 2 0 ?_ ?_ _ ?_ ?_ ?_, test 4 1 ?_ ?_ _ ?_ ?_ ?_,
    test 10 4 ?_ ?_ _ ?_ ?_ ?_, test 30 14 ?_ ?_ _ ?_ ?_ ?_⟩ <;> norm_num [q,a]

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Even

