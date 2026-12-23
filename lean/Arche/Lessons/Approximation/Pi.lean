import Mathlib

namespace Arche.Lessons.Approximation.Pi

open Polynomial Real Filter
noncomputable section

-- Keep the numerator over the integers and divide only at evaluation.
private def P (a b : ℤ) (n : ℕ) : ℝ[X] :=
  (X^n * (C a - C b * X)^n : ℤ[X]).map (Int.castRingHom ℝ)

private def D (p : ℝ[X]) (n k : ℕ) (x : ℝ) :=
  eval x (derivative^[k] p) / (n.factorial:ℝ)

private lemma nextD (p : ℝ[X]) (n k : ℕ) (x : ℝ) :
    HasDerivAt (D p n k) (D p n (k+1) x) x := by
  unfold D
  rw [Function.iterate_succ_apply']
  exact ((derivative^[k] p).hasDerivAt x).div_const _

private lemma formula (a b : ℤ) (n : ℕ) (x : ℝ) :
    D (P a b n) n 0 x = x^n*((a:ℝ)-b*x)^n / n.factorial := by
  simp [D,P]

private lemma degreeBound (a b : ℤ) (n : ℕ) : (P a b n).natDegree ≤ 2*n := by
  unfold P
  apply natDegree_map_le.trans
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow,natDegree_pow]
  have h : (C a - C b * X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) (natDegree_mul_le.trans (by simp))
  nlinarith

private lemma atZero (a b : ℤ) (n k : ℕ) : ∃ z : ℤ, D (P a b n) n k 0 = z := by
  unfold D
  rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,
    nsmul_eq_mul,P,coeff_map,coeff_X_pow_mul']
  split_ifs with h
  · obtain ⟨d,hd⟩ := Nat.factorial_dvd_factorial h
    refine ⟨(d:ℤ)*((C a - C b * X)^n).coeff (k-n),?_⟩
    rw [hd]; simp only [Int.coe_castRingHom]; push_cast; field_simp
  exact ⟨0,by simp⟩

private lemma reflection (a b : ℤ) (h : (b:ℝ)*π = a) (n k : ℕ) (x : ℝ) :
    D (P a b n) n k (π-x) = (-1:ℝ)^k * D (P a b n) n k x := by
  induction k generalizing x with
  | zero =>
    rw [formula,formula,show (a:ℝ)-b*(π-x) = b*x by linarith,
      show (a:ℝ)-b*x = b*(π-x) by linarith,mul_pow,mul_pow]
    ring
  | succ k ih =>
    let p := P a b n
    have lhs := (nextD p n k (π-x)).comp x ((hasDerivAt_id' x).const_sub π)
    have rhs := (nextD p n k x).const_mul ((-1:ℝ)^k)
    have f : D p n k ∘ (fun y : ℝ => π-y) = fun y => (-1:ℝ)^k * D p n k y :=
      funext ih
    rw [f] at lhs
    have e := lhs.unique rhs
    rw [pow_succ]
    unfold p at e
    linarith

-- F p n k m starts at derivative k and takes m alternating terms.
private def F (p : ℝ[X]) (n k : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | m+1 => fun x => D p n k x - F p n (k+2) m x

private lemma endpoint (p : ℝ[X]) (n : ℕ) (x : ℝ)
    (h : ∀ k, ∃ z : ℤ, D p n k x = z) (k m : ℕ) :
    ∃ z : ℤ, F p n k m x = z := by
  induction m generalizing k with
  | zero => exact ⟨0,by simp [F]⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := h k
    obtain ⟨w,hw⟩ := ih (k+2)
    exact ⟨z-w,by simp [F,hz,hw]⟩

private lemma nextF (p : ℝ[X]) (n k m : ℕ) (x : ℝ) :
    HasDerivAt (F p n k m) (F p n (k+1) m x) x := by
  induction m generalizing k with
  | zero => exact hasDerivAt_const _ _
  | succ m ih =>
    rw [F,F]
    exact (nextD p n k x).sub (ih (k+2))

private lemma cancelF (p : ℝ[X]) (n k m : ℕ) (x : ℝ)
    (h : p.natDegree < k+2*m) :
    F p n k m x + F p n (k+2) m x = D p n k x := by
  induction m generalizing k with
  | zero =>
    have hk : p.natDegree < k := by omega
    simp [F,D,iterate_derivative_eq_zero hk]
  | succ m ih =>
    rw [F,F]
    linarith [ih (k+2) (by omega)]

private lemma primitive (p : ℝ[X]) (n : ℕ) (hd : p.natDegree ≤ 2*n) (x : ℝ) :
    HasDerivAt (fun y => F p n 1 (n+1) y * sin y - F p n 0 (n+1) y * cos y)
      (D p n 0 x * sin x) x := by
  have t := ((nextF p n 1 (n+1) x).mul (hasDerivAt_sin x)).sub
    ((nextF p n 0 (n+1) x).mul (hasDerivAt_cos x))
  rw [← cancelF p n 0 (n+1) x (by omega)]
  convert t using 1
  simp
  ring

private lemma cont (p : ℝ[X]) (n : ℕ) : Continuous (fun x => D p n 0 x * sin x) :=
  (continuous_iff_continuousAt.mpr fun x => (nextD p n 0 x).continuousAt).mul continuous_sin

private lemma integralInteger (a b : ℤ) (h : (b:ℝ)*π = a) (n : ℕ) :
    ∃ z : ℤ, (∫ x in (0:ℝ)..π, D (P a b n) n 0 x * sin x) = z := by
  let p := P a b n
  have atPi (k : ℕ) : ∃ z : ℤ, D p n k π = z := by
    obtain ⟨z,hz⟩ := atZero a b n k
    refine ⟨(-1)^k*z,?_⟩
    simpa [p,hz] using reflection a b h n k 0
  obtain ⟨i,hi⟩ := endpoint p n π atPi 0 (n+1)
  obtain ⟨j,hj⟩ := endpoint p n 0 (atZero a b n) 0 (n+1)
  refine ⟨i+j,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primitive p n (degreeBound a b n) x) ((cont p n).intervalIntegrable _ _)]
  simp [hi,hj]

private lemma bounds (a b : ℤ) (hb : (0:ℝ) < b) (h : (b:ℝ)*π = a) (n : ℕ) :
    0 < (∫ x in (0:ℝ)..π, D (P a b n) n 0 x * sin x) ∧
    (∫ x in (0:ℝ)..π, D (P a b n) n 0 x * sin x) ≤
      π * ((π*a)^n / n.factorial) := by
  have ha : (0:ℝ) < a := h ▸ mul_pos hb pi_pos
  have lower (x : ℝ) (hx : x ≤ π) : 0 ≤ (a:ℝ)-b*x :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hx hb.le).trans_eq h)
  have hc := cont (P a b n) n
  constructor
  · apply intervalIntegral.integral_pos pi_pos hc.continuousOn
    · rintro x ⟨hl,hu⟩
      rw [formula]
      exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hl.le _)
        (pow_nonneg (lower x hu) _)) (by positivity)) (sin_nonneg_of_nonneg_of_le_pi hl.le hu)
    obtain ⟨x,hl,hu⟩ := exists_between pi_pos
    refine ⟨x,⟨hl.le,hu.le⟩,?_⟩
    rw [formula]
    have hx : 0 < (a:ℝ)-b*x :=
      sub_pos.mpr ((mul_lt_mul_of_pos_left hu hb).trans_eq h)
    exact mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi hl hu)
  let c := (π*a)^n / (n.factorial:ℝ)
  have ub (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) π) :
      D (P a b n) n 0 x * sin x ≤ c := by
    obtain ⟨hl,hu⟩ := hx
    rw [formula,← mul_pow]
    have nn := mul_nonneg hl (lower x hu)
    apply le_trans (mul_le_of_le_one_right (by positivity) (sin_le_one x))
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ nn
    exact mul_le_mul hu (sub_le_self _ (mul_nonneg hb.le hl)) (lower x hu) pi_pos.le
  have t := intervalIntegral.integral_mono_on pi_pos.le (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ => c)
      MeasureTheory.volume 0 π) ub
  simpa [c,mul_div_assoc] using t

/-- nt.approx.pi.proof. A symmetric polynomial gives an integral strictly between
two consecutive integers if pi has a denominator. -/
theorem piIrrational : Irrational π := by
  rintro ⟨r,hr⟩
  let a := r.num
  let b : ℤ := r.den
  have hb : (0:ℝ) < b := by unfold b; exact_mod_cast r.den_pos
  have h : (b:ℝ)*π = a := by
    unfold b a; rw [← hr]; exact_mod_cast r.den_mul_eq_num
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop (π*a)).const_mul π
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const (by simp : π * (0:ℝ) < 1)).exists
  obtain ⟨z,hz⟩ := integralInteger a b h n
  obtain ⟨lo,up⟩ := bounds a b hb h n
  rw [hz] at lo up
  have zp : 0 < z := by exact_mod_cast lo
  have zu : z < 1 := by exact_mod_cast up.trans_lt hn
  omega

end
end Arche.Lessons.Approximation.Pi
