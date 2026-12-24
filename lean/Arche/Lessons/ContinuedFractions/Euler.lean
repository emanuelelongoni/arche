import Arche.Lessons.ContinuedFractions.EverySequence

namespace Arche.Lessons.ContinuedFractions.Euler

open Filter Topology MeasureTheory
open Arche.Lessons.Approximation.ContinuedFraction
open EverySequence (P Q r)

noncomputable section

/-- The integrand `x^i (x-1)^j e^x / n!`. -/
def f (i j n : ℕ) (x : ℝ) : ℝ := x^i * (x-1)^j / n.factorial * Real.exp x

def A (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, f n n n x
def B (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, f (n+1) n n x
def C (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, f n (n+1) n x

lemma int (i j n : ℕ) : IntervalIntegrable (f i j n) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold f
  fun_prop

/-! Step 1: three relations between the integrals. -/

lemma relC (n : ℕ) : C n = B n - A n := by
  unfold A B C
  rw [← intervalIntegral.integral_sub (int _ _ _) (int _ _ _)]
  congr 1
  ext x
  unfold f
  ring

/-- The derivative of `x^(i+1) (x-1)^(j+1) e^x / n!`; its integral is zero. -/
lemma boundary (i j n : ℕ) :
    ∫ x in (0:ℝ)..1, (f (i+1) (j+1) n x + (i+1) * f i (j+1) n x + (j+1) * f (i+1) j n x) = 0 := by
  have d (x : ℝ) : HasDerivAt (f (i+1) (j+1) n)
      (f (i+1) (j+1) n x + (i+1) * f i (j+1) n x + (j+1) * f (i+1) j n x) x := by
    have h1 := (hasDerivAt_id' x).pow (i+1)
    have h2 := ((hasDerivAt_id' x).sub_const 1).pow (j+1)
    have h := ((h1.mul h2).div_const (n.factorial:ℝ)).mul (Real.hasDerivAt_exp x)
    refine h.congr_deriv ?_
    simp only [f, Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (((int _ _ _).add ((int _ _ _).const_mul _)).add ((int _ _ _).const_mul _))]
  simp [f]

lemma relA (n : ℕ) : A (n+1) = -B n - C n := by
  have h := boundary n n (n+1)
  have F : ((n+1).factorial:ℝ) = (n+1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have nz : (n.factorial:ℝ) ≠ 0 := by positivity
  have e : (fun x => f (n+1) (n+1) (n+1) x + (n+1) * f n (n+1) (n+1) x + (n+1) * f (n+1) n (n+1) x)
      = fun x => f (n+1) (n+1) (n+1) x + f n (n+1) n x + f (n+1) n n x := by
    ext x
    unfold f
    rw [F]
    field_simp
  rw [e, intervalIntegral.integral_add ((int _ _ _).add (int _ _ _)) (int _ _ _),
    intervalIntegral.integral_add (int _ _ _) (int _ _ _)] at h
  change A (n+1) + C n + B n = 0 at h
  linarith

lemma relSecond (n : ℕ) : C (n+1) + (2*(n+1)+1) * A (n+1) - C n = 0 := by
  have h := boundary n (n+1) (n+1)
  have F : ((n+1).factorial:ℝ) = (n+1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have nz : (n.factorial:ℝ) ≠ 0 := by positivity
  have e : (fun x => f (n+1) (n+1+1) (n+1) x + (n+1) * f n (n+1+1) (n+1) x +
      (((n+1:ℕ):ℝ)+1) * f (n+1) (n+1) (n+1) x)
      = fun x => f (n+1) (n+1+1) (n+1) x + (2*(n+1)+1) * f (n+1) (n+1) (n+1) x
        - f n (n+1) n x := by
    ext x
    unfold f
    rw [F]
    push_cast
    field_simp
    ring
  rw [e, intervalIntegral.integral_sub ((int _ _ _).add ((int _ _ _).const_mul _)) (int _ _ _),
    intervalIntegral.integral_add (int _ _ _) ((int _ _ _).const_mul _),
    intervalIntegral.integral_const_mul] at h
  exact h

lemma relB (n : ℕ) : B (n+1) = -(2*(n+1)) * A (n+1) + C n := by
  linarith [relSecond n, relC (n+1)]

/-! Step 2: the integrals are the errors. -/

/-- The digits of the claim. -/
def s (k : ℕ) : ℤ := if k = 0 then 2 else if k % 3 = 2 then 2 * ((k+1)/3 : ℕ) else 1

lemma s1 (n : ℕ) : s (3*n+1) = 1 := by
  unfold s; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
lemma s2 (n : ℕ) : s (3*n+2) = 2*(n+1) := by
  unfold s
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (3*n+2+1)/3 = n+1 by omega]
  push_cast; rfl
lemma s3 (n : ℕ) : s (3*n+3) = 1 := by
  unfold s; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma s_pos (k : ℕ) : 1 ≤ s (k+1) := by
  unfold s
  rw [ite_eq_right (by omega)]
  split_ifs <;> omega

/-- `D k` stores the number `D_{k-1} = q_{k-1} e - p_{k-1}`. -/
def D (k : ℕ) : ℝ := Q s k * Real.exp 1 - P s k

lemma D_rec (k : ℕ) : D (k+2) = s (k+1) * D (k+1) + D k := by
  unfold D
  rw [P, Q]
  push_cast
  ring

lemma A_zero : A 0 = Real.exp 1 - 1 := by simp [A, f]

lemma B_zero : B 0 = 1 := by
  have d (x : ℝ) : HasDerivAt (fun x => (x-1) * Real.exp x) (f 1 0 0 x) x := by
    refine (((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_exp x)).congr_deriv ?_
    simp [f]
    ring
  unfold B
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (int _ _ _)]
  simp

theorem errors (n : ℕ) :
    D (3*n) = -B n ∧ D (3*n+1) = -C n ∧ D (3*n+2) = A (n+1) := by
  have next (n : ℕ) (h : D (3*n) = -B n ∧ D (3*n+1) = -C n) : D (3*n+2) = A (n+1) := by
    rw [D_rec, s1, h.1, h.2, relA]
    push_cast
    ring
  have main (n : ℕ) : D (3*n) = -B n ∧ D (3*n+1) = -C n := by
    induction n with
    | zero =>
      rw [relC, A_zero, B_zero]
      constructor
      · simp [D, P, Q]
      · simp [D, P, Q, s]
        ring
    | succ n ih =>
      have a := next n ih
      have b : D (3*(n+1)) = -B (n+1) := by
        change D (3*n+1+2) = _
        rw [D_rec, s2, a, ih.2, relB]
        push_cast
        ring
      refine ⟨b, ?_⟩
      change D (3*n+2+2) = _
      rw [D_rec, s3, show D (3*n+2+1) = -B (n+1) from b, a, relC]
      push_cast
      ring
  exact ⟨(main n).1, (main n).2, next n (main n)⟩

/-! Step 3: the fractions converge to e. -/

lemma bound (i j n : ℕ) :
    |∫ x in (0:ℝ)..1, f i j n x| ≤ Real.exp 1 / n.factorial := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := f i j n) (C := Real.exp 1 / n.factorial) (fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have x1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have x2 : |x-1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have nf : (0:ℝ) < n.factorial := by positivity
      have m : |x|^i * |x-1|^j ≤ 1 := by
        simpa using mul_le_mul (pow_le_one₀ (n := i) (abs_nonneg x) x1)
          (pow_le_one₀ (n := j) (abs_nonneg (x-1)) x2) (by positivity) zero_le_one
      unfold f
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, Real.abs_exp,
        abs_of_pos nf, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ nf.le
      calc |x|^i * |x-1|^j * Real.exp x ≤ 1 * Real.exp 1 :=
            mul_le_mul m (Real.exp_le_exp.mpr hx.2) (Real.exp_pos _).le zero_le_one
        _ = Real.exp 1 := one_mul _)
  simpa using h

lemma D_bound (k : ℕ) : |D k| ≤ Real.exp 1 / (k/3).factorial := by
  have H := errors (k/3)
  rcases (by omega : k = 3*(k/3) ∨ k = 3*(k/3)+1 ∨ k = 3*(k/3)+2) with h | h | h
  · conv => lhs; rw [h, H.1, abs_neg]
    exact bound _ _ _
  · conv => lhs; rw [h, H.2.1, abs_neg]
    exact bound _ _ _
  · conv => lhs; rw [h, H.2.2]
    refine (bound _ _ _).trans ?_
    gcongr
    omega

lemma D_zero : Tendsto D atTop (𝓝 0) := by
  have t : Tendsto (fun k : ℕ => (((k/3).factorial : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((tendsto_atTop_mono Nat.self_le_factorial tendsto_id).comp (Nat.tendsto_div_const_atTop (by norm_num)))
  exact squeeze_zero_norm D_bound (t.const_div_atTop _)

theorem converges : Tendsto (r s) atTop (𝓝 (Real.exp 1)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have z := (D_zero.comp (tendsto_add_atTop_nat 1)).abs
  rw [abs_zero] at z
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) z
  have q0 := EverySequence.Qr s_pos k
  have q1 : (1:ℝ) ≤ Q s (k+1) := by exact_mod_cast (EverySequence.Q_pos s_pos k).2
  have E : Real.exp 1 - r s k = D (k+1) / Q s (k+1) := by
    unfold r D
    field_simp
  rw [dist_comm, Real.dist_eq, E, abs_div, abs_of_pos q0]
  exact div_le_self (abs_nonneg _) q1

/-- nt.continued-fractions.e.proof. The number e, which is the sum of the reciprocal factorials,
is irrational, and its partial quotients are 2 and then the blocks 1, 2m, 1 for m ≥ 1. -/
theorem euler : Real.exp 1 = ∑' k : ℕ, 1 / (k.factorial : ℝ) ∧ Irrational (Real.exp 1) ∧
    a (Real.exp 1) 0 = 2 ∧ ∀ m : ℕ, 1 ≤ m →
      a (Real.exp 1) (3*m-2) = 1 ∧ a (Real.exp 1) (3*m-1) = 2*m ∧ a (Real.exp 1) (3*m) = 1 := by
  obtain ⟨I, d⟩ := EverySequence.of_limit s_pos converges
  refine ⟨?_, I, d 0, ?_⟩
  · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp
  · rintro (_|n) hm
    · omega
    · rw [show 3*(n+1)-2 = 3*n+1 by omega, show 3*(n+1)-1 = 3*n+2 by omega,
        show 3*(n+1) = 3*n+3 by omega, d, d, d, s1, s2, s3]
      push_cast
      simp

end
end Arche.Lessons.ContinuedFractions.Euler
