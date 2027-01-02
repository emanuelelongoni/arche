import Arche.Lessons.Next.N5GoodFractions.Quotients
import Arche.Lessons.NumberFieldUnits.Periodic

/-! The partial quotients of `coth (1/s)`, by integrals that satisfy the recursion of Euclid's
algorithm. -/

namespace Arche.Lessons.Next.N5GoodFractions.Coth

open MeasureTheory Filter Topology
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions

noncomputable section

/-- The integral `J_n` of `(1-t²)^n e^{ct}` from `-1` to `1`. -/
def J (c : ℝ) (n : ℕ) : ℝ := ∫ t in (-1:ℝ)..1, (1-t^2)^n * Real.exp (c*t)

/-- The numbers `K_n` for `n ≥ 0`. -/
def K (c : ℝ) (n : ℕ) : ℝ := c^n / (2^n * n.factorial) * J c n

lemma int (c : ℝ) (n : ℕ) :
    IntervalIntegrable (fun t => (1-t^2)^n * Real.exp (c*t)) volume (-1) 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

lemma J_pos (c : ℝ) (n : ℕ) : 0 < J c n := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (int c n) _ (by norm_num)
  intro t ht
  have : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2]
  positivity

lemma K_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < K c n := by
  have := J_pos c n
  unfold K
  positivity

lemma dexp (c t : ℝ) : HasDerivAt (fun t => Real.exp (c*t)) (Real.exp (c*t) * c) t := by
  simpa using ((hasDerivAt_id' t).const_mul c).exp

lemma dw (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (1-t^2)^(n+1)) (-2*(n+1)*t*(1-t^2)^n) t := by
  refine ((((hasDerivAt_id' t).pow 2).const_sub 1).pow (n+1)).congr_deriv ?_
  simp only [Nat.add_sub_cancel, Pi.pow_apply]
  push_cast
  ring

/-! Step 1: three neighbouring integrals. -/

lemma J_zero (c : ℝ) : c * J c 0 = 2 * Real.sinh c := by
  have d (t : ℝ) : HasDerivAt (fun t => Real.exp (c*t)) (c * ((1-t^2)^0 * Real.exp (c*t))) t :=
    (dexp c t).congr_deriv (by ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((int c 0).const_mul c)
  rw [intervalIntegral.integral_const_mul] at h
  rw [J, h, Real.sinh_eq]
  ring_nf

/-- Integrating by parts twice, for `(1-t²)`: here the first derivative does not vanish at `±1`. -/
lemma J_one (c : ℝ) : c^2 * J c 1 = 4 * Real.cosh c - 2 * J c 0 := by
  have d (t : ℝ) : HasDerivAt (fun t => (-2*t - c*(1-t^2)) * Real.exp (c*t))
      (-2 * ((1-t^2)^0 * Real.exp (c*t)) - c^2 * ((1-t^2)^1 * Real.exp (c*t))) t := by
    have h1 := ((hasDerivAt_id' t).const_mul (-2)).sub
      ((((hasDerivAt_id' t).pow 2).const_sub 1).const_mul c)
    refine (h1.mul (dexp c t)).congr_deriv ?_
    simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (((int c 0).const_mul (-2)).sub ((int c 1).const_mul (c^2)))
  rw [intervalIntegral.integral_sub ((int c 0).const_mul _) ((int c 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  change -2 * J c 0 - c^2 * J c 1 = _ at h
  rw [Real.cosh_eq]
  ring_nf at h ⊢
  linarith

/-- Integrating by parts twice, for `(1-t²)^(n+2)`: this function and its derivative are zero at
`±1`. -/
lemma J_next (c : ℝ) (n : ℕ) :
    c^2 * J c (n+2) = 4*(n+1)*(n+2) * J c n - 2*(n+2)*(2*n+3) * J c (n+1) := by
  have d (t : ℝ) : HasDerivAt
      (fun t => (-2*((n+1:ℕ)+1)*t*(1-t^2)^(n+1) - c*(1-t^2)^(n+2)) * Real.exp (c*t))
      (4*(n+1)*(n+2) * ((1-t^2)^n * Real.exp (c*t))
        - 2*(n+2)*(2*n+3) * ((1-t^2)^(n+1) * Real.exp (c*t))
        - c^2 * ((1-t^2)^(n+2) * Real.exp (c*t))) t := by
    have h1 := (((hasDerivAt_id' t).const_mul (-2*(((n+1:ℕ):ℝ)+1))).mul (dw n t)).sub
      ((dw (n+1) t).const_mul c)
    refine (h1.mul (dexp c t)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((((int c n).const_mul _).sub ((int c (n+1)).const_mul _)).sub ((int c (n+2)).const_mul _))
  rw [intervalIntegral.integral_sub (((int c n).const_mul _).sub ((int c (n+1)).const_mul _))
      ((int c (n+2)).const_mul _),
    intervalIntegral.integral_sub ((int c n).const_mul _) ((int c (n+1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  change 4*(n+1)*(n+2) * J c n - 2*(n+2)*(2*n+3) * J c (n+1) - c^2 * J c (n+2) = _ at h
  norm_num at h
  linarith

/-- The recursion for `n = 0`, with `K_{-1} = 2 s cosh (1/s)`. -/
lemma rec_zero {s : ℝ} (hs : 0 < s) :
    2*s*Real.cosh (1/s) = s * K (1/s) 0 + K (1/s) 1 := by
  have h1 := J_one (1/s)
  simp only [K, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  field_simp at h1 ⊢
  linarith

/-- The recursion for `n + 1`. -/
lemma rec_succ {s : ℝ} (hs : 0 < s) (n : ℕ) :
    K (1/s) n = (2*(n+1:ℕ)+1) * s * K (1/s) (n+1) + K (1/s) (n+2) := by
  have h := J_next (1/s) n
  have f : (n.factorial:ℝ) ≠ 0 := by positivity
  simp only [K, Nat.factorial_succ]
  push_cast
  have p : (1/s)^(n+1) = (1/s)^n * (1/s) := pow_succ _ _
  have q : (1/s)^(n+2) * J (1/s) (n+2) = (1/s)^n * ((1/s)^2 * J (1/s) (n+2)) := by ring
  have E : (1/s)^(n+2) / (2^(n+2) * ((n+1+1) * ((n+1) * (n.factorial:ℝ)))) * J (1/s) (n+2)
      = ((1/s)^n * ((1/s)^2 * J (1/s) (n+2))) / (2^(n+2) * ((n+1+1) * ((n+1) * n.factorial))) := by
    rw [← q]; ring
  rw [E, h, p, pow_succ 2 (n+1), pow_succ 2 n]
  generalize (1/s)^n = y
  field_simp
  ring

/-! Step 2: the digits. -/

/-- The quotients `x_n = K_{n-1} / K_n`. -/
def X (s : ℝ) : ℕ → ℝ
  | 0 => Real.coth (1/s)
  | n+1 => K (1/s) n / K (1/s) (n+1)

lemma X_zero {s : ℝ} (hs : 0 < s) : X s 0 = 2*s*Real.cosh (1/s) / K (1/s) 0 := by
  have h := J_zero (1/s)
  have S : 0 < Real.sinh (1/s) := Real.sinh_pos_iff.mpr (by positivity)
  have : K (1/s) 0 = 2*s*Real.sinh (1/s) := by
    simp only [K, pow_zero, Nat.factorial_zero, Nat.cast_one]
    field_simp at h ⊢
    linarith
  rw [this, X, Real.coth_eq_cosh_div_sinh]
  field_simp

lemma X_step {s : ℝ} (hs : 0 < s) (n : ℕ) : X s n = (2*n+1)*s + 1 / X s (n+1) := by
  have P := K_pos (one_div_pos.mpr hs)
  cases n with
  | zero =>
    have := P 0
    rw [X_zero hs, rec_zero hs, X, one_div_div]
    field_simp
    push_cast
    ring
  | succ n =>
    have := P (n+1)
    rw [X, rec_succ hs n, X, one_div_div]
    field_simp

lemma X_large {s : ℝ} (hs : 1 ≤ s) (n : ℕ) : 1 < X s n := by
  have s0 : 0 < s := by linarith
  have P := K_pos (one_div_pos.mpr s0)
  have : 0 < 1 / X s (n+1) := one_div_pos.mpr (div_pos (P n) (P (n+1)))
  rw [X_step s0]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) s0.le]

theorem digits {s : ℕ} (hs : 1 ≤ s) : Irrational (Real.coth (1/s)) ∧
    ∀ n, a (Real.coth (1/s)) n = (2*n+1)*s := by
  have S : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h := Quotients.chain (X := X s) (s := fun n => (2*n+1)*s)
    (fun n => by rw [X_step (by linarith) n]; push_cast; rfl) (fun n => X_large S (n+1))
  exact ⟨h.1, fun n => (h.2 n).2⟩

/-! Step 3: irrational and not quadratic. -/

/-- A root of a quadratic polynomial with integer coefficients. -/
def Quadratic (x : ℝ) : Prop := ∃ A B C : ℤ, A ≠ 0 ∧ (A:ℝ)*x^2 + B*x + C = 0

theorem not_quadratic {s : ℕ} (hs : 1 ≤ s) : ¬ Quadratic (Real.coth (1/s)) := by
  rintro ⟨A, B, C, hA, e⟩
  obtain ⟨I, d⟩ := digits hs
  obtain ⟨l, hl, k, H⟩ := (NumberFieldUnits.Periodic.certificate I).1.mpr ⟨A, B, C, hA, e⟩
  have := H k le_rfl
  rw [d, d] at this
  have s0 : (s:ℤ) ≠ 0 := by omega
  have := mul_right_cancel₀ s0 this
  push_cast at this
  omega

lemma coth_exp {s : ℝ} (hs : 0 < s) :
    Real.coth (1/s) = (Real.exp (2/s) + 1) / (Real.exp (2/s) - 1) := by
  have E : Real.exp (2/s) = Real.exp (1/s) * Real.exp (1/s) := by
    rw [← Real.exp_add]; congr 1; ring
  have p := Real.exp_pos (1/s)
  have g : 1 < Real.exp (1/s) := Real.one_lt_exp_iff.mpr (by positivity)
  have n1 : Real.exp (1/s) * Real.exp (1/s) - 1 ≠ 0 := by nlinarith
  rw [Real.coth_eq_cosh_div_sinh, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, E]
  have n2 : Real.exp (1/s) - (Real.exp (1/s))⁻¹ ≠ 0 := by
    have : (Real.exp (1/s))⁻¹ < 1 := inv_lt_one_of_one_lt₀ g
    linarith
  field_simp

/-- If `y` is rational or quadratic, so is `(y+1)/(y-1)`. -/
lemma pull {y : ℝ} (hy : y ≠ 1) (I : Irrational ((y+1)/(y-1))) (N : ¬ Quadratic ((y+1)/(y-1))) :
    Irrational y ∧ ¬ Quadratic y := by
  have y1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy
  constructor
  · rintro ⟨r, rfl⟩
    exact I ⟨(r+1)/(r-1), by push_cast; rfl⟩
  · rintro ⟨A, B, C, hA, e⟩
    set x := (y+1)/(y-1) with hx
    have q : ((A+B+C : ℤ) : ℝ)*x^2 + ((2*(A-C) : ℤ) : ℝ)*x + ((A-B+C : ℤ) : ℝ) = 0 := by
      rw [hx]; push_cast; field_simp; linear_combination 4*e
    by_cases h0 : A+B+C = 0
    · rw [h0, Int.cast_zero, zero_mul, zero_add] at q
      by_cases h1 : 2*(A-C) = 0
      · rw [h1, Int.cast_zero, zero_mul, zero_add] at q
        have h2 : A-B+C = 0 := by exact_mod_cast q
        omega
      · have h1' : ((2*(A-C) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h1
        refine I ⟨-(A-B+C : ℤ)/(2*(A-C) : ℤ), ?_⟩
        rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff h1']
        linarith
    · exact N ⟨_, _, _, h0, q⟩

/-- nt.good-fractions.coth.proof. For every integer `s ≥ 1` the number `coth (1/s)` is
`(e^{2/s}+1)/(e^{2/s}-1)`, it is irrational, its partial quotients are `s, 3s, 5s, …`, so its
convergents tend to it, and it is no root of a quadratic polynomial with integer coefficients.
Then the two examples, and the same for `e` and `e²`. -/
theorem coth :
    (∀ s : ℕ, 1 ≤ s →
      Real.coth (1/s) = (Real.exp (2/s) + 1) / (Real.exp (2/s) - 1) ∧
      Irrational (Real.coth (1/s)) ∧ (∀ n, a (Real.coth (1/s)) n = (2*n+1)*s) ∧
      Tendsto (EverySequence.r fun n => (2*n+1)*s) atTop (𝓝 (Real.coth (1/s))) ∧
      ¬ Quadratic (Real.coth (1/s))) ∧
    (∀ n, a ((Real.exp 1 + 1)/(Real.exp 1 - 1)) n = 4*n+2) ∧
    (∀ n, a ((Real.exp 2 + 1)/(Real.exp 2 - 1)) n = 2*n+1) ∧
    (Irrational (Real.exp 1) ∧ ¬ Quadratic (Real.exp 1)) ∧
    (Irrational (Real.exp 2) ∧ ¬ Quadratic (Real.exp 2)) := by
  have E1 : Real.coth (1/(2:ℕ)) = (Real.exp 1 + 1)/(Real.exp 1 - 1) := by
    rw [coth_exp (by norm_num)]; norm_num
  have E2 : Real.coth (1/(1:ℕ)) = (Real.exp 2 + 1)/(Real.exp 2 - 1) := by
    rw [coth_exp (by norm_num)]; norm_num
  have g (x : ℝ) (hx : 0 < x) : Real.exp x ≠ 1 := (Real.one_lt_exp_iff.mpr hx).ne'
  refine ⟨fun s hs => ?_, fun n => ?_, fun n => ?_, ?_, ?_⟩
  · obtain ⟨I, d⟩ := digits hs
    refine ⟨coth_exp (by exact_mod_cast hs), I, d, ?_, not_quadratic hs⟩
    have := EverySequence.to_number I
    rwa [funext d] at this
  · rw [← E1, (digits (s := 2) (by norm_num)).2]; push_cast; ring
  · rw [← E2, (digits (s := 1) le_rfl).2]; push_cast; ring
  · exact pull (g 1 one_pos) (E1 ▸ (digits (s := 2) (by norm_num)).1)
      (E1 ▸ not_quadratic (s := 2) (by norm_num))
  · exact pull (g 2 two_pos) (E2 ▸ (digits (s := 1) le_rfl).1)
      (E2 ▸ not_quadratic (s := 1) le_rfl)

end
end Arche.Lessons.Next.N5GoodFractions.Coth
