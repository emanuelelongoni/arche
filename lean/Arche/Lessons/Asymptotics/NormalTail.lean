import Mathlib
open Real Filter MeasureTheory Set
open scoped Topology
namespace Arche.Lessons.Asymptotics.NormalTail
noncomputable section
variable {x : ℝ}

def moment (x : ℝ) (k : ℕ) (t : ℝ) := t^k * exp (-(x*t))

lemma mint (hx : 0 < x) (k : ℕ) : IntegrableOn (moment x k) (Ioi 0) := by
  unfold moment
  simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (k : ℝ)) (by linarith) (p := 1) (by norm_num) hx

lemma mval (hx : 0 < x) (k : ℕ) :
    ∫ t in Ioi 0, moment x k t = k.factorial / x^(k+1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ)+1) (by positivity) hx
  rw [Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast] at h
  simpa [moment, div_eq_mul_inv, mul_comm] using h

def Q (x : ℝ) := ∫ t in Ioi x, exp (-t^2/2)
def E : ℕ → ℝ → ℝ
  | 0, y => exp (-y)
  | n+1, y => y^n / n.factorial - E n y

def A (x : ℝ) (n : ℕ) (s : ℝ) := E n (s^2/2) * exp (-(x*s))

lemma shift (x : ℝ) : Q x = exp (-x^2/2) * ∫ s in Ioi 0, A x 0 s := by
  have h := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding (fun t => exp (-t^2/2)) (Ioi x)
  rw [show (fun s => x+s) ⁻¹' Ioi x = Ioi 0 by ext; simp] at h
  unfold Q
  rw [← h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [A, E, ← exp_add]
  congr 1
  ring

lemma ec (n : ℕ) : Continuous (E n) := by
  induction n with
  | zero => simp only [show E 0 = fun y => exp (-y) by rfl]; fun_prop
  | succ n ih => exact ((continuous_id.pow n).div_const _).sub ih

lemma ed (n : ℕ) (y : ℝ) : HasDerivAt (E (n+1)) (E n y) y := by
  induction n with
  | zero =>
    change HasDerivAt (fun t => t^0 / (↑(0:ℕ).factorial : ℝ) - exp (-t)) (exp (-y)) y
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    simpa using ((hasDerivAt_id' y).neg.exp.const_sub 1)
  | succ n ih =>
    have h := (((hasDerivAt_id' y).fun_pow (n+1)).div_const (↑(n+1).factorial : ℝ)).sub ih
    have eq : E (n+1) y = ((↑(n+1) : ℝ) * y^(n+1-1) * 1) / (n+1).factorial - E n y := by
      rw [E, Nat.factorial_succ]
      push_cast
      field_simp
    rw [eq]
    exact h

lemma ep (n : ℕ) {y : ℝ} (hy : 0 < y) : 0 < E n y := by
  induction n generalizing y with
  | zero => exact exp_pos _
  | succ n ih =>
    have hz : E (n+1) 0 = 0 := by
      clear ih
      induction n with
      | zero => simp [E]
      | succ n hn => rw [E, hn]; simp
    have hi := (ec n).intervalIntegrable 0 y (μ := volume)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ed n t) hi
    rw [hz, sub_zero] at h
    rw [← h, intervalIntegral.integral_of_le hy.le]
    have hs : Ioc 0 y ⊆ Function.support (E n) := fun t ht => (ih ht.1).ne'
    apply (integral_pos_iff_support_of_nonneg_ae _ hi.1).mpr
    · rw [Measure.restrict_apply (ec n).isOpen_support.measurableSet,
        inter_eq_self_of_subset_right hs]
      simpa [Real.volume_Ioc] using hy
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (ih ht.1).le

def T (x : ℝ) (n : ℕ) := fun s => moment x (2*n) s / ((2:ℝ)^n * n.factorial)
def D (x : ℝ) (n : ℕ) := (↑(2*n-1).doubleFactorial : ℝ) / x^(2*n+1)

lemma splitA (x : ℝ) (n : ℕ) (s : ℝ) : A x n s = T x n s - A x (n+1) s := by
  simp only [A, E, T, moment, pow_mul, div_pow]
  ring

lemma ti (hx : 0 < x) (n : ℕ) : IntegrableOn (T x n) (Ioi 0) :=
  (mint hx (2*n)).div_const _

lemma tv (hx : 0 < x) (n : ℕ) : (∫ s in Ioi 0, T x n s) = D x n := by
  have he : (2*n).factorial = 2^n * n.factorial * (2*n-1).doubleFactorial := by
    cases n with
    | zero => rfl
    | succ k =>
      have h := Nat.factorial_eq_mul_doubleFactorial (2*(k+1)-1)
      rw [Nat.sub_add_cancel (by omega), Nat.doubleFactorial_two_mul] at h
      exact h
  unfold T D
  rw [integral_div, mval hx, he]
  push_cast
  field_simp

lemma ac (x : ℝ) (n : ℕ) : Continuous (A x n) :=
  ((ec n).comp (by fun_prop : Continuous (fun s : ℝ => s^2/2))).mul (by fun_prop)

lemma ap (x : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) : 0 < A x n s :=
  mul_pos (ep n (by positivity)) (exp_pos _)

lemma ai (hx : 0 < x) (n : ℕ) : IntegrableOn (A x n) (Ioi 0) := by
  apply (ti hx n).mono' (ac x n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_pos (ap x n hs), splitA]
  exact sub_le_self _ (ap x _ hs).le

def R (x : ℝ) (n : ℕ) := ∫ s in Ioi 0, A x n s

lemma rb (hx : 0 < x) (n : ℕ) : 0 < R x n ∧ R x n ≤ D x n := by
  constructor
  · have h : 0 ≤ᵐ[volume.restrict (Ioi 0)] A x n := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (ap x n hs).le
    rw [R, integral_pos_iff_support_of_nonneg_ae h (ai hx n),
      Measure.restrict_apply (ac x n).isOpen_support.measurableSet,
      inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support (A x n) from
        fun s hs => (ap x n hs).ne')]
    simp
  · rw [R, ← tv hx]
    apply integral_mono_ae (ai hx n) (ti hx n)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [splitA]
    exact sub_le_self _ (ap x _ hs).le

/-- x.ana.asymptotics.normal-tail.solution, signed remainder including N = 0. -/
theorem expansion (hx : 0 < x) (N : ℕ) :
    Q x = exp (-x^2/2) * ((∑ k ∈ Finset.range N, (-1 : ℝ)^k * D x k) + (-1)^N * R x N) ∧
    0 < R x N ∧ |(-1 : ℝ)^N * R x N| ≤ D x N := by
  refine ⟨?_, (rb hx N).1, by simpa [abs_mul, abs_of_pos (rb hx N).1] using (rb hx N).2⟩
  rw [shift]
  congr 1
  induction N with
  | zero => simp [R]
  | succ n ih =>
    have step : R x n = D x n - R x (n+1) := by
      rw [R, R, ← tv hx, ← integral_sub (ti hx n) (ai hx (n+1))]
      exact integral_congr_ae (Eventually.of_forall (splitA x n))
    rw [ih, step, Finset.sum_range_succ, pow_succ]
    ring

/-- x.ana.asymptotics.normal-tail.solution, strict comparisons. -/
theorem strictBounds (hx : 0 < x) :
    exp (-x^2/2) * (1/x - 1/x^3) < Q x ∧ Q x < exp (-x^2/2) * (1/x) := by
  have a := (expansion hx 1).1
  have b := (expansion hx 2).1
  norm_num [Finset.sum_range_succ, D, Nat.doubleFactorial] at a b
  constructor
  · rw [b]
    apply mul_lt_mul_of_pos_left _ (exp_pos _)
    simp only [one_div]
    linarith [(rb hx 2).1]
  · rw [a]
    apply mul_lt_mul_of_pos_left _ (exp_pos _)
    simp only [one_div]
    linarith [(rb hx 1).1]
end
end Arche.Lessons.Asymptotics.NormalTail
