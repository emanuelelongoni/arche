import Arche.Lessons.FourierPointwise.Kernel

open MeasureTheory Filter Topology
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierPointwise.FejerPolynomials
open Shared Kernel

/-! Step 1: bounded polynomials with a large partial sum. -/

/-- Fejér's polynomial `e^{4πinx} ∑ (e^{-2πikx} - e^{2πikx}) / k`. -/
def Q (n : ℕ) (x : ℝ) : ℂ :=
  wave (2 * n) x * ∑ k ∈ Finset.range n, (wave (-(k + 1)) x - wave (k + 1) x) / (k + 1)

@[fun_prop] lemma Q_cont (n : ℕ) : Continuous (Q n) := by unfold Q; fun_prop

lemma Q_per (n : ℕ) : Function.Periodic (Q n) 1 := fun x => by simp only [Q, wave_per _ x]

lemma Q_zero (n : ℕ) : Q n 0 = 0 := by simp [Q]

/-- The sum is `-2i` times the sine sum of part (d) of the kernel theorem. -/
lemma Q_bound (n : ℕ) (x : ℝ) : ‖Q n x‖ ≤ 2 * π := by
  have e : ∑ k ∈ Finset.range n, (wave (-(k + 1)) x - wave (k + 1) x) / ((k:ℂ) + 1) =
      -2 * Complex.I * (sines n x : ℂ) := by
    unfold sines
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [wave_trig]
    push_cast
    rw [show (2 * π * -((k:ℂ) + 1) * x : ℂ) = -(2*π*(k+1)*x) by ring, Complex.cos_neg,
      Complex.sin_neg]
    ring
  rw [Q, norm_mul, wave_norm, one_mul, e, norm_mul, norm_mul, Complex.norm_real, norm_neg,
    Complex.norm_I, mul_one, Complex.norm_ofNat, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (sines_bound n x) (by norm_num)

lemma coeff_wave (m n : ℤ) : coeff (wave m) n = if m = n then 1 else 0 := by
  unfold coeff
  simp only [wave_mul, wave_mean]
  exact if_congr (by omega) rfl rfl

/-- A partial sum keeps or deletes a wave. -/
lemma S_wave (m : ℕ) (N : ℕ) : S (wave m) N 0 = if m ≤ N then 1 else 0 := by
  unfold S
  simp only [coeff_wave, wave_at, mul_one, Finset.sum_ite_eq, Finset.mem_Icc]
  exact if_congr (by omega) rfl rfl

lemma S_sub {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (N : ℕ) (x : ℝ) : S (fun y => f y - g y) N x = S f N x - S g N x := by
  unfold S
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← sub_mul]; congr 1
  unfold coeff
  rw [← intervalIntegral.integral_sub (hf.mul_continuousOn (by fun_prop))
    (hg.mul_continuousOn (by fun_prop))]
  simp only [sub_mul]

lemma S_smul (c : ℂ) (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : S (fun y => c * f y) N x = c * S f N x := by
  unfold S coeff
  simp only [mul_assoc, intervalIntegral.integral_const_mul, Finset.mul_sum]

lemma S_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) (N : ℕ) (x : ℝ) :
    S (fun y => ∑ i ∈ s, f i y) N x = ∑ i ∈ s, S (f i) N x := by
  unfold S coeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_finsetSum fun i hi => (hf i hi).mul_continuousOn (by fun_prop),
    Finset.sum_mul]

/-- The frequencies are `2n - k` and `2n + k` with `1 ≤ k ≤ n`. -/
lemma S_Q (n N : ℕ) : S (Q n) N 0 = ∑ k ∈ Finset.range n, (1 / ((k:ℂ) + 1)) *
    ((if 2 * n - (k + 1) ≤ N then 1 else 0) - (if 2 * n + (k + 1) ≤ N then 1 else 0)) := by
  have e : Q n = fun x => ∑ k ∈ Finset.range n, (1 / ((k:ℂ) + 1)) *
      (wave ((2 * n - (k + 1) : ℕ) : ℤ) x - wave ((2 * n + (k + 1) : ℕ) : ℤ) x) := by
    funext x
    rw [Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.mp hk
    rw [mul_div_assoc', mul_sub, wave_mul, wave_mul,
      show (2 * (n:ℤ) + -((k:ℤ) + 1)) = ((2 * n - (k + 1) : ℕ) : ℤ) by omega,
      show (2 * (n:ℤ) + ((k:ℤ) + 1)) = ((2 * n + (k + 1) : ℕ) : ℤ) by omega]
    ring
  have i (m : ℤ) : IntervalIntegrable (wave m) volume 0 1 := (wave_cont m).intervalIntegrable _ _
  rw [e, S_sum _ _ fun k _ => ((i _).sub (i _)).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [S_smul, S_sub (i _) (i _), S_wave, S_wave]

/-- The harmonic sum. -/
def H (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1)

lemma S_middle (n : ℕ) : S (Q n) (2 * n) 0 = H n := by
  rw [S_Q, H]; push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]; ring

lemma S_all {n N : ℕ} (h : 3 * n ≤ N) : S (Q n) N 0 = Q n 0 := by
  rw [S_Q, Q_zero]
  refine Finset.sum_eq_zero fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]; ring

lemma S_none {n N : ℕ} (h : N < n) : S (Q n) N 0 = 0 := by
  rw [S_Q]
  refine Finset.sum_eq_zero fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring

lemma H_log (n : ℕ) (hn : 0 < n) : Real.log n ≤ H n := by
  have h := log_add_one_le_harmonic n
  have e : ((harmonic n : ℚ) : ℝ) = H n := by simp [harmonic, H]
  rw [e] at h
  exact (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast n.le_succ)).trans h

/-! Step 2: the function. -/

/-- The sequence `n_j = 2^{j³}`, counted from `j = 0`. -/
def a (j : ℕ) : ℕ := 2 ^ ((j + 1) ^ 3)

/-- The term `Q_{n_j} / j²`, counted from `j = 0`. -/
def term (j : ℕ) (x : ℝ) : ℂ := (1 / ((j:ℂ) + 1) ^ 2) * Q (a j) x

def f (x : ℝ) : ℂ := ∑' j, term j x

lemma term_cont (j : ℕ) : Continuous (term j) := by unfold term; fun_prop

lemma majorant : Summable fun j : ℕ => 1 / ((j:ℝ) + 1) ^ 2 * (2 * π) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this.mul_right (2 * π)

lemma term_bound (j : ℕ) (x : ℝ) : ‖term j x‖ ≤ 1 / ((j:ℝ) + 1) ^ 2 * (2 * π) := by
  have e : ‖(1 / ((j:ℂ) + 1) ^ 2)‖ = 1 / ((j:ℝ) + 1) ^ 2 := by
    rw [norm_div, norm_one, norm_pow]
    congr 2
    exact_mod_cast Complex.norm_natCast (j + 1)
  rw [term, norm_mul, e]
  exact mul_le_mul_of_nonneg_left (Q_bound _ _) (by positivity)

lemma f_cont : Continuous f := continuous_tsum term_cont majorant term_bound

lemma f_per : Function.Periodic f 1 := fun x => by simp only [f, term, Q_per _ x]

/-- Each coefficient of the sum is the sum of the coefficients. -/
lemma f_coeff (n : ℤ) : HasSum (fun j => coeff (term j) n) (coeff f n) := by
  unfold coeff
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun j _ => 1 / ((j:ℝ) + 1) ^ 2 * (2 * π)) (fun j => ?_) (fun j => ?_) ?_ ?_ ?_
  · exact ((term_cont j).mul (wave_cont _)).aestronglyMeasurable
  · exact Eventually.of_forall fun x _ => by
      rw [norm_mul, wave_norm, mul_one]; exact term_bound j x
  · exact Eventually.of_forall fun x _ => majorant
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun x _ =>
      ((Summable.of_norm_bounded majorant fun j => term_bound j x).hasSum).mul_right _

lemma f_sums (N : ℕ) (x : ℝ) : HasSum (fun j => S (term j) N x) (S f N x) := by
  unfold S
  exact hasSum_sum fun n _ => (f_coeff n).mul_right _

/-! Step 3: the partial sums at zero. -/

lemma gap {i j : ℕ} (h : i < j) : 2 ^ 7 * a i ≤ a j := by
  unfold a
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have : (i + 2) ^ 3 ≤ (j + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

lemma a_pos (j : ℕ) : 0 < a j := by unfold a; positivity

lemma value (j : ℕ) : S f (2 * a j) 0 = ((1 / ((j:ℝ) + 1) ^ 2 * H (a j) : ℝ) : ℂ) := by
  have h := f_sums (2 * a j) 0
  have e : ∀ i, i ≠ j → S (term i) (2 * a j) 0 = 0 := by
    intro i hi
    unfold term
    rw [S_smul]
    rcases lt_or_gt_of_ne hi with l | g
    · have := gap l
      rw [S_all (by omega), Q_zero, mul_zero]
    · have := gap g
      have := a_pos j
      rw [S_none (by omega), mul_zero]
  rw [h.unique (hasSum_single j e)]
  unfold term
  rw [S_smul, S_middle]; push_cast; rfl

lemma large (j : ℕ) : ((j:ℝ) + 1) * Real.log 2 ≤ ‖S f (2 * a j) 0‖ := by
  rw [value, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  have h := H_log (a j) (a_pos j)
  have e : Real.log (a j : ℕ) = ((j:ℝ) + 1) ^ 3 * Real.log 2 := by
    unfold a; push_cast; rw [← Nat.cast_ofNat, Real.log_pow]; push_cast; ring
  rw [e] at h
  calc _ = 1 / ((j:ℝ) + 1) ^ 2 * (((j:ℝ) + 1) ^ 3 * Real.log 2) := by field_simp
    _ ≤ _ := by gcongr

/-- ana.fourier.divergence.proof-by-fejer-polynomials. A continuous periodic function with
complex values whose partial sums at zero are unbounded, so its Fourier series diverges there. -/
theorem divergence : ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧
    (∀ C : ℝ, ∃ N, C < ‖S f N 0‖) ∧ ∀ z, ¬ Tendsto (fun N => S f N 0) atTop (𝓝 z) := by
  have bad : ∀ C : ℝ, ∃ N, C < ‖S f N 0‖ := by
    intro C
    have l := Real.log_pos one_lt_two
    obtain ⟨j, hj⟩ := exists_nat_gt (C / Real.log 2)
    rw [div_lt_iff₀ l] at hj
    exact ⟨2 * a j, by linarith [large j]⟩
  refine ⟨f, f_cont, f_per, bad, fun z hz => ?_⟩
  obtain ⟨C, hc⟩ := hz.norm.bddAbove_range
  obtain ⟨N, hN⟩ := bad C
  exact hN.not_ge (hc (Set.mem_range_self N))

end Arche.Lessons.FourierPointwise.FejerPolynomials
