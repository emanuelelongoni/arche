import Arche.Lessons.Astra.NtOscillation3.Shared

/-! The transform of the Möbius sums on the initial half-plane. -/

namespace Arche.Lessons.Astra.NtOscillation3.Transform

open Shared Filter MeasureTheory Complex ArithmeticFunction
open scoped Moebius LSeries.notation

private lemma bound (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖(μ n : ℂ)‖ ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast (abs_moebius_le_one (n := n))
    _ = _ := by simp

private lemma summatory (x : ℝ) :
    (M x : ℂ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℂ) := by
  simp only [M, ofReal_sum, ofReal_intCast]
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    omega
  · intro n hn h
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    have : n = 0 := by omega
    simp [this]

/-- On the omitted bounded interval we can use |M(x)| ≤ x. -/
theorem enlarge (K x₀ : ℝ) (h : ∀ x ≥ x₀, M x ≤ K * Real.sqrt x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioi (1:ℝ), 0 ≤ g C x := by
  let C := max K (max 0 x₀)
  have hc : 0 ≤ C := le_max_of_le_right (le_max_left _ _)
  refine ⟨C, hc, fun x hx => sub_nonneg.mpr ?_⟩
  rcases le_total x₀ x with h₁ | h₁
  · exact (h x h₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have small : M x ≤ x := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, summatory]
    exact (norm_sum_le _ _).trans ((bound _).trans (Nat.floor_le (zero_lt_one.trans hx).le))
  have hs : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt (Set.mem_Ioi.mp hx).le
  exact small.trans (h₁.trans ((le_max_of_le_right (le_max_right _ _)).trans
    (le_mul_of_one_le_right hc hs)))

/-- Multiplication of the two absolutely convergent Dirichlet series
gives the series of the divisor sum of μ. Partial summation then gives
the Mellin integral of M. -/
theorem mobius {s : ℂ} (hs : 1 < s.re) :
    Conv M s ∧ G M s = 1 / (s * riemannZeta s) := by
  have inv : riemannZeta s * LSeries (fun n => (μ n : ℂ)) s = 1 := by
    rw [← LSeries_zeta_eq_riemannZeta hs]
    exact LSeries_zeta_mul_Lseries_moebius hs
  have growth : (fun N => ∑ n ∈ Finset.Icc 1 N, ‖(μ n : ℂ)‖) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 : ℝ)) := by
    apply Asymptotics.isBigO_of_le
    intro N
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.rpow_one, Real.norm_natCast]
    exact bound N
  have rep := LSeries_eq_mul_integral' (fun n => (μ n : ℂ)) zero_le_one hs growth
  have eq : G M s * (s * riemannZeta s) = 1 := by
    rw [mul_comm, mul_comm s, mul_assoc]
    unfold G kernel
    simp_rw [summatory, show -s - 1 = -(s + 1) by ring]
    rwa [← rep]
  have ne := right_ne_zero_of_mul_eq_one eq
  refine ⟨?_, (eq_div_iff ne).mpr eq⟩
  by_contra hn
  exact (left_ne_zero_of_mul_eq_one eq) (integral_undef hn)

theorem initial (K : ℝ) {s : ℂ} (hs : 1 < s.re) :
    Conv (g K) s ∧ G (g K) s = K/(s-1/2) - 1/(s*riemannZeta s) := by
  obtain ⟨hm, em⟩ := mobius hs
  let a := (1/2 : ℂ) - s - 1
  have ha : a.re < -1 := by simp [a]; linarith
  have hk := (integrableOn_Ioi_cpow_of_lt ha zero_lt_one).const_mul (K : ℂ)
  have eq : ∀ x ∈ Set.Ioi (1 : ℝ),
      kernel (g K) s x = K * (x : ℂ)^a - kernel M s x := by
    intro x hx
    have pos : 0 < x := zero_lt_one.trans hx
    unfold kernel g
    rw [ofReal_sub, ofReal_mul, sub_mul, mul_assoc, Real.sqrt_eq_rpow, Complex.ofReal_cpow pos.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr pos.ne')]
    push_cast
    rw [show (1/2 : ℂ) + (-s - 1) = a by unfold a; ring]
  refine ⟨IntegrableOn.congr_fun (hk.sub hm) (fun x hx => (eq x hx).symm) measurableSet_Ioi, ?_⟩
  rw [G, setIntegral_congr_fun measurableSet_Ioi eq, integral_sub hk hm,
    integral_const_mul, integral_Ioi_cpow_of_lt ha zero_lt_one, ofReal_one, Complex.one_cpow]
  change _ - G M s = _
  rw [em, show a + 1 = -(s - 1/2) by unfold a; ring, neg_div_neg_eq, mul_one_div]

/-- Step 1 in the time variable of the question. -/
theorem laplace {z : ℂ} (hz : 1/2 < z.re) :
    (∫ u in Set.Ioi (0 : ℝ), ((M (Real.exp u) * Real.exp (-u/2) : ℝ) : ℂ) * exp (-z * u))
      = 1 / ((1/2 + z) * riemannZeta (1/2 + z)) := by
  let s := 1/2 + z
  have hs : 1 < s.re := by simp [s]; linarith
  have img : Real.exp '' Set.Ioi 0 = Set.Ioi 1 := by rw [Real.image_exp_Ioi, Real.exp_zero]
  rw [← (mobius hs).2, G, ← img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have pos := Real.exp_pos u
  rw [abs_of_pos pos, real_smul, kernel, cpow_def_of_ne_zero (ofReal_ne_zero.mpr pos.ne'),
    ← ofReal_log pos.le, Real.log_exp, ofReal_mul, ofReal_exp, ofReal_exp, ofReal_div,
    ofReal_neg, ofReal_ofNat, mul_assoc, ← exp_add, mul_left_comm, ← exp_add]
  congr 2
  unfold s
  ring

end Arche.Lessons.Astra.NtOscillation3.Transform
