import Mathlib

open MeasureTheory Set Real Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock1.Gamma

def moment (n : ℕ) (t x : ℝ) := x^n * exp (-t*x)

lemma finite_moment (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (moment n t) (Ioi 0) := by
  unfold moment
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
    (show (-1:ℝ) < n by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos ht

lemma bound (n : ℕ) {x t s : ℝ} (hx : 0 < x) (h : s ≤ t) :
    moment n t x ≤ moment n s x := by
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx.le _)
  exact exp_le_exp.mpr (by nlinarith)

/-- Differentiate once under the integral, on the neighbourhood s > t/2. -/
lemma slope (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x in Ioi 0, moment n s x)
      (-(∫ x in Ioi 0, moment (n+1) t x)) t := by
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := moment n) (F' := fun s x => -moment (n+1) s x)
    (Ioi_mem_nhds (half_lt_self ht)) (Eventually.of_forall fun s => by unfold moment; fun_prop)
    (finite_moment n ht) (by unfold moment; fun_prop) ?_
    (finite_moment (n+1) (half_pos ht)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    change 0 < x at hx
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ moment (n+1) s x by unfold moment; positivity)]
    exact bound _ hx (le_of_lt hs)
  · filter_upwards with x s _
    unfold moment
    convert! (((hasDerivAt_id' s).neg.mul_const x).exp.const_mul (x^n)) using 1
    simp only [Pi.neg_apply]
    ring

lemma all_moments (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioi 0, moment n t x) = n.factorial / t^(n+1) := by
  induction n generalizing t with
  | zero =>
    simp only [moment,pow_zero,one_mul]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
    simp
  | succ n ih =>
    have d := (hasDerivAt_const t (n.factorial:ℝ)).div (hasDerivAt_pow (n+1) t) (by positivity)
    have h := (slope n ht).unique (d.congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds ht] with s hs using ih hs))
    rw [Nat.factorial_succ]
    push_cast
    rw [← neg_inj, h]
    push_cast
    simp only [zero_mul,zero_sub]
    field_simp
    ring

theorem m4 (n : ℕ) :
    (∫ x in Ioi (0:ℝ), x^n * exp (-x)) = n.factorial ∧
    IntegrableOn (fun x : ℝ => x^n * exp (-x/2)) (Ioi 0) ∧
    ∀ x : ℝ, 0 < x → ∀ t : ℝ, 1/2 < t →
      |iteratedDeriv n (fun u : ℝ => exp (-u*x)) t| ≤ x^n * exp (-x/2) := by
  refine ⟨by simpa [moment] using all_moments n (t:=1) one_pos, ?_, ?_⟩
  · convert! finite_moment n (show (0:ℝ) < 1/2 by norm_num) using 1
    ext x; unfold moment; ring_nf
  · intro x hx t ht
    rw [show (fun u : ℝ => exp (-u*x)) = fun u => exp (-x*u) by ext; ring_nf,
      iteratedDeriv_exp_const_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hx,
      abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx.le n)
    exact exp_le_exp.mpr (by nlinarith)

def values (n : ℕ) (x : ℝ) := (fun t => moment n t x) '' Ioi (0:ℝ)

lemma lub (n : ℕ) {x : ℝ} (hx : 0 < x) : IsLUB (values n x) (x^n) := by
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    simpa [moment] using bound n hx (le_of_lt (show 0 < t from ht))
  · intro y hy
    have lim : Tendsto (fun t => moment n t x) (𝓝[>] 0) (𝓝 (x^n)) := by
      simpa [moment] using ((by unfold moment; fun_prop : Continuous (fun t => moment n t x)).continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht using hy ⟨t,ht,rfl⟩

theorem m5 (n : ℕ) :
    (∀ x : ℝ, 0 < x → IsLUB (values n x) (x^n)) ∧
    ¬ IntegrableOn (fun x => sSup (values n x)) (Ioi (0:ℝ)) := by
  refine ⟨fun _ hx => lub n hx,fun h => not_integrableOn_Ioi_rpow n ?_⟩
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  rw [rpow_natCast]
  exact (lub n hx).sSup_eq

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock1.Gamma
