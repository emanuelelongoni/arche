import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

namespace Arche.Developments.OneEntryForEach.Claim1

open Set

/-!
Certificate for the claim `m1` of `dev.lin.spectral.infinite.one-entry-for-each-number`, stated in
the opening and in the sections "A value that nobody reaches" and
"What takes the place of an eigenvector?".

A vector is a function that is continuous on the interval from 0 to 1. Only its values there count.
-/

/-- The product of two functions: the integral of `f g` from 0 to 1. -/
noncomputable def prod (f g : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, f t * g t

/-- The operator `T`, which multiplies a function by the variable. -/
def T (f : ℝ → ℝ) : ℝ → ℝ := fun t => t * f t

/-- A continuous function on `[0, 1]` that `T` multiplies by a number is 0 everywhere. -/
theorem no_eigenvector {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {l : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, T f t = l * f t) : ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
  have h0 : EqOn f (fun _ => 0) (Ioo (0 : ℝ) 1 ∩ {l}ᶜ) := by
    rintro t ⟨ht, htl⟩
    have h1 : t * f t = l * f t := h t (Ioo_subset_Icc_self ht)
    have h2 : (t - l) * f t = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 htl)
  have hd : Icc (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1 ∩ {l}ᶜ) := by
    rw [← closure_Ioo (zero_ne_one (α := ℝ))]
    exact closure_minimal ((dense_compl_singleton l).open_subset_closure_inter isOpen_Ioo)
      isClosed_closure
  exact h0.of_subset_closure hf continuousOn_const
    (inter_subset_left.trans Ioo_subset_Icc_self) hd

/-- If the integral of `f ^ 2` is 1, then the integral of `t f(t) ^ 2` is smaller than 1. -/
theorem value_lt_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h1 : prod f f = 1) :
    prod (T f) f < 1 := by
  have hex : ∃ c ∈ Ioo (0 : ℝ) 1, f c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : prod f f = 0 := by
      unfold prod
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0 : ℝ)) zero_le_one
        (fun t ht => by simp [hcon t ht])]
      simp
    linarith
  obtain ⟨c, hc, hfc⟩ := hex
  rw [← h1]
  unfold prod T
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    ((continuousOn_id.mul hf).mul hf) (hf.mul hf) (fun t ht => ?_)
    ⟨c, Ioo_subset_Icc_self hc, ?_⟩
  · nlinarith [mul_self_nonneg (f t), ht.2]
  · have := mul_self_pos.2 hfc
    nlinarith [hc.2]

/-- For each `l` in `[0, 1]` and each `e > 0` there is a continuous function whose square has the
integral 1 and which is 0 outside the numbers at a distance smaller than `e` from `l`. -/
theorem exists_narrow {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {e : ℝ} (he : 0 < e) :
    ∃ f : ℝ → ℝ, Continuous f ∧ prod f f = 1 ∧ ∀ t, e ≤ |t - l| → f t = 0 := by
  have hgc : Continuous (fun t : ℝ => max 0 (e - |t - l|)) := by fun_prop
  have hpos : 0 < ∫ t in (0 : ℝ)..1, max 0 (e - |t - l|) * max 0 (e - |t - l|) := by
    refine intervalIntegral.integral_pos zero_lt_one (hgc.mul hgc).continuousOn
      (fun t _ => mul_self_nonneg _) ⟨l, hl, ?_⟩
    simp [he]
  set I := ∫ t in (0 : ℝ)..1, max 0 (e - |t - l|) * max 0 (e - |t - l|) with hI
  refine ⟨fun t => (√I)⁻¹ * max 0 (e - |t - l|), by fun_prop, ?_, fun t ht => ?_⟩
  · unfold prod
    have : ∀ t : ℝ, (√I)⁻¹ * max 0 (e - |t - l|) * ((√I)⁻¹ * max 0 (e - |t - l|))
        = I⁻¹ * (max 0 (e - |t - l|) * max 0 (e - |t - l|)) := by
      intro t
      have h2 : (√I)⁻¹ * (√I)⁻¹ = I⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hpos.le]
      rw [← h2]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, ← hI, inv_mul_cancel₀ hpos.ne']
  · simp only
    rw [max_eq_left (by linarith), mul_zero]

/-- The claim `m1`. -/
theorem certificate :
    -- `T` is its own adjoint
    (∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      prod (T f) g = prod f (T g)) ∧
    -- `T` has no eigenvector: if `T f = l f` on `[0, 1]`, then `f` is 0 there
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ∀ l : ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, T f t = l * f t) → ∀ t ∈ Icc (0 : ℝ) 1, f t = 0) ∧
    -- on unit vectors the value `⟨T f, f⟩` is smaller than 1
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → prod f f = 1 → prod (T f) f < 1) ∧
    -- and it comes as near to 1 as one likes
    (∀ e : ℝ, 0 < e → ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ prod f f = 1 ∧
      1 - e ≤ prod (T f) f) ∧
    -- each `l` in `[0, 1]` has unit vectors that are almost eigenvectors
    (∀ l ∈ Icc (0 : ℝ) 1, ∀ e : ℝ, 0 < e → ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧
      prod f f = 1 ∧ ∫ t in (0 : ℝ)..1, (T f t - l * f t) ^ 2 ≤ e ^ 2) := by
  refine ⟨fun f g _ _ => ?_, fun f hf l h => no_eigenvector hf h, fun f hf h => value_lt_one hf h,
    fun e he => ?_, fun l hl e he => ?_⟩
  · unfold prod T
    congr 1
    funext t
    ring
  · obtain ⟨f, hf, h1, h0⟩ := exists_narrow (l := 1) (by simp) he
    refine ⟨f, hf.continuousOn, h1, ?_⟩
    calc 1 - e = (1 - e) * prod f f := by rw [h1, mul_one]
      _ = ∫ t in (0 : ℝ)..1, (1 - e) * (f t * f t) := by
        unfold prod; rw [intervalIntegral.integral_const_mul]
      _ ≤ prod (T f) f := by
        unfold prod T
        refine intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => ?_)
        rcases le_or_gt e |t - 1| with h | h
        · simp [h0 t h]
        · nlinarith [mul_self_nonneg (f t), (abs_lt.1 h).1]
  · obtain ⟨f, hf, h1, h0⟩ := exists_narrow hl he
    refine ⟨f, hf.continuousOn, h1, ?_⟩
    calc ∫ t in (0 : ℝ)..1, (T f t - l * f t) ^ 2
        ≤ ∫ t in (0 : ℝ)..1, e ^ 2 * (f t * f t) := by
          unfold T
          refine intervalIntegral.integral_mono_on zero_le_one
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => ?_)
          rcases le_or_gt e |t - l| with h | h
          · simp [h0 t h]
          · have h2 : (t - l) ^ 2 ≤ e ^ 2 := sq_le_sq' (by linarith [(abs_lt.1 h).1])
              (by linarith [(abs_lt.1 h).2])
            nlinarith [mul_self_nonneg (f t)]
      _ = e ^ 2 := by
        rw [intervalIntegral.integral_const_mul]
        change e ^ 2 * prod f f = _
        rw [h1, mul_one]

end Arche.Developments.OneEntryForEach.Claim1
