import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false

namespace Arche.Developments.OneEntryForEach.Claim4

open Set Real

/-!
Certificate for the claim `m4` of `dev.lin.spectral.infinite.one-entry-for-each-number`, stated in
the problem "A string and the odd squares".

A force is a function that is continuous on the interval from 0 to `π`. Only its values there count,
and derivatives are taken inside this interval (one-sided at its ends).
-/

/-- The kernel: `min(x, y) (π - max(x, y)) / π`. -/
noncomputable def k (x y : ℝ) : ℝ := min x y * (π - max x y) / π

/-- The operator `K`: the shape of the string for the force `f`. -/
noncomputable def K (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..π, k x y * f y

/-- The shape for a continuous force, written with integrals from an end to `x`. -/
noncomputable def shape (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (π - x) / π * (∫ y in (0 : ℝ)..x, y * F y) - x / π * ∫ y in π..x, (π - y) * F y

/-- The first derivative of the shape. -/
noncomputable def slope (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -1 / π * (∫ y in (0 : ℝ)..x, y * F y) - 1 / π * ∫ y in π..x, (π - y) * F y

theorem K_eq_shape {F : ℝ → ℝ} (hF : Continuous F) {x : ℝ} (hx : x ∈ Icc 0 π) :
    K F x = shape F x := by
  have hk : Continuous fun y => k x y * F y := by
    unfold k
    fun_prop
  unfold K shape
  rw [← intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable 0 x)
    (hk.intervalIntegrable x π), intervalIntegral.integral_symm x π, mul_neg, sub_neg_eq_add,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  · refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1] at hy
    simp only [k, min_eq_right hy.2, max_eq_left hy.2]
    ring
  · refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.2] at hy
    simp only [k, min_eq_left hy.1, max_eq_right hy.1]
    ring

theorem hasDerivAt_shape {F : ℝ → ℝ} (hF : Continuous F) (x : ℝ) :
    HasDerivAt (shape F) (slope F x) x := by
  have hA := ((continuous_id.mul hF).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hB := (((continuous_const (y := π)).sub continuous_id |>.mul hF).integral_hasStrictDerivAt
    π x).hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => (π - x) / π) (-1 / π) x :=
    ((hasDerivAt_id x).const_sub π).div_const π
  have h2 : HasDerivAt (fun x : ℝ => x / π) (1 / π) x := (hasDerivAt_id x).div_const π
  refine ((h1.mul hA).sub (h2.mul hB)).congr_deriv ?_
  simp only [slope, id, Pi.mul_apply, Pi.sub_apply]
  ring

theorem hasDerivAt_slope {F : ℝ → ℝ} (hF : Continuous F) (x : ℝ) :
    HasDerivAt (slope F) (-F x) x := by
  have hA := ((continuous_id.mul hF).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hB := (((continuous_const (y := π)).sub continuous_id |>.mul hF).integral_hasStrictDerivAt
    π x).hasDerivAt
  refine ((hA.const_mul (-1 / π)).sub (hB.const_mul (1 / π))).congr_deriv ?_
  have := pi_ne_zero
  simp only [id, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

theorem shape_zero (F : ℝ → ℝ) : shape F 0 = 0 := by simp [shape]

theorem shape_pi (F : ℝ → ℝ) : shape F π = 0 := by simp [shape]

/-- A function with the derivative 0 on `[0, π]` is constant there. -/
theorem constant {P p : ℝ → ℝ} (h : ∀ x, HasDerivAt P (p x) x) (h0 : ∀ x ∈ Icc 0 π, p x = 0) :
    ∀ x ∈ Icc 0 π, P x = P 0 :=
  constant_of_has_deriv_right_zero (fun x _ => (h x).continuousAt.continuousWithinAt)
    fun x hx => (h0 x (Ico_subset_Icc_self hx) ▸ h x).hasDerivWithinAt

/-- If `u` is 0 at both ends and `u u'' ≥ 0` between them, then `u` is 0 on the interval. -/
theorem eq_zero_of_convex {u v w : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v (w x) x) (hw : ∀ x ∈ Icc 0 π, 0 ≤ u x * w x) (h0 : u 0 = 0)
    (hpi : u π = 0) : ∀ x ∈ Icc 0 π, u x = 0 := by
  have hd : ∀ x, HasDerivAt (fun x => u x * v x) (v x * v x + u x * w x) x :=
    fun x => (hu x).mul (hv x)
  have hmono : MonotoneOn (fun x => u x * v x) (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x).deriv]
    exact add_nonneg (mul_self_nonneg _) (hw x (interior_subset hx))
  have huv : ∀ x ∈ Icc 0 π, u x * v x = 0 := fun x hx => by
    have h1 := hmono (left_mem_Icc.2 pi_pos.le) hx hx.1
    have h2 := hmono hx (right_mem_Icc.2 pi_pos.le) hx.2
    simp only [h0, hpi, zero_mul] at h1 h2
    exact le_antisymm h2 h1
  have hsq : ∀ x, HasDerivAt (fun x => u x * u x) (2 * (u x * v x)) x :=
    fun x => ((hu x).mul (hu x)).congr_deriv (by ring)
  intro x hx
  have := constant hsq (fun x hx => by rw [huv x hx, mul_zero]) x hx
  simp only [h0, mul_zero] at this
  exact mul_self_eq_zero.1 this

/-- `K sin(n x) = sin(n x) / n ^ 2`. -/
theorem K_sin {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc 0 π) :
    K (fun y => sin (n * y)) x = sin (n * x) / n ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hF : Continuous fun y : ℝ => sin (n * y) := by fun_prop
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := fun x => by
    simpa using (hasDerivAt_id x).const_mul (n : ℝ)
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => sin (n * x) / n ^ 2) (cos (n * x) / n) x :=
    fun x => ((hl x).sin.div_const _).congr_deriv (by field_simp)
  have h2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => cos (n * x) / n) (-sin (n * x)) x :=
    fun x => ((hl x).cos.div_const _).congr_deriv (by field_simp)
  have h := eq_zero_of_convex (fun x => (hasDerivAt_shape hF x).sub (h1 x))
    (fun x => (hasDerivAt_slope hF x).sub (h2 x)) (fun x _ => by simp)
    (by simp [shape_zero]) (by simp [shape_pi, sin_nat_mul_pi]) x hx
  rw [K_eq_shape hF hx]
  exact sub_eq_zero.1 h

/-- The product of `K F` with `H` is the product of `F` with `K H`. -/
theorem symmetric {F H : ℝ → ℝ} (hF : Continuous F) (hH : Continuous H) :
    ∫ x in (0 : ℝ)..π, K F x * H x = ∫ x in (0 : ℝ)..π, F x * K H x := by
  have cF : Continuous (shape F) := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_shape hF x).continuousAt
  have cH : Continuous (shape H) := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_shape hH x).continuousAt
  have e1 : ∫ x in (0 : ℝ)..π, K F x * H x = ∫ x in (0 : ℝ)..π, shape F x * H x :=
    intervalIntegral.integral_congr fun x hx => by
      simp only [K_eq_shape hF (uIcc_of_le pi_pos.le ▸ hx)]
  have e2 : ∫ x in (0 : ℝ)..π, F x * K H x = ∫ x in (0 : ℝ)..π, F x * shape H x :=
    intervalIntegral.integral_congr fun x hx => by
      simp only [K_eq_shape hH (uIcc_of_le pi_pos.le ▸ hx)]
  have hW : ∀ x, HasDerivAt (fun x => slope F x * shape H x - shape F x * slope H x)
      (shape F x * H x - F x * shape H x) x := fun x =>
    (((hasDerivAt_slope hF x).mul (hasDerivAt_shape hH x)).sub
      ((hasDerivAt_shape hF x).mul (hasDerivAt_slope hH x))).congr_deriv (by ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (fun x _ => hW x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  simp only [shape_zero, shape_pi, mul_zero, zero_mul, sub_self] at h
  rw [e1, e2]
  exact sub_eq_zero.1 h

/-- Every eigenvector of `K` is a multiple of some `sin(n x)`. -/
theorem eigenvector {F : ℝ → ℝ} (hF : Continuous F) (hne : ∃ x ∈ Icc 0 π, F x ≠ 0) {c : ℝ}
    (hc : ∀ x ∈ Icc 0 π, shape F x = c * F x) :
    ∃ n : ℕ, 1 ≤ n ∧ c = 1 / (n : ℝ) ^ 2 ∧
      ∃ a : ℝ, a ≠ 0 ∧ ∀ x ∈ Icc 0 π, F x = a * sin (n * x) := by
  obtain ⟨x₀, hx₀, hFx₀⟩ := hne
  have hs := hasDerivAt_shape hF
  have ht := hasDerivAt_slope hF
  -- the shape is not 0 everywhere, because its second derivative is not
  have hnz : ¬ ∀ x ∈ Icc 0 π, shape F x = 0 := by
    intro h
    have hz : ∀ {u : ℝ → ℝ} {d x : ℝ}, (∀ x ∈ Icc 0 π, u x = 0) → x ∈ Icc 0 π →
        HasDerivAt u d x → d = 0 := fun {u d x} hu hx hd =>
      (uniqueDiffOn_Icc pi_pos x hx).eq_deriv _ hd.hasDerivWithinAt
        ((hasDerivWithinAt_const x _ (0 : ℝ)).congr hu (hu x hx))
    have h1 : ∀ x ∈ Icc 0 π, slope F x = 0 := fun x hx => hz h hx (hs x)
    exact hFx₀ (neg_eq_zero.1 (hz h1 hx₀ (ht x₀)))
  -- the eigenvalue is positive
  have hc0 : 0 < c := by
    by_contra hcon
    refine hnz (eq_zero_of_convex hs ht (fun x hx => ?_) (shape_zero F) (shape_pi F))
    rw [hc x hx]
    nlinarith [mul_self_nonneg (F x), not_lt.1 hcon]
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ m ^ 2 * c = 1 :=
    ⟨√(1 / c), by positivity, by rw [sq_sqrt (by positivity)]; field_simp⟩
  have hFm : ∀ x ∈ Icc 0 π, F x = m ^ 2 * shape F x := fun x hx => by
    rw [hc x hx, ← mul_assoc, hm, one_mul]
  -- two combinations of the shape and its slope that are constant
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => m * x) m x := fun x => by
    simpa using (hasDerivAt_id x).const_mul m
  have hP : ∀ x, HasDerivAt (fun x => shape F x * cos (m * x) - slope F x * (sin (m * x) / m))
      ((F x - m ^ 2 * shape F x) * (sin (m * x) / m)) x := fun x =>
    (((hs x).mul (hl x).cos).sub ((ht x).mul ((hl x).sin.div_const m))).congr_deriv (by
      field_simp
      ring)
  have hQ : ∀ x, HasDerivAt (fun x => shape F x * sin (m * x) + slope F x * (cos (m * x) / m))
      (-(F x - m ^ 2 * shape F x) * (cos (m * x) / m)) x := fun x =>
    (((hs x).mul (hl x).sin).add ((ht x).mul ((hl x).cos.div_const m))).congr_deriv (by
      field_simp
      ring)
  have hP0 := constant hP fun x hx => by rw [hFm x hx, sub_self, zero_mul]
  have hQ0 := constant hQ fun x hx => by rw [hFm x hx, sub_self, neg_zero, zero_mul]
  simp only [shape_zero, mul_zero, sin_zero, cos_zero, zero_div, zero_mul, zero_add,
    sub_self] at hP0 hQ0
  set q := slope F 0 * (1 / m) with hq
  have hshape : ∀ x ∈ Icc 0 π, shape F x = q * sin (m * x) := fun x hx => by
    have := sin_sq_add_cos_sq (m * x)
    linear_combination cos (m * x) * hP0 x hx + sin (m * x) * hQ0 x hx - shape F x * this
  have hq0 : q ≠ 0 := fun h => hnz fun x hx => by rw [hshape x hx, h, zero_mul]
  have hsin : sin (m * π) = 0 := by
    have := hshape π (right_mem_Icc.2 pi_pos.le)
    rw [shape_pi] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hq0
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hsin
  have hnm : (n : ℝ) = m := mul_right_cancel₀ pi_ne_zero hn
  have hnpos : 0 < n := by exact_mod_cast hnm ▸ hm0
  lift n to ℕ using hnpos.le
  have hnm' : (n : ℝ) = m := by exact_mod_cast hnm
  refine ⟨n, by exact_mod_cast hnpos, ?_, m ^ 2 * q, by positivity, fun x hx => ?_⟩
  · rw [hnm']
    field_simp
    linarith
  · rw [hFm x hx, hshape x hx, hnm']
    ring

/-- The claim `m4`. -/
theorem certificate :
    -- the kernel, as it is written in the problem
    (∀ x y : ℝ, (x ≤ y → k x y = x * (π - y) / π) ∧ (y ≤ x → k x y = y * (π - x) / π)) ∧
    -- the shape is 0 at both ends, and its second derivative is `-f`
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 π) → K f 0 = 0 ∧ K f π = 0 ∧
      ∃ g' : ℝ → ℝ, ∀ x ∈ Icc 0 π, HasDerivWithinAt (K f) (g' x) (Icc 0 π) x ∧
        HasDerivWithinAt g' (-f x) (Icc 0 π) x) ∧
    -- `K` is its own adjoint
    (∀ f h : ℝ → ℝ, ContinuousOn f (Icc 0 π) → ContinuousOn h (Icc 0 π) →
      ∫ x in (0 : ℝ)..π, K f x * h x = ∫ x in (0 : ℝ)..π, f x * K h x) ∧
    -- the eigenvectors `sin(n x)`
    (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc 0 π, K (fun y => sin (n * y)) x = sin (n * x) / n ^ 2) ∧
    -- there are no others, except their multiples
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 π) → (∃ x ∈ Icc 0 π, f x ≠ 0) → ∀ c : ℝ,
      (∀ x ∈ Icc 0 π, K f x = c * f x) → ∃ n : ℕ, 1 ≤ n ∧ c = 1 / (n : ℝ) ^ 2 ∧
        ∃ a : ℝ, a ≠ 0 ∧ ∀ x ∈ Icc 0 π, f x = a * sin (n * x)) ∧
    -- the integral over the diagonal
    ∫ x in (0 : ℝ)..π, k x x = π ^ 2 / 6 := by
  have hpi := pi_pos.le
  -- a function that is continuous on the interval agrees there with one continuous on the line
  have ext : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 π) →
      ∃ F : ℝ → ℝ, Continuous F ∧ (∀ x ∈ Icc 0 π, F x = f x) ∧ K f = K F := by
    intro f hf
    have hFf : ∀ x ∈ Icc 0 π, IccExtend hpi ((Icc 0 π).domRestrict f) x = f x :=
      fun x hx => IccExtend_of_mem hpi _ hx
    refine ⟨_, hf.domRestrict.Icc_extend', hFf, funext fun x => ?_⟩
    exact intervalIntegral.integral_congr fun y hy =>
      congrArg (k x y * ·) (hFf y (uIcc_of_le hpi ▸ hy)).symm
  refine ⟨fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun f hf => ?_, fun f h hf hh => ?_,
    fun n hn x hx => K_sin hn hx, fun f hf hne c hc => ?_, ?_⟩
  · rw [k, min_eq_left h, max_eq_right h]
  · rw [k, min_eq_right h, max_eq_left h]
  · obtain ⟨F, hF, hFf, hK⟩ := ext f hf
    rw [hK]
    refine ⟨(K_eq_shape hF (left_mem_Icc.2 hpi)).trans (shape_zero F),
      (K_eq_shape hF (right_mem_Icc.2 hpi)).trans (shape_pi F), slope F, fun x hx => ⟨?_, ?_⟩⟩
    · exact (hasDerivAt_shape hF x).hasDerivWithinAt.congr (fun y hy => K_eq_shape hF hy)
        (K_eq_shape hF hx)
    · rw [← hFf x hx]
      exact (hasDerivAt_slope hF x).hasDerivWithinAt
  · obtain ⟨F, hF, hFf, hK⟩ := ext f hf
    obtain ⟨H, hH, hHh, hK'⟩ := ext h hh
    rw [hK, hK']
    have h1 : ∫ x in (0 : ℝ)..π, K F x * h x = ∫ x in (0 : ℝ)..π, K F x * H x :=
      intervalIntegral.integral_congr fun y hy => by simp only [hHh y (uIcc_of_le hpi ▸ hy)]
    have h2 : ∫ x in (0 : ℝ)..π, f x * K H x = ∫ x in (0 : ℝ)..π, F x * K H x :=
      intervalIntegral.integral_congr fun y hy => by simp only [hFf y (uIcc_of_le hpi ▸ hy)]
    rw [h1, h2, symmetric hF hH]
  · obtain ⟨F, hF, hFf, hK⟩ := ext f hf
    obtain ⟨x₀, hx₀, h₀⟩ := hne
    obtain ⟨n, hn, hcn, a, ha, hFa⟩ := eigenvector hF ⟨x₀, hx₀, by rwa [hFf x₀ hx₀]⟩ (c := c)
      fun x hx => by rw [← K_eq_shape hF hx, ← hK, hc x hx, hFf x hx]
    exact ⟨n, hn, hcn, a, ha, fun x hx => by rw [← hFf x hx, hFa x hx]⟩
  · have : ∀ x : ℝ, k x x = x - 1 / π * x ^ 2 := fun x => by
      have := pi_ne_zero
      rw [k, min_self, max_self]
      field_simp
    simp_rw [this]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    have := pi_ne_zero
    push_cast
    field_simp
    ring

end Arche.Developments.OneEntryForEach.Claim4
