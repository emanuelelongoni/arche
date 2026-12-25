import Arche.Lessons.Derivatives.MeanValue

set_option autoImplicit false

open Set Filter Topology Real

namespace Arche.Developments.UnderYourFeet.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.deriv.sign.under-your-feet`, stated in the exercise
"Zero by zero".
-/

/-- Parts 1 and 2 of the exercise: `d` and `e` are the slopes of `f` and `g`. -/
theorem rule {b L : ℝ} {f g d e : ℝ → ℝ} (cf : ContinuousOn f (Icc 0 b))
    (cg : ContinuousOn g (Icc 0 b)) (hf : ∀ x ∈ Ioo 0 b, HasDerivAt f (d x) x)
    (hg : ∀ x ∈ Ioo 0 b, HasDerivAt g (e x) x) (f0 : f 0 = 0) (g0 : g 0 = 0)
    (ne : ∀ x ∈ Ioo 0 b, e x ≠ 0) (lim : Tendsto (fun x => d x / e x) (𝓝[>] 0) (𝓝 L)) (hb : 0 < b) :
    (∀ x ∈ Ioc 0 b, g x ≠ 0) ∧ (∀ x ∈ Ioc 0 b, ∃ t ∈ Ioo 0 x, f x / g x = d t / e t) ∧
      Tendsto (fun x => f x / g x) (𝓝[>] 0) (𝓝 L) := by
  have inner {x : ℝ} (hx : x ∈ Ioc 0 b) {t : ℝ} (ht : t ∈ Ioo 0 x) : t ∈ Ioo 0 b :=
    ⟨ht.1, ht.2.trans_le hx.2⟩
  have nz : ∀ x ∈ Ioc 0 b, g x ≠ 0 := by
    intro x hx h
    obtain ⟨t, ht, z⟩ := Arche.Lessons.Derivatives.MeanValue.rolle hx.1
      (cg.mono (Icc_subset_Icc_right hx.2))
      (fun t ht => (hg t (inner hx ht)).differentiableAt) (g0.trans h.symm)
    exact ne t (inner hx ht) ((hg t (inner hx ht)).deriv.symm.trans z)
  have quot : ∀ x ∈ Ioc 0 b, ∃ t ∈ Ioo 0 x, f x / g x = d t / e t := by
    intro x hx
    obtain ⟨t, ht, z⟩ := Arche.Lessons.Derivatives.MeanValue.two hx.1
      (cf.mono (Icc_subset_Icc_right hx.2)) (fun t ht => (hf t (inner hx ht)).differentiableAt)
      (cg.mono (Icc_subset_Icc_right hx.2)) (fun t ht => (hg t (inner hx ht)).differentiableAt)
    rw [f0, g0, sub_zero, sub_zero, (hf t (inner hx ht)).deriv, (hg t (inner hx ht)).deriv] at z
    exact ⟨t, ht, (div_eq_div_iff (nz x hx) (ne t (inner hx ht))).2 (by linarith)⟩
  refine ⟨nz, quot, Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, H⟩ := Metric.tendsto_nhdsWithin_nhds.1 lim ε hε
  refine ⟨min δ b, lt_min hδ hb, fun x hx hd => ?_⟩
  have px : 0 < x := hx
  rw [Real.dist_eq, sub_zero, abs_of_pos px, lt_min_iff] at hd
  obtain ⟨t, ht, q⟩ := quot x ⟨px, hd.2.le⟩
  rw [q]
  apply H ht.1
  rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact ht.2.trans hd.1

/-- Part 3, by using the rule twice as in the text. -/
theorem half : Tendsto (fun x => (exp x - 1 - x) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have two : Tendsto (fun x : ℝ => exp x / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have : Continuous fun x : ℝ => exp x / 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have one : Tendsto (fun x : ℝ => (exp x - 1) / (2 * x)) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    (rule (b := 1) (by fun_prop) (by fun_prop) (fun x _ => (hasDerivAt_exp x).sub_const 1)
      (fun x _ => by simpa using (hasDerivAt_id x).const_mul 2) (by simp) (by simp)
      (fun _ _ => two_ne_zero) two one_pos).2.2
  exact (rule (b := 1) (by fun_prop) (by fun_prop)
    (fun x _ => ((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x))
    (fun x _ => by simpa using hasDerivAt_pow 2 x) (by simp) (by simp)
    (fun x hx => mul_ne_zero two_ne_zero hx.1.ne') one one_pos).2.2

/-- The slope of `x² sin(1/x)` away from 0. -/
theorem wave {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ 2 * sin (1 / t)) (2 * x * sin (1 / x) - cos (1 / x)) x := by
  have inv : HasDerivAt (fun t : ℝ => 1 / t) (-1 / x ^ 2) x := by
    simpa only [one_div] using! (hasDerivAt_id' x).inv hx
  convert (hasDerivAt_pow 2 x).mul inv.sin using 1
  norm_num
  field_simp
  ring

/-- The claim `m9`. -/
theorem certificate :
    -- parts 1 and 2: `f` and `g` with the slopes `d` and `e`, under the hypotheses of the exercise
    (∀ (b L : ℝ) (f g d e : ℝ → ℝ), 0 < b → ContinuousOn f (Icc 0 b) → ContinuousOn g (Icc 0 b) →
      (∀ x ∈ Ioo 0 b, HasDerivAt f (d x) x) → (∀ x ∈ Ioo 0 b, HasDerivAt g (e x) x) →
      f 0 = 0 → g 0 = 0 → (∀ x ∈ Ioo 0 b, e x ≠ 0) →
      Tendsto (fun x => d x / e x) (𝓝[>] 0) (𝓝 L) →
      (∀ x ∈ Ioc 0 b, g x ≠ 0) ∧ (∀ x ∈ Ioc 0 b, ∃ t ∈ Ioo 0 x, f x / g x = d t / e t) ∧
        Tendsto (fun x => f x / g x) (𝓝[>] 0) (𝓝 L)) ∧
    -- part 3
    Tendsto (fun x => (exp x - 1 - x) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    -- part 4: the other hypotheses hold for `x² sin(1/x)` and `x`
    (let f := fun x : ℝ => x ^ 2 * sin (1 / x)
      let g := fun x : ℝ => x
      Continuous f ∧ Continuous g ∧ f 0 = 0 ∧ g 0 = 0 ∧ (∀ x, HasDerivAt g 1 x) ∧
      (∀ x, x ≠ 0 → HasDerivAt f (2 * x * sin (1 / x) - cos (1 / x)) x) ∧
      -- the quotient goes to 0
      Tendsto (fun x => f x / g x) (𝓝[>] 0) (𝓝 0) ∧
      -- the quotient of the slopes takes the values -1 and 1 as close to 0 as one likes
      (∀ δ : ℝ, 0 < δ → (∃ x ∈ Ioo 0 δ, deriv f x / deriv g x = -1) ∧
        ∃ x ∈ Ioo 0 δ, deriv f x / deriv g x = 1) ∧
      -- so it has no limit
      ¬ ∃ L : ℝ, Tendsto (fun x => deriv f x / deriv g x) (𝓝[>] 0) (𝓝 L)) := by
  refine ⟨fun b L f g d e hb cf cg hf hg f0 g0 ne lim => rule cf cg hf hg f0 g0 ne lim hb,
    half, ?_⟩
  intro f g
  have dg : ∀ x, HasDerivAt g 1 x := fun x => hasDerivAt_id' x
  have df : ∀ x, x ≠ 0 → HasDerivAt f (2 * x * sin (1 / x) - cos (1 / x)) x := fun x hx => wave hx
  have quo : Tendsto (fun x => f x / g x) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x : ℝ => |x|) (fun x => ?_)
      (by simpa using (continuous_abs (G := ℝ)).tendsto 0)
    by_cases h : x = 0
    · simp [f, g, h]
    · rw [show f x / g x = x * sin (1 / x) by simp only [f, g]; field_simp, Real.norm_eq_abs,
        abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : x = 0
    · subst h
      have := quo.mul (tendsto_id (α := ℝ) (x := 𝓝 0))
      refine (tendsto_congr fun x => ?_).1 (by simpa [f] using this : Tendsto _ _ (𝓝 (f 0)))
      by_cases h : x = 0
      · simp [f, h]
      · simp only [f, g]; field_simp
    · exact (df x h).continuousAt
  have vals : ∀ δ : ℝ, 0 < δ → (∃ x ∈ Ioo 0 δ, deriv f x / deriv g x = -1) ∧
      ∃ x ∈ Ioo 0 δ, deriv f x / deriv g x = 1 := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ * (2 * π)))
    have np : 0 < (n : ℝ) := lt_trans (by positivity) hn
    have big := (div_lt_iff₀ (by positivity)).mp hn
    have dp : 0 < δ * π := by positivity
    constructor
    · refine ⟨1 / (0 + n * (2 * π)), ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr
        (by linarith)⟩, ?_⟩
      rw [(df _ (by positivity)).deriv, (dg _).deriv, one_div_one_div, sin_add_nat_mul_two_pi,
        cos_add_nat_mul_two_pi, sin_zero, cos_zero]
      norm_num
    · refine ⟨1 / (π + n * (2 * π)), ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr
        (by linarith)⟩, ?_⟩
      rw [(df _ (by positivity)).deriv, (dg _).deriv, one_div_one_div, sin_add_nat_mul_two_pi,
        cos_add_nat_mul_two_pi, sin_pi, cos_pi]
      norm_num
  refine ⟨cf, continuous_id, by simp [f], rfl, dg, df, quo.mono_left nhdsWithin_le_nhds, vals, ?_⟩
  rintro ⟨L, hL⟩
  obtain ⟨δ, hδ, H⟩ := Metric.tendsto_nhdsWithin_nhds.1 hL 1 one_pos
  obtain ⟨⟨x, hx, ex⟩, y, hy, ey⟩ := vals δ hδ
  have h1 := H hx.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2)
  have h2 := H hy.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2)
  rw [ex, Real.dist_eq, abs_lt] at h1
  rw [ey, Real.dist_eq, abs_lt] at h2
  linarith [h1.1, h2.2]

end Arche.Developments.UnderYourFeet.Claim9
