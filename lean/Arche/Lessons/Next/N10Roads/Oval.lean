import Arche.Lessons.Next.N10Roads.Closing

set_option autoImplicit false

/-! Certificate for `geo.roads.oval.proof`. -/

open Real MeasureTheory Set Filter Topology
noncomputable section
namespace Arche.Lessons.Next.N10Roads.Oval
open SharedB Closing

variable {ϱ : ℝ → ℝ}

theorem slope_periodic (per : Function.Periodic ϱ (2 * π)) :
    Function.Periodic (deriv ϱ) (2 * π) := by
  intro t
  rw [← deriv_comp_add_const, show (fun x => ϱ (x + 2 * π)) = ϱ from funext per]

/-- Step 1: `ϱ'` is orthogonal to `1`, `cos` and `sin`. -/
theorem slope_perp (h : ContDiff ℝ 1 ϱ) (per : Function.Periodic ϱ (2 * π))
    (cl : Function.Periodic (road ϱ) (2 * π)) :
    (∫ t in (0 : ℝ)..2 * π, deriv ϱ t) = 0 ∧ (∫ t in (0 : ℝ)..2 * π, deriv ϱ t * cos t) = 0 ∧
      (∫ t in (0 : ℝ)..2 * π, deriv ϱ t * sin t) = 0 := by
  have d (t : ℝ) : HasDerivAt ϱ (deriv ϱ t) t := (h.differentiable one_ne_zero t).hasDerivAt
  have cd : Continuous (deriv ϱ) := h.continuous_deriv le_rfl
  have e : ϱ (2 * π) = ϱ 0 := by simpa using per 0
  obtain ⟨hc, hs⟩ := (periodic_iff h.continuous per).1 cl
  have i := cd.intervalIntegrable (μ := volume) 0 (2 * π)
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) i, e, sub_self]
  · have p := intervalIntegral.integral_deriv_mul_eq_sub (fun t _ => d t)
      (fun t _ => hasDerivAt_cos t) i (continuous_sin.neg.intervalIntegrable _ _)
    have cc : Continuous fun t => deriv ϱ t * cos t := cd.mul continuous_cos
    have cs : Continuous fun t => ϱ t * -sin t := h.continuous.mul continuous_sin.neg
    rw [intervalIntegral.integral_add (cc.intervalIntegrable _ _) (cs.intervalIntegrable _ _)] at p
    simp only [mul_neg, intervalIntegral.integral_neg, hs, e, cos_two_pi, cos_zero, sub_self,
      neg_zero, add_zero] at p
    exact p
  · have p := intervalIntegral.integral_deriv_mul_eq_sub (fun t _ => d t)
      (fun t _ => hasDerivAt_sin t) i (continuous_cos.intervalIntegrable _ _)
    have cs : Continuous fun t => deriv ϱ t * sin t := cd.mul continuous_sin
    have cc : Continuous fun t => ϱ t * cos t := h.continuous.mul continuous_cos
    rw [intervalIntegral.integral_add (cs.intervalIntegrable _ _) (cc.intervalIntegrable _ _)] at p
    simp only [hc, sin_two_pi, sin_zero, mul_zero, sub_self, add_zero] at p
    exact p

/-- As `ϱ` is not constant, `ϱ'` is not `0` everywhere. -/
theorem slope_ne (h : ContDiff ℝ 1 ϱ) (nc : ∃ a b, ϱ a ≠ ϱ b) : ∃ x, deriv ϱ x ≠ 0 := by
  by_contra! z
  obtain ⟨a, b, hab⟩ := nc
  exact hab (is_const_of_deriv_eq_zero (h.differentiable one_ne_zero) z a b)

/-- Between a point with `f' > 0` and a later one with `f' < 0` there is a local maximum. -/
theorem max_between {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) {a b : ℝ} (ab : a < b)
    (ha : 0 < deriv f a) (hb : deriv f b < 0) : ∃ m ∈ Ioo a b, IsLocalMax f m := by
  have d (t : ℝ) : HasDerivAt f (deriv f t) t := (h.differentiable one_ne_zero t).hasDerivAt
  obtain ⟨m, hm, top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ab.le) h.continuous.continuousOn
  have ne₁ : m ≠ a := by
    rintro rfl
    have ev := (hasDerivAt_iff_tendsto_slope.1 (d m)).eventually (lt_mem_nhds ha)
    have ev := ev.filter_mono (nhdsWithin_mono m
      (show Ioi m ⊆ {m}ᶜ from fun x hx => ne_of_gt hx))
    obtain ⟨x, hx, hx'⟩ := (ev.and (Ioo_mem_nhdsGT ab)).exists
    rw [slope_def_field] at hx
    have := (div_pos_iff_of_pos_right (sub_pos.2 hx'.1)).1 hx
    have := top ⟨hx'.1.le, hx'.2.le⟩
    simp only [mem_ofPred_eq] at this
    linarith
  have ne₂ : m ≠ b := by
    rintro rfl
    have ev := (hasDerivAt_iff_tendsto_slope.1 (d m)).eventually (gt_mem_nhds hb)
    have ev := ev.filter_mono (nhdsWithin_mono m
      (show Iio m ⊆ {m}ᶜ from fun x hx => ne_of_lt hx))
    obtain ⟨x, hx, hx'⟩ := (ev.and (Ioo_mem_nhdsLT ab)).exists
    rw [slope_def_field, div_neg_iff] at hx
    have := top ⟨hx'.1.le, hx'.2.le⟩
    simp only [mem_ofPred_eq] at this
    rcases hx with hx | hx <;> linarith [hx.1, hx.2, hx'.2]
  have im : m ∈ Ioo a b := ⟨hm.1.lt_of_ne' ne₁, hm.2.lt_of_ne ne₂⟩
  exact ⟨m, im, top.isLocalMax (Icc_mem_nhds im.1 im.2)⟩

/-- In the other case there is a local minimum. -/
theorem min_between {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) {a b : ℝ} (ab : a < b)
    (ha : deriv f a < 0) (hb : 0 < deriv f b) : ∃ m ∈ Ioo a b, IsLocalMin f m := by
  have e (x : ℝ) : deriv (fun t => -f t) x = -deriv f x := deriv.fun_neg
  obtain ⟨m, hm, l⟩ := max_between h.neg ab (by rw [e]; linarith) (by rw [e]; linarith)
  exact ⟨m, hm, by simpa using l.neg⟩

/-- Where `ϱ' = 0`, the derivative of the curvature is `0`. -/
theorem vertex (h : ContDiff ℝ 1 ϱ) (pos : ∀ t, 0 < ϱ t) {t : ℝ} (z : deriv ϱ t = 0) :
    deriv (curvature (road ϱ)) t = 0 := by
  have d : HasDerivAt ϱ (deriv ϱ t) t := (h.differentiable one_ne_zero t).hasDerivAt
  rw [show curvature (road ϱ) = fun θ => (ϱ θ)⁻¹ from
    funext fun θ => by rw [curvature_road h.continuous pos, one_div]]
  rw [(d.fun_inv (pos t).ne').deriv, z]
  simp

/-- A local property of a function with the period `2π` can be moved into a given period. -/
theorem move (a x : ℝ) : ∃ y ∈ Ico a (a + 2 * π), ∃ k : ℤ, y = x + k * (2 * π) :=
  ⟨toIcoMod two_pi_pos a x, toIcoMod_mem_Ico _ _ _, -toIcoDiv two_pi_pos a x, by
    have := toIcoMod_add_toIcoDiv_zsmul two_pi_pos a x
    rw [zsmul_eq_mul] at this
    push_cast
    linarith⟩

theorem localMax_shift (per : Function.Periodic ϱ (2 * π)) {x : ℝ} (k : ℤ)
    (h : IsLocalMax ϱ x) : IsLocalMax ϱ (x + k * (2 * π)) := by
  have t : Tendsto (fun y => y - k * (2 * π)) (𝓝 (x + k * (2 * π))) (𝓝 x) := by
    have := (by fun_prop : Continuous fun y : ℝ => y - k * (2 * π)).tendsto (x + k * (2 * π))
    rwa [add_sub_cancel_right] at this
  filter_upwards [t.eventually h] with y hy
  have e := per.int_mul k (y - k * (2 * π))
  rw [sub_add_cancel] at e
  rw [per.int_mul k x, e]
  exact hy

theorem localMin_shift (per : Function.Periodic ϱ (2 * π)) {x : ℝ} (k : ℤ)
    (h : IsLocalMin ϱ x) : IsLocalMin ϱ (x + k * (2 * π)) := by
  have := localMax_shift (ϱ := fun t => -ϱ t) (fun t => by simp only [per t]) k h.neg
  simpa using this.neg

/-- `geo.roads.oval.proof`. For a closed road whose radius of curvature `ϱ > 0` is continuously
differentiable and not constant there are four points `θ₁ < θ₂ < θ₃ < θ₄ < θ₁ + 2π` at which `ϱ'` is
not `0` and has alternating signs. In each period `ϱ` has two different local maxima and two
different local minima; the derivative of the curvature is `0` in all four, and they belong to four
different points of the curve. -/
theorem oval (h : ContDiff ℝ 1 ϱ) (pos : ∀ t, 0 < ϱ t) (per : Function.Periodic ϱ (2 * π))
    (nc : ∃ a b, ϱ a ≠ ϱ b) (cl : Function.Periodic (road ϱ) (2 * π)) :
    (∃ θ₁ θ₂ θ₃ θ₄, θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * π ∧
      deriv ϱ θ₁ ≠ 0 ∧ deriv ϱ θ₂ ≠ 0 ∧ deriv ϱ θ₃ ≠ 0 ∧ deriv ϱ θ₄ ≠ 0 ∧
      deriv ϱ θ₁ * deriv ϱ θ₂ < 0 ∧ deriv ϱ θ₂ * deriv ϱ θ₃ < 0 ∧ deriv ϱ θ₃ * deriv ϱ θ₄ < 0) ∧
    ∀ a, ∃ p : Fin 4 → ℝ, (∀ i, p i ∈ Ico a (a + 2 * π)) ∧ Function.Injective p ∧
      Function.Injective (road ϱ ∘ p) ∧
      IsLocalMax ϱ (p 0) ∧ IsLocalMax ϱ (p 1) ∧ IsLocalMin ϱ (p 2) ∧ IsLocalMin ϱ (p 3) ∧
      ∀ i, deriv ϱ (p i) = 0 ∧ deriv (curvature (road ϱ)) (p i) = 0 := by
  have dper := slope_periodic per
  obtain ⟨o, oc, os⟩ := slope_perp h per cl
  obtain ⟨θ, nz, alt, last⟩ := changes (h.continuous_deriv le_rfl) dper (slope_ne h nc) 1 (by
    intro k hk
    interval_cases k
    · simpa using o
    · simpa using ⟨oc, os⟩)
  obtain ⟨l₀, s₀⟩ := alt 0 (by norm_num)
  obtain ⟨l₁, s₁⟩ := alt 1 (by norm_num)
  obtain ⟨l₂, s₂⟩ := alt 2 (by norm_num)
  norm_num at l₀ s₀ l₁ s₁ l₂ s₂ last
  refine ⟨⟨θ 0, θ 1, θ 2, θ 3, l₀, l₁, l₂, last, nz 0 (by norm_num), nz 1 (by norm_num),
    nz 2 (by norm_num), nz 3 (by norm_num), s₀, s₁, s₂⟩, fun a => ?_⟩
  -- two maxima and two minima in a period that begins at `θ₁`
  obtain ⟨b, q, hq, inj, m₀, m₁, m₂, m₃⟩ : ∃ (b : ℝ) (q : Fin 4 → ℝ),
      (∀ i, q i ∈ Ico b (b + 2 * π)) ∧ Function.Injective q ∧ IsLocalMax ϱ (q 0) ∧
      IsLocalMax ϱ (q 1) ∧ IsLocalMin ϱ (q 2) ∧ IsLocalMin ϱ (q 3) := by
    have e := dper (θ 0)
    rcases lt_or_gt_of_ne (nz 0 (by norm_num)) with n₀ | n₀
    · have n₁ := pos_of_mul_neg_right s₀ n₀.le
      have n₂ := neg_of_mul_neg_right s₁ n₁.le
      have n₃ := pos_of_mul_neg_right s₂ n₂.le
      obtain ⟨x₀, i₀, h₀⟩ := min_between h l₀ n₀ n₁
      obtain ⟨x₁, i₁, h₁⟩ := max_between h l₁ n₁ n₂
      obtain ⟨x₂, i₂, h₂⟩ := min_between h l₂ n₂ n₃
      obtain ⟨x₃, i₃, h₃⟩ := max_between h last n₃ (by rwa [e])
      have o₁ := i₀.2.trans i₁.1
      have o₂ := i₁.2.trans i₂.1
      have o₃ := i₂.2.trans i₃.1
      refine ⟨θ 0, ![x₁, x₃, x₀, x₂], fun i => ?_, fun i j => ?_, h₁, h₃, h₀, h₂⟩
      · have := i₀.1
        have := i₃.2
        fin_cases i <;> constructor <;> simp <;> linarith
      · fin_cases i <;> fin_cases j <;> simp <;> intro k <;> linarith
    · have n₁ := neg_of_mul_neg_right s₀ n₀.le
      have n₂ := pos_of_mul_neg_right s₁ n₁.le
      have n₃ := neg_of_mul_neg_right s₂ n₂.le
      obtain ⟨x₀, i₀, h₀⟩ := max_between h l₀ n₀ n₁
      obtain ⟨x₁, i₁, h₁⟩ := min_between h l₁ n₁ n₂
      obtain ⟨x₂, i₂, h₂⟩ := max_between h l₂ n₂ n₃
      obtain ⟨x₃, i₃, h₃⟩ := min_between h last n₃ (by rwa [e])
      have o₁ := i₀.2.trans i₁.1
      have o₂ := i₁.2.trans i₂.1
      have o₃ := i₂.2.trans i₃.1
      refine ⟨θ 0, ![x₀, x₂, x₁, x₃], fun i => ?_, fun i j => ?_, h₀, h₂, h₁, h₃⟩
      · have := i₀.1
        have := i₃.2
        fin_cases i <;> constructor <;> simp <;> linarith
      · fin_cases i <;> fin_cases j <;> simp <;> intro k <;> linarith
  -- move them into the given period
  choose p hp k hk using fun i => move a (q i)
  have pq (i : Fin 4) : road ϱ (p i) = road ϱ (q i) := by rw [hk]; exact cl.int_mul _ _
  have injr : Function.Injective (road ϱ ∘ p) := fun i j e => by
    simp only [Function.comp, pq] at e
    exact inj (injective h.continuous pos cl b (hq i) (hq j) e)
  have max (i : Fin 4) (hi : IsLocalMax ϱ (q i)) : IsLocalMax ϱ (p i) := by
    rw [hk]; exact localMax_shift per _ hi
  have min (i : Fin 4) (hi : IsLocalMin ϱ (q i)) : IsLocalMin ϱ (p i) := by
    rw [hk]; exact localMin_shift per _ hi
  have M₀ := max 0 m₀
  have M₁ := max 1 m₁
  have M₂ := min 2 m₂
  have M₃ := min 3 m₃
  have zero (i : Fin 4) : deriv ϱ (p i) = 0 := by
    fin_cases i
    · exact M₀.deriv_eq_zero
    · exact M₁.deriv_eq_zero
    · exact M₂.deriv_eq_zero
    · exact M₃.deriv_eq_zero
  exact ⟨p, hp, injr.of_comp, injr, M₀, M₁, M₂, M₃, fun i => ⟨zero i, vertex h pos (zero i)⟩⟩

end Arche.Lessons.Next.N10Roads.Oval
