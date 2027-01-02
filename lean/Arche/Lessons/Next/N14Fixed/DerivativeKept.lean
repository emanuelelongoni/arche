import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic

/-!
# A differentiable change of names keeps the eigenvalues, a continuous one need not

Certificates for `top.fixed.derivative-kept.proof` and `top.fixed.false-sees-number.witness`.
-/

namespace Arche.Lessons.Next.N14Fixed.DerivativeKept

open Filter Topology

/-- Step 1: differentiate both sides of `h ∘ F = G ∘ h` at `0`. -/
theorem differentiate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G h : E → E}
    {F' G' H : E →L[ℝ] E} (F0 : F 0 = 0) (h0 : h 0 = 0) (hF : HasFDerivAt F F' 0)
    (hG : HasFDerivAt G G' 0) (hh : HasFDerivAt h H 0)
    (conj : ∃ r > 0, ∀ x ∈ Metric.ball (0 : E) r, h (F x) = G (h x)) : H.comp F' = G'.comp H := by
  have h1 : HasFDerivAt (h ∘ F) (H.comp F') 0 := HasFDerivAt.comp 0 (by rwa [F0]) hF
  have h2 : HasFDerivAt (G ∘ h) (G'.comp H) 0 := HasFDerivAt.comp 0 (by rwa [h0]) hh
  obtain ⟨r, hr, hc⟩ := conj
  have e : h ∘ F =ᶠ[𝓝 0] G ∘ h := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx using hc x hx
  exact h1.unique (h2.congr_of_eventuallyEq e)

/-- `top.fixed.derivative-kept.proof`. `F' = DF(0)`, `G' = DG(0)`, and the invertible derivative
`H = Dh(0)`. The derivatives are similar, they have the same characteristic polynomial (so the same
eigenvalues with the same multiplicities, also the complex ones), and for `n = 1` they are equal. -/
theorem derivative_kept {n : ℕ} (_hn : 1 ≤ n) {F G h : (Fin n → ℝ) → (Fin n → ℝ)}
    {F' G' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {H : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)}
    (F0 : F 0 = 0) (_G0 : G 0 = 0) (h0 : h 0 = 0) (hF : HasFDerivAt F F' 0)
    (hG : HasFDerivAt G G' 0) (hh : HasFDerivAt h (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0)
    (conj : ∃ r > 0, ∀ x ∈ Metric.ball (0 : Fin n → ℝ) r, h (F x) = G (h x)) :
    G' = (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp (F'.comp (H.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) ∧
    (G' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).charpoly = (F' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).charpoly ∧
    (n = 1 → G' = F') := by
  have s1 := differentiate F0 h0 hF hG hh conj
  -- Step 2: multiply by the inverse of `H` from the right
  have s2 : G' = (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp (F'.comp (H.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := by
    ext1 v
    have := DFunLike.congr_fun s1 (H.symm v)
    simpa using this.symm
  refine ⟨s2, ?_, ?_⟩
  · have : (G' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = H.toLinearEquiv.conj F' := by
      rw [s2]; ext1; rfl
    rw [this, LinearEquiv.charpoly_conj]
  · rintro rfl
    -- numbers commute
    have scalar : ∀ v, F' v = (F' 1 0) • v := by
      intro v
      have hv : v = v 0 • (1 : Fin 1 → ℝ) := by ext i; fin_cases i; simp
      ext i
      fin_cases i
      conv_lhs => rw [hv, map_smul]
      simp [mul_comm]
    ext1 v
    rw [s2, scalar v]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [scalar (H.symm v), map_smul, H.apply_symm_apply]

/-- The case `n = 1` for functions of one real variable. -/
theorem number_kept {f g h : ℝ → ℝ} {l m d : ℝ} (f0 : f 0 = 0) (h0 : h 0 = 0)
    (hf : HasDerivAt f l 0) (hg : HasDerivAt g m 0) (hh : HasDerivAt h d 0) (hd : d ≠ 0)
    (conj : ∀ x, h (f x) = g (h x)) : l = m := by
  have := differentiate f0 h0 hf.hasFDerivAt hg.hasFDerivAt hh.hasFDerivAt
    ⟨1, one_pos, fun x _ => conj x⟩
  have := DFunLike.congr_fun this 1
  have e : l * d = d * m := by simpa using this
  exact mul_right_cancel₀ hd (e.trans (mul_comm d m))

/-! ## The power as a change of names -/

/-- `h(x) = x^α` for `x ≥ 0` and `h(x) = -|x|^α` for `x < 0`. -/
noncomputable def pw (α x : ℝ) : ℝ := if 0 ≤ x then x ^ α else -|x| ^ α

theorem pw_nonneg {α x : ℝ} (hx : 0 ≤ x) : pw α x = x ^ α := ite_eq_left hx

theorem pw_neg_arg {α x : ℝ} (hx : x < 0) : pw α x = -(-x) ^ α := by
  rw [pw, ite_eq_right hx.not_ge, abs_of_neg hx]

theorem pw_zero {α : ℝ} (hα : 0 < α) : pw α 0 = 0 := by
  rw [pw_nonneg le_rfl, Real.zero_rpow hα.ne']

theorem abs_pw (α x : ℝ) : |pw α x| = |x| ^ α := by
  unfold pw
  split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.rpow_nonneg h α)]
  · rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) α)]

theorem pw_continuous {α : ℝ} (hα : 0 < α) : Continuous (pw α) := by
  have h1 : Continuous fun x : ℝ => x ^ α := Real.continuous_rpow_const hα.le
  refine Continuous.if_le h1 (h1.comp continuous_abs).neg continuous_const continuous_id ?_
  rintro x hx
  subst hx
  simp [ Real.zero_rpow hα.ne']

theorem pw_strictMono {α : ℝ} (hα : 0 < α) : StrictMono (pw α) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · rw [pw_nonneg hx, pw_nonneg (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy hα
  · rw [pw_neg_arg hx]
    have h1 := Real.rpow_pos_of_pos (neg_pos.2 hx) α
    rcases le_or_gt 0 y with hy | hy
    · rw [pw_nonneg hy]
      linarith [Real.rpow_nonneg hy α]
    · rw [pw_neg_arg hy]
      exact neg_lt_neg (Real.rpow_lt_rpow (neg_pos.2 hy).le (neg_lt_neg hxy) hα)

/-- The inverse is given by the same formula with `1 / α`. -/
theorem pw_inv {α : ℝ} (hα : 0 < α) (x : ℝ) : pw (1 / α) (pw α x) = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [pw_nonneg hx, pw_nonneg (Real.rpow_nonneg hx α), ← Real.rpow_mul hx,
      mul_one_div_cancel hα.ne', Real.rpow_one]
  · have h1 := Real.rpow_pos_of_pos (neg_pos.2 hx) α
    rw [pw_neg_arg hx, pw_neg_arg (neg_neg_of_pos h1), neg_neg, ← Real.rpow_mul (neg_pos.2 hx).le,
      mul_one_div_cancel hα.ne', Real.rpow_one, neg_neg]

/-- The homeomorphism of the line. -/
noncomputable def power (α : ℝ) (hα : 0 < α) : ℝ ≃ₜ ℝ where
  toFun := pw α
  invFun := pw (1 / α)
  left_inv := pw_inv hα
  right_inv x := by
    have := pw_inv (one_div_pos.2 hα) x
    rwa [one_div_one_div] at this
  continuous_toFun := pw_continuous hα
  continuous_invFun := pw_continuous (one_div_pos.2 hα)

/-- The power respects products: absolute values and signs. -/
theorem pw_mul {α : ℝ} (hα : 0 < α) (l x : ℝ) : pw α (l * x) = pw α l * pw α x := by
  rcases le_or_gt 0 l with hl | hl <;> rcases le_or_gt 0 x with hx | hx
  · rw [pw_nonneg hl, pw_nonneg hx, pw_nonneg (mul_nonneg hl hx), Real.mul_rpow hl hx]
  · rcases hl.eq_or_lt with rfl | hl'
    · rw [zero_mul, pw_zero hα, zero_mul]
    · rw [pw_nonneg hl, pw_neg_arg hx, pw_neg_arg (mul_neg_of_pos_of_neg hl' hx), ← mul_neg,
        Real.mul_rpow hl (neg_pos.2 hx).le, mul_neg]
  · rcases hx.eq_or_lt with rfl | hx'
    · rw [mul_zero, pw_zero hα, mul_zero]
    · rw [pw_neg_arg hl, pw_nonneg hx, pw_neg_arg (mul_neg_of_neg_of_pos hl hx'), ← neg_mul,
        Real.mul_rpow (neg_pos.2 hl).le hx, neg_mul]
  · rw [pw_neg_arg hl, pw_neg_arg hx, pw_nonneg (mul_pos_of_neg_of_neg hl hx).le, ← neg_mul_neg l x,
      Real.mul_rpow (neg_pos.2 hl).le (neg_pos.2 hx).le, neg_mul_neg]

/-- For `α > 1` the power has the derivative `0` at `0`. -/
theorem pw_deriv {α : ℝ} (hα : 1 < α) : HasDerivAt (pw α) 0 0 := by
  have h0 : 0 < α := one_pos.trans hα
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : Continuous fun t : ℝ => |t| ^ (α - 1) :=
    (Real.continuous_rpow_const (sub_pos.2 hα).le).comp continuous_abs
  have ht : Tendsto (fun t : ℝ => |t| ^ (α - 1)) (𝓝[≠] 0) (𝓝 0) := by
    have := hc.tendsto 0
    rw [abs_zero, Real.zero_rpow (sub_pos.2 hα).ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with t htt
  have hp : 0 < |t| := abs_pos.2 htt
  rw [zero_add, pw_zero h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pw, abs_inv,
    Real.rpow_sub hp, Real.rpow_one, div_eq_inv_mul]

/-- `(1/2)^α = 1/3` for `α = ln 3 / ln 2`. -/
theorem half_to_third : pw (Real.log 3 / Real.log 2) (1 / 2) = 1 / 3 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pw_nonneg (by norm_num), Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv,
    neg_mul, mul_div_cancel₀ _ h2, Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- `top.fixed.false-sees-number.witness`. With `α = ln 3 / ln 2` the map `h` is a homeomorphism, it is
strictly increasing, its inverse has the same formula with `1 / α`, and `h (x / 2) = h x / 3`. So the
claim is false. This `h` has the derivative `0` at `0`; every homeomorphism with this equation that is
differentiable at `0` has the derivative `0` there. -/
theorem false_sees_number :
    (∃ α : ℝ, α = Real.log 3 / Real.log 2 ∧ 1 < α ∧ ∃ h : ℝ ≃ₜ ℝ,
      (∀ x, 0 ≤ x → h x = x ^ α) ∧ (∀ x, x < 0 → h x = -|x| ^ α) ∧ StrictMono h ∧
      (∀ x, 0 ≤ x → h.symm x = x ^ (1 / α)) ∧ (∀ x, x < 0 → h.symm x = -|x| ^ (1 / α)) ∧
      (∀ x, h (1 / 2 * x) = 1 / 3 * h x) ∧ HasDerivAt h 0 0) ∧
    (∀ h : ℝ ≃ₜ ℝ, (∀ x, h (1 / 2 * x) = 1 / 3 * h x) → ∀ d, HasDerivAt h d 0 → d = 0) ∧
    ¬ ∀ l m : ℝ, (∃ h : ℝ ≃ₜ ℝ, ∀ x, h (l * x) = m * h x) → l = m := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 1 < Real.log 3 / Real.log 2 :=
    (one_lt_div hl2).2 (Real.log_lt_log (by norm_num) (by norm_num))
  have h0 := one_pos.trans h1
  have hc : ∀ x, power _ h0 (1 / 2 * x) = 1 / 3 * power _ h0 x := fun x => by
    change pw _ _ = _ * pw _ _
    rw [pw_mul h0, half_to_third]
  refine ⟨⟨_, rfl, h1, power _ h0, fun x hx => ite_eq_left hx, fun x hx => ite_eq_right hx.not_ge,
    pw_strictMono h0, fun x hx => ite_eq_left hx, fun x hx => ite_eq_right hx.not_ge, hc, pw_deriv h1⟩, ?_, ?_⟩
  · intro h hh d hd
    by_contra hne
    have h00 : h 0 = 0 := by
      have := hh 0
      rw [mul_zero] at this
      linarith
    have e := number_kept (l := 1 / 2) (m := 1 / 3) (f := fun x => 1 / 2 * x)
      (g := fun x => 1 / 3 * x) (by simp) h00
      (by simpa only [mul_one, id] using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2))
      (by simpa only [mul_one, id] using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 3)) hd hne hh
    norm_num at e
  · intro claim
    have := claim (1 / 2) (1 / 3) ⟨power _ h0, hc⟩
    norm_num at this

end Arche.Lessons.Next.N14Fixed.DerivativeKept
