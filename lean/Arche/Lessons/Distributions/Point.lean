import Arche.Lessons.Distributions.Support
import Arche.Lessons.Distributions.Higher
open Set Filter TopologicalSpace Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
open Arche.Lessons.Distributions.Support Arche.Lessons.Distributions.Higher
namespace Arche.Lessons.Distributions.Point

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E]
  [FiniteDimensional ℝ E]

/-- The estimate from Taylor's formula: if all derivatives of `f` at `0` of an order less than `m`
are `0`, then `|f(x)| ≤ C |x|^m` for `|x| ≤ 2`. -/
theorem taylor (m : ℕ) : ∀ f : E → ℂ, ContDiff ℝ ∞ f →
    (∀ α : Fin n → ℕ, order α < m → D α f 0 = 0) →
    ∃ C, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ 2 → ‖f x‖ ≤ C * ‖x‖ ^ m := by
  induction m with
  | zero =>
    intro f hf _
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    exact ⟨|C|, abs_nonneg _, fun x hx => by
      simpa using (hC x (by simpa using hx)).trans (le_abs_self C)⟩
  | succ m ih =>
    intro f hf h0
    choose C hC hb using fun i => ih (pd i f) (pd_smooth hf i) fun α hα => by
      rw [← D_succ' hf]; exact h0 _ (by rw [order_add_single]; omega)
    let c (i : Fin n) : ℝ := ‖LinearMap.toContinuousLinearMap (coord i : E →ₗ[ℝ] ℝ)‖
    let B := ∑ i, c i * C i
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hC i)
    -- The derivative is at most `B |y|^m`.
    have der (y : E) (hy : ‖y‖ ≤ 2) : ‖fderiv ℝ f y‖ ≤ B * ‖y‖ ^ m := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      conv_lhs => rw [← sum_coord v]
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [map_smul, norm_smul]
      have h1 : ‖coord i v‖ ≤ c i * ‖v‖ :=
        (LinearMap.toContinuousLinearMap (coord i : E →ₗ[ℝ] ℝ)).le_opNorm v
      calc ‖coord i v‖ * ‖fderiv ℝ f y (e i)‖ ≤ (c i * ‖v‖) * (C i * ‖y‖ ^ m) :=
            mul_le_mul h1 (hb i y hy) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    refine ⟨B, hB, fun x hx => ?_⟩
    -- Integrate from `0` to `x`.
    have := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
      (C := B * ‖x‖ ^ m) (fun y _ => hf.differentiable (by simp) y) (fun y hy => by
        have hy' : ‖y‖ ≤ ‖x‖ := by simpa using hy
        exact (der y (hy'.trans hx)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hy' m) hB))
      (mem_closedBall_self (norm_nonneg x)) (y := x) (by simp)
    have f0 : f 0 = 0 := by simpa using h0 0 (by simp)
    rw [f0, sub_zero, sub_zero] at this
    rw [pow_succ, ← mul_assoc]; exact this

omit [FiniteDimensional ℝ E] in
/-- `∂^α (χ(x/ε)) = ε^{-|α|} (∂^α χ)(x/ε)`. -/
lemma W_dilate (c : ℝ) (f : E → ℂ) (w : List (Fin n)) (x : E) :
    W w (fun y => f (c • y)) x = (c : ℂ) ^ w.length * W w f (c • x) := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    rw [W_cons, show W w (fun y => f (c • y)) = (c : ℂ) ^ w.length • fun y => W w f (c • y) from
      funext ih, pd_const_smul, Pi.smul_apply, pd, fderiv_comp_smul, List.length_cons, pow_succ,
      W_cons, pd]
    simp; ring

variable {T : Distr (⊤ : Opens E)}

set_option maxHeartbeats 800000 in
/-- Step 1. If `T` is `0` outside of the origin and `|T(φ)| ≤ C ‖φ‖_N` on the ball with the radius
`2`, then `T(φ) = 0` for each `φ` whose derivatives at `0` up to the order `N` are `0`. -/
theorem vanish (h0 : Vanishes T {0}ᶜ) {N : ℕ} {C : ℝ} (hC : 0 < C)
    (hT : Estimate T.1 (closedBall 0 2) N C) (φ : Test (⊤ : Opens E))
    (hφ : ∀ α : Fin n → ℕ, order α ≤ N → D α φ 0 = 0) : T φ = 0 := by
  obtain ⟨χ, h1, h2⟩ := exists_cutoff (E := E)
  -- Taylor's formula for all `∂^β φ` with `|β| ≤ N`.
  have tay (β : {β : Fin n → ℕ // order β ≤ N}) : ∃ A, 0 ≤ A ∧ ∀ x, ‖x‖ ≤ 2 →
      ‖D β.1 φ x‖ ≤ A * ‖x‖ ^ (N + 1 - order β.1) :=
    taylor _ _ (D_smooth φ.smooth _) fun α hα => by
      rw [D_D φ.smooth]
      exact hφ _ (by
        have : order (α + β.1) = order α + order β.1 := by simp [order, Finset.sum_add_distrib]
        have := β.2
        omega)
  choose A hA htay using tay
  let C₁ := ∑ β, A β
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun β _ => hA β
  let C₂ := cnorm N χ
  have hC₂ : 0 ≤ C₂ := cnorm_nonneg _ _
  let C₄ := 2 ^ N * (C₁ * 2 ^ (N + 1)) * C₂
  -- The estimate for each `ε`.
  have key {ε : ℝ} (hε : ε ∈ Ioo 0 1) : ‖T φ‖ ≤ C * (C₄ * ε) := by
    obtain ⟨hε0, hε1⟩ := hε
    let χε : E → ℂ := fun x => χ (ε⁻¹ • x)
    have sχ : ContDiff ℝ ∞ χε := χ.smooth.comp (contDiff_const_smul _)
    have dχ (γ : Fin n → ℕ) (hγ : order γ ≤ N) (x : E) :
        ‖D γ χε x‖ ≤ C₂ * ε ^ (-(order γ : ℤ)) := by
      rw [D, W_dilate, length_word, norm_mul, norm_pow, Complex.norm_real, norm_inv,
        Real.norm_of_nonneg hε0.le, mul_comm, zpow_neg, zpow_natCast, inv_pow]
      exact mul_le_mul_of_nonneg_right (D_le χ hγ _) (by positivity)
    have zχ (x : E) (hx : 2 * ε ≤ ‖x‖) : χε x = 0 := h2 _ (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hε0.le, ← div_eq_inv_mul]
      exact (le_div_iff₀ hε0).2 hx)
    let φε : Test (⊤ : Opens E) := mT χε sχ.contDiffOn φ
    -- `φ - φ_ε` is `0` near `0`, so `T(φ) = T(φ_ε)`.
    have same : T φ = T φε := by
      have h3 : T (φ - φε) = 0 := h0 _ fun x hx => by
        rintro rfl
        refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
        filter_upwards [ball_mem_nhds (0 : E) hε0] with y hy
        have : χε y = 1 := h1 _ (by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hε0.le, ← div_eq_inv_mul]
          exact (div_le_one hε0).2 (by simpa using (mem_ball.1 hy).le))
        simp [φε, this]
      rw [map_sub] at h3
      exact sub_eq_zero.1 h3
    have off (x : E) (hx : x ∉ closedBall (0 : E) (2 * ε)) : φε x = 0 := by
      have : 2 * ε ≤ ‖x‖ := by simp at hx; exact hx.le
      simp [φε, zχ x this]
    have off2 : ∀ x ∉ closedBall (0 : E) 2, φε x = 0 := fun x hx =>
      off x fun H => hx (closedBall_subset_closedBall (by linarith) H)
    rw [same]
    refine (hT φε off2).trans (mul_le_mul_of_nonneg_left (cnorm_le fun α hα x => ?_) hC.le)
    have hC₄ : 0 ≤ C₄ * ε := by positivity
    by_cases hx : x ∈ closedBall (0 : E) (2 * ε)
    · have hx' : ‖x‖ ≤ 2 * ε := by simpa using hx
      -- The product rule.
      have := mul_bound isOpen_univ (mem_univ x) hε0 N φ χε φ.smooth.contDiffOn sχ.contDiffOn
        (C₁ * 2 ^ (N + 1)) C₂ ((N + 1 : ℕ) : ℤ) (fun β hβ => by
          rw [← Nat.cast_sub (by omega), zpow_natCast]
          calc ‖D β φ x‖ ≤ A ⟨β, hβ⟩ * ‖x‖ ^ (N + 1 - order β) := htay ⟨β, hβ⟩ x (by linarith)
            _ ≤ C₁ * (2 * ε) ^ (N + 1 - order β) := by
              refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hx' _) (by positivity) hC₁
              exact Finset.single_le_sum (f := A) (fun β _ => hA β) (Finset.mem_univ _)
            _ = C₁ * 2 ^ (N + 1 - order β) * ε ^ (N + 1 - order β) := by rw [mul_pow]; ring
            _ ≤ C₁ * 2 ^ (N + 1) * ε ^ (N + 1 - order β) := by
              gcongr
              · norm_num
              · omega)
        (fun γ hγ => dχ γ hγ x) α hα
      have e : (φε : E → ℂ) = φ * χε := funext fun y => mul_comm (χε y) (φ y)
      rw [e]
      refine this.trans ?_
      rw [← Nat.cast_sub (by omega), zpow_natCast]
      have p1 : ε ^ (N + 1 - order α) ≤ ε := by
        simpa using pow_le_pow_of_le_one hε0.le hε1.le (show 1 ≤ N + 1 - order α by omega)
      have p2 : (2 : ℝ) ^ order α ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hα
      calc 2 ^ order α * (C₁ * 2 ^ (N + 1)) * C₂ * ε ^ (N + 1 - order α)
          ≤ 2 ^ N * (C₁ * 2 ^ (N + 1)) * C₂ * ε := by gcongr
        _ = C₄ * ε := rfl
    · have : D α φε x = 0 := image_eq_zero_of_notMem_tsupport fun H =>
        hx (tsupport_sub (isCompact_closedBall _ _) off (W_support _ _ H))
      rw [this, norm_zero]; exact hC₄
  have lim : Tendsto (fun ε : ℝ => C * (C₄ * ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => C * (C₄ * ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.1 (ge_of_tendsto lim
    (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun ε hε => key hε))

/-- `ana.distributions.point.proof`. Let `T` be a distribution on `ℝⁿ` whose support is contained in
`{0}`. Then there are `N` and unique numbers `c_α` with `T = ∑_{|α| ≤ N} c_α ∂^α δ`. -/
theorem point (T : Distr (⊤ : Opens E)) (hT : support T ⊆ {0}) :
    ∃ N, ∃! c : {α : Fin n → ℕ // order α ≤ N} → ℂ, T = ∑ α, c α • DD α.1 (delta 0) := by
  have h0 : Vanishes T {0}ᶜ := fun φ hφ =>
    (support_subset_iff isClosed_singleton).1 hT φ fun x hx => ⟨trivial, hφ hx⟩
  obtain ⟨N, C, hC, hE⟩ := T.estimate (isCompact_closedBall (0 : E) 2) fun _ _ => trivial
  obtain ⟨χ, h1, -⟩ := exists_cutoff (E := E)
  have sign (k : ℕ) : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have δ_apply (α : Fin n → ℕ) (φ : Test (⊤ : Opens E)) :
      DD α (delta 0) φ = (-1) ^ order α * D α φ 0 := by rw [DD_apply]; simp
  refine ⟨N, fun α => (-1) ^ order α.1 * T (cutMono χ α.1), ?_, fun c hc => ?_⟩
  · -- Step 2. Subtract the Taylor polynomial, cut off by `χ`.
    ext φ
    let ψ : Test (⊤ : Opens E) :=
      φ - ∑ α : {α : Fin n → ℕ // order α ≤ N}, D α.1 φ 0 • cutMono χ α.1
    have hψ : T ψ = 0 := vanish h0 hC hE ψ fun β hβ => by
      have e : D β ψ 0 = delta (0 : E) (DT β ψ) := by simp
      have lin : IsLinearMap ℂ fun φ : Test (⊤ : Opens E) => D β φ 0 :=
        ⟨fun a b => congrFun (W_add' a.smooth b.smooth _) 0,
          fun a b => congrFun (W_const_smul a _ _) 0⟩
      change lin.mk' _ ψ = 0
      simp only [ψ, map_sub, map_sum, map_smul]
      change D β φ 0 - ∑ α : {α : Fin n → ℕ // order α ≤ N}, D α.1 φ 0 • D β (cutMono χ α.1) 0 = 0
      rw [Finset.sum_eq_single ⟨β, hβ⟩]
      · simp [D_cutMono h1]
      · intro α _ hα
        have : β ≠ α.1 := fun H => hα (Subtype.ext H.symm)
        simp [D_cutMono h1, this]
      · simp
    have hsum : T φ = ∑ α : {α : Fin n → ℕ // order α ≤ N}, D α.1 φ 0 * T (cutMono χ α.1) := by
      simp only [ψ, map_sub, map_sum, map_smul] at hψ
      exact sub_eq_zero.1 hψ
    rw [hsum, Distr.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Distr.smul_apply, δ_apply]
    linear_combination (-(D α.1 φ 0 * T (cutMono χ α.1))) * sign (order α.1)
  · -- The numbers are unique: insert `(x^β/β!) χ`.
    ext β
    rw [hc, Distr.sum_apply, Finset.sum_eq_single β]
    · rw [Distr.smul_apply, δ_apply, D_cutMono h1]
      simp only [ite_true]
      linear_combination (-c β) * sign (order β.1)
    · intro α _ hα
      have : α.1 ≠ β.1 := fun H => hα (Subtype.ext H)
      rw [Distr.smul_apply, δ_apply, D_cutMono h1]
      simp [this]
    · simp

end Arche.Lessons.Distributions.Point
