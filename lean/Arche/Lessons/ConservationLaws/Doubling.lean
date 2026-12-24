import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Arche.Lessons.ConservationLaws.Shared

/-!
# Doubling the variables

The first step of `ana.conservation.kruzhkov.proof`: two entropy solutions satisfy
`∫∫ (|u-v| φ_t + q(u,v) φ_x) ≥ 0`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Arche.Lessons.ConservationLaws.Doubling
noncomputable section

instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ### `q` is Lipschitz continuous -/

section Lip
variable {f : ℝ → ℝ} {M L : ℝ}

lemma f_lip (hf : ContDiff ℝ 1 f) (hL : ∀ r ∈ Icc (-M) M, |deriv f r| ≤ L) {a b : ℝ}
    (ha : a ∈ Icc (-M) M) (hb : b ∈ Icc (-M) M) : |f a - f b| ≤ L * |a - b| :=
  (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf.differentiable (by simp) x) hL hb ha

/-- `|q(a,b)| ≤ L|a-b|`. -/
lemma q_abs (hf : ContDiff ℝ 1 f) (hL : ∀ r ∈ Icc (-M) M, |deriv f r| ≤ L) {a b : ℝ}
    (ha : a ∈ Icc (-M) M) (hb : b ∈ Icc (-M) M) : |q f a b| ≤ L * |a - b| := by
  have h := f_lip hf hL ha hb
  rcases le_total a b with hab | hab
  · rw [q_of_le hab, abs_sub_comm]; exact h
  · rw [q_of_ge hab]; exact h

/-- `q` is Lipschitz continuous in the first variable. -/
lemma q_lip (hf : ContDiff ℝ 1 f) (hL : ∀ r ∈ Icc (-M) M, |deriv f r| ≤ L) {a a' b : ℝ}
    (ha : a ∈ Icc (-M) M) (ha' : a' ∈ Icc (-M) M) (hb : b ∈ Icc (-M) M) :
    |q f a b - q f a' b| ≤ L * |a - a'| := by
  have cross : ∀ {x y : ℝ}, x ∈ Icc (-M) M → y ∈ Icc (-M) M → x ≤ b → b ≤ y →
      |q f x b - q f y b| ≤ L * |x - y| := by
    intro x y hx hy h1 h2
    have e1 := f_lip hf hL hx hb
    have e2 := f_lip hf hL hy hb
    rw [abs_of_nonpos (sub_nonpos.mpr h1)] at e1
    rw [abs_of_nonneg (sub_nonneg.mpr h2)] at e2
    rw [q_of_le h1, q_of_ge h2, abs_of_nonpos (sub_nonpos.mpr (h1.trans h2)),
      show f b - f x - (f y - f b) = -(f x - f b) - (f y - f b) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]; linarith
  have h := f_lip hf hL ha ha'
  rcases le_total a b with h1 | h1 <;> rcases le_total a' b with h2 | h2
  · rw [q_of_le h1, q_of_le h2, show f b - f a - (f b - f a') = -(f a - f a') by ring, abs_neg]; exact h
  · exact cross ha ha' h1 h2
  · rw [abs_sub_comm, abs_sub_comm a]; exact cross ha' ha h2 h1
  · rw [q_of_ge h1, q_of_ge h2, show f a - f b - (f a' - f b) = f a - f a' by ring]; exact h

end Lip

/-! ### Shifts are continuous in the mean -/

lemma shift_tendsto {g : ℝ × ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun z => ∫ p, |g (p + z) - g p|) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨h, ch, eh, hh, ih⟩ := hg.exists_hasCompactSupport_integral_sub_le (ε := ε/4) (by positivity)
  -- for a continuous function with compact support
  have lim : Tendsto (fun z => ∫ p, |h (p + z) - h p|) (𝓝 0) (𝓝 0) := by
    obtain ⟨C, hC⟩ := ch.exists_bound_of_continuous hh
    have cK : IsCompact ((fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1 - x.2) ''
        (tsupport h ×ˢ Metric.closedBall 0 1)) :=
      (ch.isCompact.prod (isCompact_closedBall _ _)).image (by fun_prop)
    have e0 : (0:ℝ) = ∫ p : ℝ × ℝ, |h (p + 0) - h p| := by simp
    conv => rhs; rw [e0]
    refine tendsto_integral_filter_of_dominated_convergence (Set.indicator _ fun _ => C + C)
      (Eventually.of_forall fun z => ((hh.comp (by fun_prop)).sub hh).abs.aestronglyMeasurable) ?_
      ((integrable_indicator_iff cK.measurableSet).mpr (integrableOn_const cK.measure_lt_top.ne))
      (Eventually.of_forall fun p => ?_)
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) one_pos] with z hz
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_abs]
      by_cases hp : p ∈ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1 - x.2) ''
        (tsupport h ×ˢ Metric.closedBall 0 1)
      · rw [indicator_of_mem hp]
        exact (abs_sub _ _).trans (add_le_add (hC _) (hC _))
      · rw [indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport fun h' => hp
          ⟨(p + z, z), ⟨h', hz⟩, by simp⟩, image_eq_zero_of_notMem_tsupport fun h' => hp
          ⟨(p, 0), ⟨h', by simp⟩, by simp⟩]
        simp
    · have : Continuous fun z => |h (p + z) - h p| := by fun_prop
      exact this.tendsto 0
  filter_upwards [(Metric.tendsto_nhds.mp lim) (ε/4) (by positivity)] with z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hz ⊢
  have i1 : Integrable fun p => |g p - h p| := (hg.sub ih).abs
  have i1' : Integrable fun p => |g (p + z) - h (p + z)| := i1.comp_add_right z
  have i2 : Integrable fun p => |h (p + z) - h p| := ((ih.comp_add_right z).sub ih).abs
  have e1 : ∫ p, |g (p + z) - h (p + z)| = ∫ p, |g p - h p| :=
    integral_add_right_eq_self (fun p => |g p - h p|) z
  have eh' : ∫ p, |g p - h p| ≤ ε/4 := eh
  calc ∫ p, |g (p + z) - g p| ≤ ∫ p, (|g (p + z) - h (p + z)| + |h (p + z) - h p| + |g p - h p|) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((i1'.add i2).add i1) (Eventually.of_forall fun p => ?_)
        have e : g (p + z) - g p = (g (p + z) - h (p + z)) + (h (p + z) - h p) + -(g p - h p) := by ring
        simp only
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        gcongr
        exact abs_add_le _ _
    _ = (∫ p, |g (p + z) - h (p + z)|) + (∫ p, |h (p + z) - h p|) + ∫ p, |g p - h p| := by
        rw [integral_add (f := fun p => |g (p + z) - h (p + z)| + |h (p + z) - h p|) (i1'.add i2) i1,
          integral_add i1' i2]
    _ < ε := by rw [e1]; linarith

/-- For a bounded measurable function the shifts converge in the mean on bounded sets. -/
lemma shift_local {w : ℝ × ℝ → ℝ} {M : ℝ} (hw : Measurable w) (bw : ∀ p, |w p| ≤ M) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) : Tendsto (fun z => ∫ p in K, |w (p + z) - w p|) (𝓝 0) (𝓝 0) := by
  let K' := (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1 + x.2) '' (K ×ˢ Metric.closedBall 0 1)
  have cK : IsCompact K' := (hK.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have ig : Integrable (K'.indicator w) := (integrable_indicator_iff cK.measurableSet).mpr
    ((integrableOn_const (C := M) cK.measure_lt_top.ne).mono' hw.aestronglyMeasurable
      (Eventually.of_forall bw))
  refine squeeze_zero' (Eventually.of_forall fun z => integral_nonneg fun _ => abs_nonneg _) ?_
    (shift_tendsto ig)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) one_pos] with z hz
  have : ∫ p in K, |w (p + z) - w p| = ∫ p in K, |K'.indicator w (p + z) - K'.indicator w p| := by
    refine setIntegral_congr_fun hK.measurableSet fun p hp => ?_
    rw [indicator_of_mem (show p + z ∈ K' from ⟨(p, z), ⟨hp, hz⟩, rfl⟩),
      indicator_of_mem (show p ∈ K' from ⟨(p, 0), ⟨hp, by simp⟩, by simp⟩)]
  rw [this]
  exact setIntegral_le_integral ((ig.comp_add_right z).sub ig).abs
    (Eventually.of_forall fun _ => abs_nonneg _)

/-! ### The kernel -/

/-- `κ(r,θ) = ρ_δ(r) ρ_δ(θ)`. -/
lemma kernel {δ : ℝ} (hδ : 0 < δ) : ∃ κ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ z, 0 ≤ κ z) ∧ ∫ z, κ z = 1 ∧
    tsupport κ ⊆ Metric.closedBall 0 δ := by
  let b : ContDiffBump (0:ℝ) := ⟨δ/2, δ, by positivity, by linarith⟩
  let ρ : ℝ → ℝ := b.normed volume
  have z : ∀ r : ℝ, r ∉ Metric.closedBall 0 δ → ρ r = 0 := fun r hr => by
    have : r ∉ tsupport (b.normed volume) := by rw [b.tsupport_normed_eq]; exact hr
    exact image_eq_zero_of_notMem_tsupport this
  refine ⟨fun z => ρ z.1 * ρ z.2, ?_, fun z => mul_nonneg (b.nonneg_normed _) (b.nonneg_normed _), ?_, ?_⟩
  · exact (b.contDiff_normed.comp contDiff_fst).mul (b.contDiff_normed.comp contDiff_snd)
  · rw [Measure.volume_eq_prod, integral_prod_mul ρ ρ, b.integral_normed, one_mul]
  · refine closure_minimal (fun p hp => ?_) Metric.isClosed_closedBall
    have h1 : p.1 ∈ Metric.closedBall (0:ℝ) δ := by
      by_contra h; exact hp (by simp only [z _ h, zero_mul])
    have h2 : p.2 ∈ Metric.closedBall (0:ℝ) δ := by
      by_contra h; exact hp (by simp only [z _ h, mul_zero])
    have : p ∈ Metric.closedBall ((0:ℝ), (0:ℝ)) δ := by
      rw [← closedBall_prod_same]; exact ⟨h1, h2⟩
    exact this

/-! ### The test functions `Φ` -/

section Phi
variable {φ κ : ℝ × ℝ → ℝ}

/-- `Φ(p,p') = φ((p+p')/2) κ((p-p')/2)`. -/
def Phi (φ κ : ℝ × ℝ → ℝ) (p p' : ℝ × ℝ) : ℝ :=
  φ ((1/2 : ℝ) • (p + p')) * κ ((1/2 : ℝ) • (p - p'))

/-- For small `δ` the function `Φ(·,p')` is a test function for `t > 0`. -/
lemma phi_test (hφ : Test Upper φ) (hκ : ContDiff ℝ ∞ κ) {δ : ℝ}
    (hs : tsupport κ ⊆ Metric.closedBall 0 δ) (hδ : ∀ p ∈ tsupport φ, δ < p.2) (p' : ℝ × ℝ) :
    Test Upper fun p => Phi φ κ p p' := by
  let A : Set (ℝ × ℝ) := {p | (1/2 : ℝ) • (p + p') ∈ tsupport φ ∧ (1/2 : ℝ) • (p - p') ∈ tsupport κ}
  have clA : IsClosed A := ((isClosed_tsupport φ).preimage (by fun_prop)).inter
    ((isClosed_tsupport κ).preimage (by fun_prop))
  have sum : ∀ p, (1/2 : ℝ) • (p + p') + (1/2 : ℝ) • (p - p') = p := fun p => by module
  have cκ : IsCompact (tsupport κ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport κ) hs
  have cA : IsCompact A := ((hφ.compact.isCompact.prod cκ).image
    (f := fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1 + x.2) (by fun_prop)).of_isClosed_subset clA
    fun p hp => ⟨(_, _), hp, sum p⟩
  have sub : tsupport (fun p => Phi φ κ p p') ⊆ A := by
    refine closure_minimal (fun p hp => ?_) clA
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  refine ⟨?_, cA.of_isClosed_subset (isClosed_tsupport _) sub, sub.trans fun p hp => ?_⟩
  · exact (hφ.smooth.comp (by fun_prop)).mul (hκ.comp (by fun_prop))
  · have h1 := hδ _ hp.1
    have h2 := mem_closedBall_zero_iff.mp (hs hp.2)
    have h3 := (abs_le.mp ((norm_snd_le ((1/2 : ℝ) • (p - p'))).trans h2)).1
    have e := congrArg Prod.snd (sum p)
    simp only [Prod.snd_add] at e
    change 0 < p.2
    rw [← e]
    linarith

/-- The derivative of `Φ` in the first pair of variables. -/
lemma phi_deriv (hφ : Differentiable ℝ φ) (hκ : Differentiable ℝ κ) (p p' e : ℝ × ℝ) :
    fderiv ℝ (fun p => Phi φ κ p p') p e = 1/2 * (φ ((1/2 : ℝ) • (p + p')) * fderiv ℝ κ ((1/2 : ℝ) • (p - p')) e
      + fderiv ℝ φ ((1/2 : ℝ) • (p + p')) e * κ ((1/2 : ℝ) • (p - p'))) := by
  have a1 : HasFDerivAt (fun p : ℝ × ℝ => (1/2 : ℝ) • (p + p')) ((1/2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    ((hasFDerivAt_id p).add_const p').fun_const_smul (1/2 : ℝ)
  have a2 : HasFDerivAt (fun p : ℝ × ℝ => (1/2 : ℝ) • (p - p')) ((1/2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    ((hasFDerivAt_id p).sub_const p').fun_const_smul (1/2 : ℝ)
  have := (((hφ _).hasFDerivAt.comp p a1).mul ((hκ _).hasFDerivAt.comp p a2)).fderiv
  change fderiv ℝ ((φ ∘ _) * (κ ∘ _)) p e = _
  rw [this]
  simp
  ring

/-- The derivative of `Φ` in the second pair of variables: the derivative of `κ` has the opposite sign. -/
lemma phi_deriv' (hφ : Differentiable ℝ φ) (hκ : Differentiable ℝ κ) (p p' e : ℝ × ℝ) :
    fderiv ℝ (fun p' => Phi φ κ p p') p' e = 1/2 * (-(φ ((1/2 : ℝ) • (p + p')) * fderiv ℝ κ ((1/2 : ℝ) • (p - p')) e)
      + fderiv ℝ φ ((1/2 : ℝ) • (p + p')) e * κ ((1/2 : ℝ) • (p - p'))) := by
  have a1 : HasFDerivAt (fun p' : ℝ × ℝ => (1/2 : ℝ) • (p + p')) ((1/2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p' :=
    ((hasFDerivAt_id p').const_add p).fun_const_smul (1/2 : ℝ)
  have a2 : HasFDerivAt (fun p' : ℝ × ℝ => (1/2 : ℝ) • (p - p')) ((1/2 : ℝ) • -ContinuousLinearMap.id ℝ (ℝ × ℝ)) p' :=
    ((hasFDerivAt_id p').const_sub p).fun_const_smul (1/2 : ℝ)
  have := (((hφ _).hasFDerivAt.comp p' a1).mul ((hκ _).hasFDerivAt.comp p' a2)).fderiv
  change fderiv ℝ ((φ ∘ _) * (κ ∘ _)) p' e = _
  rw [this]
  simp
  ring

/-- `Φ` is symmetric up to a reflection of `κ`. -/
lemma phi_swap (p p' : ℝ × ℝ) : Phi φ κ p p' = Phi φ (fun z => κ (-z)) p' p := by
  simp only [Phi]
  rw [add_comm p, ← smul_neg, neg_sub]

end Phi

/-- A bounded measurable function times a continuous function with compact support. -/
lemma integrable_mul {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {w c : E → ℝ} {C : ℝ} (hw : Measurable w) (bw : ∀ x, |w x| ≤ C)
    (hc : Continuous c) (hs : HasCompactSupport c) : Integrable (fun x => w x * c x) μ :=
  (hc.integrable_of_hasCompactSupport hs).bdd_mul hw.aestronglyMeasurable (Eventually.of_forall bw)

/-! ### Step 1 -/

section Main
variable {f : ℝ → ℝ} {M L : ℝ} {u v φ : ℝ × ℝ → ℝ}

/-- `g(r,θ)` of the prose; `z = (r,θ)`. -/
def G (f : ℝ → ℝ) (u v φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ X, (|u (X + z) - v (X - z)| * dt φ X + q f (u (X + z)) (v (X - z)) * dx φ X)

/-- The sum of the two inequalities after the substitution `x = X+r`, `y = X-r`, `t = T+θ`, `τ = T-θ`. -/
lemma averaged (hf : ContDiff ℝ 1 f) (hu : Measurable u) (hv : Measurable v) (bu : ∀ p, |u p| ≤ M)
    (bv : ∀ p, |v p| ≤ M) (hL : ∀ r ∈ Icc (-M) M, |deriv f r| ≤ L)
    (eu : ∀ k φ, Test Upper φ → (∀ p, 0 ≤ φ p) → 0 ≤ pair Upper (fun p => |u p - k|) (fun p => q f (u p) k) φ)
    (ev : ∀ k φ, Test Upper φ → (∀ p, 0 ≤ φ p) → 0 ≤ pair Upper (fun p => |v p - k|) (fun p => q f (v p) k) φ)
    (hφ : Test Upper φ) (h0 : ∀ p, 0 ≤ φ p) {κ : ℝ × ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (κ0 : ∀ z, 0 ≤ κ z) {δ : ℝ}
    (hs : tsupport κ ⊆ Metric.closedBall 0 δ) (hδ : ∀ p ∈ tsupport φ, δ < p.2) :
    Integrable (fun z => κ z * G f u v φ z) ∧ 0 ≤ ∫ z, κ z * G f u v φ z := by
  have cκ : IsCompact (tsupport κ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport κ) hs
  have dφ : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
  have dκ : Differentiable ℝ κ := hκ.differentiable (by simp)
  have cDφ : ∀ e, Continuous fun p => fderiv ℝ φ p e := fun e =>
    (hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have cDκ : ∀ e, Continuous fun p => fderiv ℝ κ p e := fun e =>
    (hκ.continuous_fderiv (by simp)).clm_apply continuous_const
  have zDφ : ∀ e, ∀ p ∉ tsupport φ, fderiv ℝ φ p e = 0 := fun e p hp => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_fderiv_subset ℝ h)]; rfl
  have zDκ : ∀ e, ∀ p ∉ tsupport κ, fderiv ℝ κ p e = 0 := fun e p hp => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_fderiv_subset ℝ h)]; rfl
  have zφ : ∀ p ∉ tsupport φ, φ p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  have zκ : ∀ p ∉ tsupport κ, κ p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  -- the bounded factors
  have mw : ∀ {A : Type} [MeasurableSpace A] {α β : A → ℝ × ℝ}, Measurable α → Measurable β →
      Measurable (fun x => |u (α x) - v (β x)|) ∧ Measurable fun x => q f (u (α x)) (v (β x)) :=
    fun ha hb => ⟨((hu.comp ha).sub (hv.comp hb)).norm,
      (q_continuous hf.continuous).measurable.comp ((hu.comp ha).prodMk (hv.comp hb))⟩
  have L0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 (by
    have := (abs_nonneg _).trans (bu 0); exact ⟨by linarith, this⟩))
  have bw : ∀ p p', |(|u p - v p'|)| ≤ 2 * M := fun p p' => by
    rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [bu p, bv p'])
  have bq : ∀ p p', |q f (u p) (v p')| ≤ L * (2 * M) := fun p p' =>
    (q_abs hf hL (abs_le.mp (bu p)) (abs_le.mp (bv p'))).trans
      (mul_le_mul_of_nonneg_left (by have := bw p p'; rwa [abs_abs] at this) L0)
  -- products `A((p+p')/2) B((p-p')/2)` have compact support
  have cs : ∀ {A B : ℝ × ℝ → ℝ}, (∀ p ∉ tsupport φ, A p = 0) → (∀ p ∉ tsupport κ, B p = 0) →
      HasCompactSupport fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
        A ((1/2 : ℝ) • (x.1 + x.2)) * B ((1/2 : ℝ) • (x.1 - x.2)) := by
    intro A B hA hB
    refine HasCompactSupport.intro ((hφ.compact.isCompact.prod cκ).image
      (f := fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1 + x.2, x.1 - x.2)) (by fun_prop)) fun x hx => ?_
    by_cases h1 : (1/2 : ℝ) • (x.1 + x.2) ∈ tsupport φ
    · by_cases h2 : (1/2 : ℝ) • (x.1 - x.2) ∈ tsupport κ
      · exact absurd ⟨(_, _), ⟨h1, h2⟩, by ext1 <;> simp only <;> module⟩ hx
      · rw [hB _ h2, mul_zero]
    · rw [hA _ h1, zero_mul]
  -- the two integrands
  let D : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun e x => fderiv ℝ (fun p => Phi φ κ p x.2) x.1 e
  let D' : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun e x => fderiv ℝ (fun p' => Phi φ κ x.1 p') x.2 e
  have cA : ∀ e, Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
      φ ((1/2 : ℝ) • (x.1 + x.2)) * fderiv ℝ κ ((1/2 : ℝ) • (x.1 - x.2)) e) := fun e =>
    (hφ.smooth.continuous.comp (by fun_prop)).mul ((cDκ e).comp (by fun_prop))
  have cB : ∀ e, Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
      fderiv ℝ φ ((1/2 : ℝ) • (x.1 + x.2)) e * κ ((1/2 : ℝ) • (x.1 - x.2))) := fun e =>
    ((cDφ e).comp (by fun_prop)).mul (hκ.continuous.comp (by fun_prop))
  have hD : ∀ e, Continuous (D e) ∧ HasCompactSupport (D e) := fun e => by
    have : D e = fun x => 1/2 * (φ ((1/2 : ℝ) • (x.1 + x.2)) * fderiv ℝ κ ((1/2 : ℝ) • (x.1 - x.2)) e
      + fderiv ℝ φ ((1/2 : ℝ) • (x.1 + x.2)) e * κ ((1/2 : ℝ) • (x.1 - x.2))) :=
      funext fun x => phi_deriv dφ dκ _ _ _
    rw [this]
    exact ⟨continuous_const.mul ((cA e).add (cB e)), ((cs zφ (zDκ e)).add (cs (zDφ e) zκ)).mul_left⟩
  have hD' : ∀ e, Continuous (D' e) ∧ HasCompactSupport (D' e) := fun e => by
    have : D' e = fun x => 1/2 * (-(φ ((1/2 : ℝ) • (x.1 + x.2)) * fderiv ℝ κ ((1/2 : ℝ) • (x.1 - x.2)) e)
      + fderiv ℝ φ ((1/2 : ℝ) • (x.1 + x.2)) e * κ ((1/2 : ℝ) • (x.1 - x.2))) :=
      funext fun x => phi_deriv' dφ dκ _ _ _
    rw [this]
    exact ⟨continuous_const.mul ((cA e).neg.add (cB e)), ((cs zφ (zDκ e)).neg.add (cs (zDφ e) zκ)).mul_left⟩
  let F1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x =>
    |u x.1 - v x.2| * D (0, 1) x + q f (u x.1) (v x.2) * D (1, 0) x
  let F2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x =>
    |u x.1 - v x.2| * D' (0, 1) x + q f (u x.1) (v x.2) * D' (1, 0) x
  have m0 := mw (A := (ℝ × ℝ) × (ℝ × ℝ)) measurable_fst measurable_snd
  have i1 : Integrable F1 (volume.prod volume) :=
    (integrable_mul m0.1 (fun x => bw _ _) (hD _).1 (hD _).2).add
      (integrable_mul m0.2 (fun x => bq _ _) (hD _).1 (hD _).2)
  have i2 : Integrable F2 (volume.prod volume) :=
    (integrable_mul m0.1 (fun x => bw _ _) (hD' _).1 (hD' _).2).add
      (integrable_mul m0.2 (fun x => bq _ _) (hD' _).1 (hD' _).2)
  -- outside of `t > 0` a test function contributes nothing
  have full : ∀ {U F ψ : ℝ × ℝ → ℝ}, Test Upper ψ →
      pair Upper U F ψ = ∫ p, (U p * dt ψ p + F p * dx ψ p) := fun hψ =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [dt_zero fun h => hp (hψ.sub h), dx_zero fun h => hp (hψ.sub h)]; ring
  have Φ0 : ∀ p p', 0 ≤ Phi φ κ p p' := fun p p' => mul_nonneg (h0 _) (κ0 _)
  -- the inequality for `u` with `k = v(y,τ)`, integrated over `(y,τ)`
  have n1 : 0 ≤ ∫ x, F1 x ∂(volume.prod volume) := by
    rw [integral_prod_symm _ i1]
    refine integral_nonneg fun p' => ?_
    have ht := phi_test hφ hκ hs hδ p'
    have := eu (v p') _ ht fun p => Φ0 p p'
    rwa [full ht] at this
  -- the inequality for `v` with `k = u(x,t)`, integrated over `(x,t)`
  have n2 : 0 ≤ ∫ x, F2 x ∂(volume.prod volume) := by
    rw [integral_prod _ i2]
    refine integral_nonneg fun p => ?_
    have ht : Test Upper fun p' => Phi φ κ p p' := by
      simp only [phi_swap p]
      refine phi_test hφ (hκ.comp contDiff_neg) (δ := δ) ?_ hδ p
      refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
      have := hs (subset_tsupport _ hz)
      rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff] at this
    have := ev (u p) _ ht fun p' => Φ0 p p'
    rw [full ht] at this
    refine this.trans_eq (integral_congr_ae (Eventually.of_forall fun p' => ?_))
    simp only [F2, D', dt, dx, abs_sub_comm (v p'), q_symm f (v p')]
  -- the sum: the derivatives of `κ` cancel
  let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x =>
    (|u x.1 - v x.2| * dt φ ((1/2 : ℝ) • (x.1 + x.2)) + q f (u x.1) (v x.2) * dx φ ((1/2 : ℝ) • (x.1 + x.2)))
      * κ ((1/2 : ℝ) • (x.1 - x.2))
  have eH : (fun x => F1 x + F2 x) = H := by
    funext x
    simp only [F1, F2, D, D', H, dt, dx, phi_deriv dφ dκ, phi_deriv' dφ dκ]
    ring
  have iH : Integrable H (volume.prod volume) := eH ▸ i1.add i2
  have nH : 0 ≤ ∫ x, H x ∂(volume.prod volume) := by
    rw [← eH, integral_add i1 i2]; exact add_nonneg n1 n2
  -- the substitution
  let H' : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x =>
    (|u x.1 - v (x.1 - (2:ℝ) • x.2)| * dt φ (x.1 - x.2)
      + q f (u x.1) (v (x.1 - (2:ℝ) • x.2)) * dx φ (x.1 - x.2)) * κ x.2
  have eH' : ∀ p z, H (p, p - (2:ℝ) • z) = H' (p, z) := fun p z => by
    simp only [H, H']
    rw [show (1/2 : ℝ) • (p + (p - (2:ℝ) • z)) = p - z by module,
      show (1/2 : ℝ) • (p - (p - (2:ℝ) • z)) = z by module]
  have iH' : Integrable H' (volume.prod volume) := by
    have m1 := mw (A := (ℝ × ℝ) × (ℝ × ℝ)) (α := Prod.fst) (β := fun x => x.1 - (2:ℝ) • x.2)
      measurable_fst (by fun_prop)
    have cs' : ∀ {A : ℝ × ℝ → ℝ}, (∀ p ∉ tsupport φ, A p = 0) →
        HasCompactSupport fun x : (ℝ × ℝ) × (ℝ × ℝ) => A (x.1 - x.2) * κ x.2 := by
      intro A hA
      refine HasCompactSupport.intro ((hφ.compact.isCompact.prod cκ).image
        (f := fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1 + x.2, x.2)) (by fun_prop)) fun x hx => ?_
      by_cases h1 : x.1 - x.2 ∈ tsupport φ
      · by_cases h2 : x.2 ∈ tsupport κ
        · exact absurd ⟨(_, _), ⟨h1, h2⟩, by simp⟩ hx
        · rw [zκ _ h2, mul_zero]
      · rw [hA _ h1, zero_mul]
    have j1 := integrable_mul (μ := volume.prod volume) m1.1 (fun x => bw _ _)
      ((hφ.continuous_dt.comp (by fun_prop : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1 - x.2)).mul
        (hκ.continuous.comp continuous_snd)) (cs' fun p hp => dt_zero hp)
    have j2 := integrable_mul (μ := volume.prod volume) m1.2 (fun x => bq _ _)
      ((hφ.continuous_dx.comp (by fun_prop : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1 - x.2)).mul
        (hκ.continuous.comp continuous_snd)) (cs' fun p hp => dx_zero hp)
    refine (j1.add j2).congr (Eventually.of_forall fun x => ?_)
    change |u x.1 - v (x.1 - (2:ℝ) • x.2)| * (dt φ (x.1 - x.2) * κ x.2)
      + q f (u x.1) (v (x.1 - (2:ℝ) • x.2)) * (dx φ (x.1 - x.2) * κ x.2) = _
    simp only [H']; ring
  have nH' : 0 ≤ ∫ x, H' x ∂(volume.prod volume) := by
    have inner : ∀ p, ∫ z, H' (p, z) = |((2:ℝ) ^ Module.finrank ℝ (ℝ × ℝ))⁻¹| * ∫ p', H (p, p') := by
      intro p
      simp only [← eH']
      rw [Measure.integral_comp_smul volume (fun y => H (p, p - y)) 2, smul_eq_mul,
        integral_sub_left_eq_self (fun y => H (p, y)) volume p]
    rw [integral_prod _ iH']
    simp only [inner]
    rw [integral_const_mul, ← integral_prod _ iH]
    exact mul_nonneg (abs_nonneg _) nH
  have last : (fun z => ∫ p, H' (p, z)) = fun z => κ z * G f u v φ z := by
    funext z
    rw [← integral_add_right_eq_self (fun p => H' (p, z)) z, G, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [H']
    rw [add_sub_cancel_right, show X + z - (2:ℝ) • z = X - z by module]
    ring
  rw [integral_prod_symm _ iH', last] at nH'
  exact ⟨last ▸ iH'.integral_prod_right, nH'⟩

/-- The function `g` is continuous at `(0,0)`. -/
lemma G_tendsto (hf : ContDiff ℝ 1 f) (hu : Measurable u) (hv : Measurable v) (bu : ∀ p, |u p| ≤ M)
    (bv : ∀ p, |v p| ≤ M) (hL : ∀ r ∈ Icc (-M) M, |deriv f r| ≤ L) (hφ : Test Upper φ) :
    Tendsto (G f u v φ) (𝓝 0) (𝓝 (G f u v φ 0)) := by
  have L0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 (by
    have := (abs_nonneg _).trans (bu 0); exact ⟨by linarith, this⟩))
  have cT : HasCompactSupport (dt φ) := HasCompactSupport.intro hφ.compact.isCompact fun p hp => dt_zero hp
  have cX : HasCompactSupport (dx φ) := HasCompactSupport.intro hφ.compact.isCompact fun p hp => dx_zero hp
  obtain ⟨C1, hC1⟩ := cT.exists_bound_of_continuous hφ.continuous_dt
  obtain ⟨C2, hC2⟩ := cX.exists_bound_of_continuous hφ.continuous_dx
  have C10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have C20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  let K := tsupport φ
  have hK : IsCompact K := hφ.compact.isCompact
  let I : ℝ × ℝ → ℝ × ℝ → ℝ := fun z X =>
    |u (X + z) - v (X - z)| * dt φ X + q f (u (X + z)) (v (X - z)) * dx φ X
  have iI : ∀ z, Integrable (I z) := by
    intro z
    have m1 : Measurable fun X => u (X + z) := hu.comp (by fun_prop)
    have m2 : Measurable fun X => v (X - z) := hv.comp (by fun_prop)
    refine (integrable_mul (C := 2 * M) (m1.sub m2).norm (fun X => ?_) hφ.continuous_dt cT).add
      (integrable_mul (C := L * (2 * M)) ((q_continuous hf.continuous).measurable.comp (m1.prodMk m2))
        (fun X => ?_) hφ.continuous_dx cX)
    · change |(|u (X + z) - v (X - z)|)| ≤ _
      rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [bu (X + z), bv (X - z)])
    · refine (q_abs hf hL (abs_le.mp (bu (X + z))) (abs_le.mp (bv (X - z)))).trans
        (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [bu (X + z), bv (X - z)])) L0)
  have S1 := shift_local hu bu hK
  have S2 : Tendsto (fun z => ∫ p in K, |v (p - z) - v p|) (𝓝 0) (𝓝 0) := by
    have := (shift_local hv bv hK).comp (continuous_neg.tendsto' (0 : ℝ × ℝ) 0 neg_zero)
    simpa [Function.comp_def, sub_eq_add_neg] using this
  have S := (S1.add S2).const_mul (C1 + L * C2)
  rw [add_zero, mul_zero] at S
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) S
  have iw : ∀ {w : ℝ × ℝ → ℝ} (a : ℝ × ℝ), Measurable w → (∀ p, |w p| ≤ M) →
      IntegrableOn (fun p => |w (p + a) - w p|) K := fun {w} a hw bw =>
    (integrableOn_const (C := 2 * M) hK.measure_lt_top.ne).mono'
      ((hw.comp (by fun_prop)).sub hw).norm.aestronglyMeasurable (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith [bw (p + a), bw p]))
  have j1 := iw z hu bu
  have j2 : IntegrableOn (fun p => |v (p - z) - v p|) K := by
    simpa [sub_eq_add_neg] using iw (-z) hv bv
  have pw : ∀ X, ‖I z X - I 0 X‖ ≤
      K.indicator (fun X => (C1 + L * C2) * (|u (X + z) - u X| + |v (X - z) - v X|)) X := by
    intro X
    by_cases hX : X ∈ K
    · rw [indicator_of_mem hX]
      have a1 : |(|u (X + z) - v (X - z)| - |u X - v X|)| ≤ |u (X + z) - u X| + |v (X - z) - v X| := by
        refine (abs_abs_sub_abs_le _ _).trans ?_
        rw [show u (X + z) - v (X - z) - (u X - v X) = (u (X + z) - u X) - (v (X - z) - v X) by ring]
        exact abs_sub _ _
      have a2 : |q f (u (X + z)) (v (X - z)) - q f (u X) (v X)|
          ≤ L * (|u (X + z) - u X| + |v (X - z) - v X|) := by
        have b1 := q_lip hf hL (abs_le.mp (bu (X + z))) (abs_le.mp (bu X)) (abs_le.mp (bv (X - z)))
        have b2 := q_lip hf hL (abs_le.mp (bv (X - z))) (abs_le.mp (bv X)) (abs_le.mp (bu X))
        rw [q_symm f (v (X - z)), q_symm f (v X)] at b2
        rw [mul_add]
        exact (abs_sub_le _ (q f (u X) (v (X - z))) _).trans (add_le_add b1 b2)
      have e : I z X - I 0 X = (|u (X + z) - v (X - z)| - |u X - v X|) * dt φ X
          + (q f (u (X + z)) (v (X - z)) - q f (u X) (v X)) * dx φ X := by
        simp only [I, add_zero, sub_zero]; ring
      rw [e, add_mul, add_comm]
      have t1 := mul_le_mul a1 (hC1 X) (norm_nonneg _) (by positivity)
      have t2 := mul_le_mul a2 (hC2 X) (norm_nonneg _) (by positivity)
      rw [Real.norm_eq_abs] at t1 t2 ⊢
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith
    · rw [indicator_of_notMem hX]
      simp [I, dt_zero hX, dx_zero hX]
  have eG : G f u v φ z - G f u v φ 0 = ∫ X, (I z X - I 0 X) := (integral_sub (iI z) (iI 0)).symm
  rw [eG]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_indicator_iff hK.measurableSet).mpr ((j1.add j2).const_mul _))
    (Eventually.of_forall pw)).trans_eq ?_
  rw [integral_indicator hK.measurableSet, integral_const_mul, ← integral_add j1 j2]
  rfl

/-- Step 1, for functions that are bounded on the whole plane. -/
theorem step1 (hf : ContDiff ℝ 1 f) (hu : Measurable u) (hv : Measurable v) (bu : ∀ p, |u p| ≤ M)
    (bv : ∀ p, |v p| ≤ M) (hL : ∀ r ∈ Icc (-M) M, |deriv f r| ≤ L)
    (eu : ∀ k φ, Test Upper φ → (∀ p, 0 ≤ φ p) → 0 ≤ pair Upper (fun p => |u p - k|) (fun p => q f (u p) k) φ)
    (ev : ∀ k φ, Test Upper φ → (∀ p, 0 ≤ φ p) → 0 ≤ pair Upper (fun p => |v p - k|) (fun p => q f (v p) k) φ)
    (hφ : Test Upper φ) (h0 : ∀ p, 0 ≤ φ p) :
    0 ≤ pair Upper (fun p => |u p - v p|) (fun p => q f (u p) (v p)) φ := by
  have e : pair Upper (fun p => |u p - v p|) (fun p => q f (u p) (v p)) φ = G f u v φ 0 := by
    simp only [G, add_zero, sub_zero]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [dt_zero fun h => hp (hφ.sub h), dx_zero fun h => hp (hφ.sub h)]; ring
  rw [e]
  -- the support of `φ` stays away from `t = 0`
  obtain ⟨a, a0, ha⟩ : ∃ a > 0, ∀ p ∈ tsupport φ, a < p.2 := by
    rcases (tsupport φ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨p, hp, hmin⟩ := hφ.compact.isCompact.exists_isMinOn h continuous_snd.continuousOn
      have hp0 : 0 < p.2 := hφ.sub hp
      exact ⟨p.2/2, half_pos hp0, fun z hz => (half_lt_self hp0).trans_le (hmin hz)⟩
  -- `δ → 0`
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp
    ((G_tendsto hf hu hv bu bv hL hφ).eventually (gt_mem_nhds (lt_add_of_pos_right _ hη)))
  obtain ⟨κ, hκ, κ0, κ1, hs⟩ := kernel (δ := min a (r/2)) (lt_min a0 (half_pos r0))
  obtain ⟨iG, nG⟩ := averaged hf hu hv bu bv hL eu ev hφ h0 hκ κ0 hs
    fun p hp => (min_le_left _ _).trans_lt (ha p hp)
  have iκ : Integrable κ := by
    by_contra h
    rw [integral_undef h] at κ1; exact zero_ne_one κ1
  calc (0:ℝ) ≤ ∫ z, κ z * G f u v φ z := nG
    _ ≤ ∫ z, κ z * (G f u v φ 0 + η) := by
        refine integral_mono iG (iκ.mul_const _) fun z => ?_
        by_cases hz : z ∈ tsupport κ
        · refine mul_le_mul_of_nonneg_left (hr z ?_).le (κ0 z)
          have := hs hz
          rw [Metric.mem_closedBall] at this
          exact Metric.mem_ball.mpr (this.trans_lt ((min_le_right _ _).trans_lt (half_lt_self r0)))
        · simp [image_eq_zero_of_notMem_tsupport hz]
    _ = G f u v φ 0 + η := by rw [integral_mul_const, κ1, one_mul]

end Main

end
end Arche.Lessons.ConservationLaws.Doubling
