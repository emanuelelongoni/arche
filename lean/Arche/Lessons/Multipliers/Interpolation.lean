import Mathlib.Tactic
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# The theorem of Riesz and Thorin for operators with a bounded kernel

The cited theorem `ana.sobolev.riesz-thorin` is stated for functions with finitely many values that
are `0` outside of a set of finite measure. Here it passes to integrable functions by Fatou's lemma,
as in the third and the fifth step of `ana.restriction.stein-tomas.proof`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Arche.Lessons.Multipliers.Interpolation
noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The operator with the kernel `K`. -/
def op (K : α → β → ℂ) (μ : Measure α) (f : α → ℂ) (y : β) : ℂ := ∫ x, K x y * f x ∂μ

variable {K : α → β → ℂ} {μ : Measure α} {ν : Measure β} {B : ℝ}

lemma op_int (hK : Measurable (Function.uncurry K)) (hB : ∀ x y, ‖K x y‖ ≤ B) {f : α → ℂ}
    (hf : Integrable f μ) (y : β) : Integrable (fun x => K x y * f x) μ :=
  hf.bdd_mul (hK.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (.of_forall fun x => hB x y)

lemma op_meas [SFinite μ] (hK : Measurable (Function.uncurry K)) {f : α → ℂ} (hf : Measurable f) :
    StronglyMeasurable (op K μ f) := by
  have : Measurable (Function.uncurry fun (y : β) (x : α) => K x y * f x) :=
    (hK.comp measurable_swap).mul (hf.comp measurable_snd)
  exact this.stronglyMeasurable.integral_prod_right

omit [MeasurableSpace β] in
lemma op_congr {f g : α → ℂ} (h : f =ᵐ[μ] g) : op K μ f = op K μ g := by
  ext y; exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

theorem interp [SigmaFinite μ] [SigmaFinite ν] (hK : Measurable (Function.uncurry K))
    (hB : ∀ x y, ‖K x y‖ ≤ B) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : α → ℂ, Measurable f → (∃ c, ∀ x, ‖f x‖ ≤ c) → Integrable f μ →
      eLpNorm (op K μ f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : α → ℂ, Measurable f → (∃ c, ∀ x, ‖f x‖ ≤ c) → Integrable f μ →
      eLpNorm (op K μ f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : α → ℂ} (hf : Integrable f μ) :
    eLpNorm (op K μ f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * (2 * eLpNorm f p μ) := by
  let E := spanningSets μ
  have mE (i) : MeasurableSet (E i) := measurableSet_spanningSets μ i
  have fE (i) : IsFiniteMeasure (μ.restrict (E i)) :=
    isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top μ i).ne
  have cut (i) (g : α → ℂ) : op K (μ.restrict (E i)) g = op K μ ((E i).indicator g) := by
    ext y
    rw [op, op, ← integral_indicator (mE i)]
    congr 1; ext x; by_cases hx : x ∈ E i <;> simp [hx]
  have ncut (i) (g : α → ℂ) (r : ℝ≥0∞) :
      eLpNorm g r (μ.restrict (E i)) = eLpNorm ((E i).indicator g) r μ :=
    (eLpNorm_indicator_eq_eLpNorm_restrict (mE i).nullMeasurableSet).symm
  have int (i) (g : SimpleFunc α ℂ) : Integrable g (μ.restrict (E i)) :=
    SimpleFunc.integrable_of_isFiniteMeasure g
  -- the bound for functions with finitely many values
  have simple (i) (g : SimpleFunc α ℂ) : eLpNorm (op K μ ((E i).indicator g)) q ν ≤
      ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm ((E i).indicator g) p μ := by
    have sm (g : SimpleFunc α ℂ) : AEStronglyMeasurable (op K (μ.restrict (E i)) g) ν :=
      (op_meas hK g.measurable).aestronglyMeasurable
    let T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
      { toFun := fun g => AEEqFun.mk _ (sm g)
        map_add' := fun a b => by
          refine Eq.trans (AEEqFun.mk_eq_mk.2 (.of_forall fun y => ?_))
            (AEEqFun.mk_add_mk _ _ (sm a) (sm b)).symm
          simp only [op, FunLike.coe_add, Pi.add_apply, mul_add]
          exact integral_add (op_int hK hB (int i a) y) (op_int hK hB (int i b) y)
        map_smul' := fun c a => by
          refine Eq.trans (AEEqFun.mk_eq_mk.2 (.of_forall fun y => ?_))
            (AEEqFun.smul_mk c _ (sm a))
          simp only [op, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          refine Eq.trans ?_ (integral_const_mul c _)
          congr 1; ext x; ring }
    have hT (g : SimpleFunc α ℂ) (r : ℝ≥0∞) :
        eLpNorm (T g) r ν = eLpNorm (op K μ ((E i).indicator g)) r ν := by
      rw [← cut]; exact eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
    have side (g : SimpleFunc α ℂ) : Measurable ((E i).indicator g) ∧
        (∃ c, ∀ x, ‖(E i).indicator g x‖ ≤ c) ∧ Integrable ((E i).indicator g) μ := by
      obtain ⟨c, hc⟩ := g.exists_forall_norm_le
      exact ⟨g.measurable.indicator (mE i), ⟨c, fun x => (norm_indicator_le_norm_self _ _).trans (hc x)⟩,
        (integrable_indicator_iff (mE i)).2 (int i g)⟩
    have := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm (T := T) (μ := μ.restrict (E i)) hq₀ hq₁ hθ
      hp hq (fun g => by rw [hT, ncut]; exact h₀ _ (side g).1 (side g).2.1 (side g).2.2)
      (fun g => by rw [hT, ncut]; exact h₁ _ (side g).1 (side g).2.1 (side g).2.2) g
    rwa [hT, ncut] at this
  -- approximation
  obtain ⟨f', sf, hff⟩ := hf.aestronglyMeasurable
  have hf' : Integrable f' μ := hf.congr hff
  rw [op_congr hff, eLpNorm_congr_ae hff]
  have mf := sf.measurable
  let g : ℕ → SimpleFunc α ℂ := fun i => SimpleFunc.approxOn f' mf univ 0 (mem_univ 0) i
  let u : ℕ → α → ℂ := fun i => (E i).indicator (g i)
  have bound (i x) : ‖u i x‖ ≤ 2 * ‖f' x‖ := by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    have := SimpleFunc.norm_approxOn_zero_le mf (s := univ) (mem_univ 0) x i
    simpa only [two_mul] using this
  have lim (x) : Tendsto (fun i => u i x) atTop (𝓝 (f' x)) := by
    have a : Tendsto (fun i => g i x) atTop (𝓝 (f' x)) :=
      SimpleFunc.tendsto_approxOn mf (mem_univ 0) (by simp)
    refine a.congr' ?_
    have hx : x ∈ ⋃ i, E i := by rw [iUnion_spanningSets]; trivial
    obtain ⟨N, hN⟩ := mem_iUnion.1 hx
    filter_upwards [eventually_ge_atTop N] with i hi
    exact (indicator_of_mem (monotone_spanningSets μ hi hN) _).symm
  have mu (i) : Measurable (u i) := (g i).measurable.indicator (mE i)
  have conv (y) : Tendsto (fun i => op K μ (u i) y) atTop (𝓝 (op K μ f' y)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => B * (2 * ‖f' x‖)) (fun i => ?_)
      ((hf'.norm.const_mul 2).const_mul B) (fun i => .of_forall fun x => ?_)
      (.of_forall fun x => (lim x).const_mul _)
    · exact ((hK.comp (measurable_id.prodMk measurable_const)).mul (mu i)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (hB x y) (bound i x) (norm_nonneg _) ((norm_nonneg _).trans (hB x y))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i => (op_meas hK (mu i)).aestronglyMeasurable) _
    (op_meas hK mf).aestronglyMeasurable (.of_forall conv)).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨i, hi⟩ := hb.exists
  refine hi.trans ((simple i (g i)).trans ?_)
  gcongr
  calc eLpNorm (u i) p μ ≤ eLpNorm ((2 : ℝ) • f') p μ :=
        eLpNorm_mono (mu i).aestronglyMeasurable fun x => by simpa [norm_smul] using bound i x
    _ = 2 * eLpNorm f' p μ := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat]

end
end Arche.Lessons.Multipliers.Interpolation
