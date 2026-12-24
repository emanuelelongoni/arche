import Mathlib

open Set Filter Metric Function Complex Real
open scoped Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.ComplexAnalysis.Removable

variable {U : Set ℂ} {a : ℂ} {f : ℂ → ℂ}

def BoundedNear (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖f z‖ ≤ M

/-- ana.complex.removable.proof (a). Multiply by a square, then shift twice. -/
theorem extend (o : IsOpen U) (_ha : a ∈ U) (df : DifferentiableOn ℂ f (U \ {a}))
    (b : BoundedNear f a) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ EqOn F f (U \ {a}) := by
  let h := fun z => (z-a)^2 * f z
  have v : h a = 0 := by simp [h]
  have dh : HasDerivAt h 0 a := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have t : Tendsto (fun z => z-a) (𝓝[≠] a) (𝓝 0) := by
      simpa using (show Tendsto (fun z : ℂ => z-a) (𝓝[≠] a) (𝓝 (a-a)) from
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).sub_const a)
    have bd : IsBoundedUnder (· ≤ ·) (𝓝[≠] a) (norm ∘ f) := b
    apply (NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded t bd).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have nz := sub_ne_zero.mpr (show z ≠ a from hz)
    rw [slope_def_field,v,sub_zero]
    change (z-a)*f z = (z-a)^2*f z/(z-a)
    field_simp
  have hol : DifferentiableOn ℂ h U := by
    intro z hz
    by_cases e : z = a
    · subst z; exact dh.differentiableAt.differentiableWithinAt
    have d := df.differentiableAt ((o.sdiff isClosed_singleton).mem_nhds ⟨hz,e⟩)
    exact (((differentiableAt_id.sub_const a).pow 2).mul d).differentiableWithinAt
  let F := dslope (dslope h a) a
  refine ⟨F,fun z hz => (((hol.analyticAt (o.mem_nhds hz)).dslope a).dslope a).differentiableAt.differentiableWithinAt,?_⟩
  intro z hz
  have nz := sub_ne_zero.mpr (show z ≠ a from hz.2)
  change dslope (dslope h a) a z = f z
  rw [dslope_of_ne _ hz.2,slope_def_field,dslope_same,dh.deriv,sub_zero,
    dslope_of_ne _ hz.2,slope_def_field,v,sub_zero]
  dsimp [h]
  field_simp

/-- ana.complex.removable.proof (b). A missed disc yields a bounded reciprocal. -/
theorem approximate (o : IsOpen U) (ha : a ∈ U) (df : DifferentiableOn ℂ f (U \ {a}))
    (ess : ∀ k : ℕ, ¬ BoundedNear (fun z => (z-a)^k * f z) a)
    (c : ℂ) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ z ∈ U, 0 < ‖z-a‖ ∧ ‖z-a‖ < δ ∧ ‖f z-c‖ < ε := by
  by_contra! miss
  let V := U ∩ ball a δ
  have ov : IsOpen V := o.inter isOpen_ball
  have av : a ∈ V := ⟨ha,mem_ball_self hd⟩
  have near : ∀ᶠ z in 𝓝[≠] a, z ∈ V \ {a} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ov.mem_nhds av)) self_mem_nhdsWithin
  have sep (z) (hz : z ∈ V \ {a}) : ε ≤ ‖f z-c‖ :=
    miss z hz.1.1 (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2))
      (by rw [← dist_eq_norm]; exact hz.1.2)
  have nz (z) (hz : z ∈ V \ {a}) := norm_pos_iff.mp (he.trans_le (sep z hz))
  let h := fun z => (f z-c)⁻¹
  have d : DifferentiableOn ℂ h (V \ {a}) :=
    ((df.mono (show V \ {a} ⊆ U \ {a} from fun _ hz => ⟨hz.1.1,hz.2⟩)).sub_const c).inv nz
  have b : BoundedNear h a := by
    refine ⟨ε⁻¹,?_⟩
    filter_upwards [near] with z hz
    simp only [h,norm_inv]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le he (sep z hz)
  obtain ⟨H,dH,eq⟩ := extend ov av d b
  have nonzero : ¬ ∀ᶠ z in 𝓝 a, H z = 0 := by
    intro zero
    obtain ⟨z,hz,e⟩ := (near.and (zero.filter_mono nhdsWithin_le_nhds)).exists
    exact inv_ne_zero (nz z hz) ((eq hz).symm.trans e)
  obtain ⟨k,g,dg,gn,fact⟩ :=
    (dH.analyticAt (ov.mem_nhds av)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr nonzero
  let G := fun z => c*(z-a)^k + (g z)⁻¹
  have cg : ContinuousAt G a :=
    (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow k)).add
      (dg.continuousAt.inv₀ gn)
  apply ess k
  refine ⟨‖G a‖+1,?_⟩
  filter_upwards [near, fact.filter_mono nhdsWithin_le_nhds,
    (cg.norm.eventually (gt_mem_nhds (lt_add_one ‖G a‖))).filter_mono nhdsWithin_le_nhds]
    with z hz e bound
  have prod : (z-a)^k * g z = (f z-c)⁻¹ := e.symm.trans (eq hz)
  have ig : (g z)⁻¹ = (z-a)^k * (f z-c) := by
    have gnz := right_ne_zero_of_mul (prod ▸ inv_ne_zero (nz z hz) : (z-a)^k * g z ≠ 0)
    apply mul_right_cancel₀ gnz
    rw [inv_mul_cancel₀ gnz,mul_right_comm,prod,inv_mul_cancel₀ (nz z hz)]
  have same : (z-a)^k * f z = G z := by dsimp [G]; rw [ig]; ring
  rw [same]
  exact le_of_lt bound

/-- ana.complex.removable.proof, concluding example. Test along the positive real axis. -/
theorem exponentialExample :
    DifferentiableOn ℂ (fun z : ℂ => Complex.exp (1/z)) ({0}ᶜ : Set ℂ) ∧
    ∀ k : ℕ, ¬ BoundedNear (fun z : ℂ => (z-0)^k * Complex.exp (1/z)) 0 := by
  constructor
  · intro z hz
    exact ((differentiableAt_const (1 : ℂ)).div differentiableAt_id
      (show z ≠ 0 from hz)).cexp.differentiableWithinAt
  rintro k ⟨M,hM⟩
  have t : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Function.comp_def,ofReal_inv,ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
  obtain ⟨x,hx,big,bound⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((Real.tendsto_exp_div_pow_atTop k).eventually (eventually_gt_atTop M)).and
      (t.eventually hM))).exists
  apply big.not_ge
  simpa [one_div,norm_mul,norm_pow,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hx,div_eq_mul_inv,mul_comm] using bound

/-- ana.complex.removable.proof. Both alternatives for a punctured open set. -/
theorem removable (o : IsOpen U) (ha : a ∈ U) (df : DifferentiableOn ℂ f (U \ {a})) :
    (BoundedNear f a → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ EqOn F f (U \ {a})) ∧
    ((∀ k : ℕ, ¬ BoundedNear (fun z => (z-a)^k * f z) a) →
      ∀ c : ℂ, ∀ ε δ : ℝ, 0 < ε → 0 < δ →
        ∃ z ∈ U, 0 < ‖z-a‖ ∧ ‖z-a‖ < δ ∧ ‖f z-c‖ < ε) :=
  ⟨extend o ha df,fun ess c _ _ => approximate o ha df ess c⟩

