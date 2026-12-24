import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! The integral that counts solutions: the first two steps of top.degree.degree.proof. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology Module
open scoped ContDiff
namespace Arche.Lessons.Degree.DegreeIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E}

/-- One compact subset of the domain contains the support of all slices. -/
theorem commonSupport (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {G : ℝ × E → E} (hc : Continuous G)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier Ω, 1 < ‖G (t,x)‖) :
    ∃ K ⊆ Ω, IsCompact K ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Ω, x ∉ K → 1 < ‖G (t,x)‖ := by
  let S := (Icc (0:ℝ) 1 ×ˢ closure Ω) ∩ {z | ‖G z‖ ≤ 1}
  have hs : IsCompact S := (isCompact_Icc.prod hb.isCompact_closure).inter_right
    (isClosed_le hc.norm continuous_const)
  refine ⟨Prod.snd '' S, ?_, hs.image continuous_snd, ?_⟩
  · rintro _ ⟨⟨t,x⟩,⟨⟨ht,hx⟩,hg⟩,rfl⟩
    by_contra hn
    exact (h t ht x (by rw [frontier,ho.interior_eq]; exact ⟨hx,hn⟩)).not_ge hg
  · intro t ht x hx hn
    exact lt_of_not_ge fun he => hn ⟨(t,x),⟨⟨ht,subset_closure hx⟩,he⟩,rfl⟩

/-- The volume form of a basis as a continuous alternating map. -/
def vol (b : Basis (Fin (finrank ℝ E)) ℝ E) : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ :=
  { b.det with
    cont := by
      change Continuous fun v : Fin (finrank ℝ E) → E => b.det v
      simp only [Basis.det_apply]
      apply Continuous.matrix_det
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (continuous_apply j) }

lemma vol_map (b : Basis (Fin (finrank ℝ E)) ℝ E) (A : E →L[ℝ] E) :
    vol b (fun i => A (b i)) = A.det := by
  have h := b.det_comp (A : E →ₗ[ℝ] E) b
  rw [b.det_self, mul_one] at h
  exact h

section Deform
variable (b : Basis (Fin (finrank ℝ E)) ℝ E) (φ : E → ℝ) (G : ℝ × E → E)

/-- The form `φ dy₁ ∧ ⋯ ∧ dyₙ`. -/
def form (y : E) : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ := φ y • vol b

/-- Its pullback under the deformation. -/
def pulled (z : ℝ × E) : (ℝ × E) [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ :=
  (form b φ (G z)).compContinuousLinearMap (fderiv ℝ G z)

/-- The coordinate directions of time and space. -/
def dir : Fin (finrank ℝ E + 1) → ℝ × E := Fin.cons (1,0) (fun i => (0,b i))

/-- The coefficients of the pullback. The one with number `0` is `a`, the others are the `bᵢ`. -/
def coeff (i : Fin (finrank ℝ E + 1)) (z : ℝ × E) : ℝ := pulled b φ G z (i.removeNth (dir b))

variable {φ G}

lemma coeff_smooth (hφ : ContDiff ℝ ∞ φ) (hG : ContDiff ℝ ∞ G) (i) :
    ContDiff ℝ 1 (coeff b φ G i) := by
  have e : coeff b φ G i =
      fun z => φ (G z) * vol b (fun j => fderiv ℝ G z (i.removeNth (dir b) j)) := rfl
  rw [e]
  have d : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_cast)
  refine ((hφ.comp hG).of_le (by norm_cast)).mul ?_
  exact (vol b).contDiff.comp (contDiff_pi.mpr fun j => d.clm_apply contDiff_const)

/-- The pullback is closed, since every `(n+1)`-form on the target vanishes. -/
lemma closed (hφ : ContDiff ℝ ∞ φ) (hG : ContDiff ℝ ∞ G) (z : ℝ × E) :
    ∑ i, (-1:ℝ) ^ i.val * fderiv ℝ (coeff b φ G i) z (dir b i) = 0 := by
  have hf : ContDiff ℝ ∞ (form b φ) := hφ.smul contDiff_const
  have d : DifferentiableAt ℝ (pulled b φ G) z := by
    have := (hf.differentiable (by simp)).comp (hG.differentiable (by simp))
    exact DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap (this z)
      ((hG.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero z)
  have e := extDeriv_apply d (dir b)
  have p := extDeriv_pullback (hf.differentiable (by simp) (G z)) hG.contDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast) (x := z)
  change extDeriv (pulled b φ G) z = _ at p
  rw [p] at e
  have dep : ¬ LinearIndependent ℝ (fun i => fderiv ℝ G z (dir b i)) := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  have zero := (extDeriv (form b φ) (G z)).toAlternatingMap.map_linearDependent _ dep
  rw [show ((extDeriv (form b φ) (G z)).compContinuousLinearMap (fderiv ℝ G z)) (dir b) = 0
    from zero] at e
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e.symm
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

omit [FiniteDimensional ℝ E] in
lemma slice (hG : ContDiff ℝ ∞ G) (t : ℝ) (x : E) :
    fderiv ℝ (fun y => G (t,y)) x = (fderiv ℝ G (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  ((hG.differentiable (by simp) (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv

/-- The coefficient without `dt` is the integrand. -/
lemma coeff_zero (hG : ContDiff ℝ ∞ G) (t : ℝ) (x : E) :
    coeff b φ G 0 (t,x) = φ (G (t,x)) * (fderiv ℝ (fun y => G (t,y)) x).det := by
  rw [slice hG, ← vol_map b]
  rfl
end Deform

variable [MeasurableSpace E] [BorelSpace E]

/-- The integral of the prose. -/
def I (φ : E → ℝ) (Ω : Set E) (g : E → E) : ℝ :=
  ∫ x in Ω, φ (g x) * (fderiv ℝ g x).det

/-- A derivative of a function that vanishes near the border has the integral zero. -/
lemma cut (ho : IsOpen Ω) {K : Set E} (hK : IsCompact K) (sub : K ⊆ Ω) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) (z : ∀ x ∈ Ω, x ∉ K → h x = 0) (v : E) :
    ∫ x in Ω, fderiv ℝ h x v = 0 := by
  let β := Ω.indicator h
  have near (x) (hx : x ∈ Ω) : β =ᶠ[𝓝 x] h := by
    filter_upwards [ho.mem_nhds hx] with y hy using indicator_of_mem hy h
  have zero : ∀ x ∉ K, β x = 0 := by
    intro x hx
    by_cases ho : x ∈ Ω
    · exact (indicator_of_mem ho h).trans (z x ho hx)
    · exact indicator_of_notMem ho h
  have far (x) (hx : x ∉ K) : β =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using zero y hy
  have cb : ContDiff ℝ 1 β := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ K
    · exact hh.contDiffAt.congr_of_eventuallyEq (near x (sub hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (far x hx)
  have sb : HasCompactSupport β := HasCompactSupport.intro hK zero
  have cd : Continuous fun x => fderiv ℝ β x v :=
    (cb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sd : HasCompactSupport fun x => fderiv ℝ β x v := by
    refine HasCompactSupport.intro hK fun x hx => ?_
    rw [(far x hx).fderiv_eq]; simp
  have parts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := fun _ : E => (1:ℝ)) (g := β) (v := v) (by simp)
    (by simpa using cd.integrable_of_hasCompactSupport sd)
    (by simpa using cb.continuous.integrable_of_hasCompactSupport sb)
    (fun x _ => differentiableAt_const _) (fun x _ => cb.differentiable one_ne_zero x)
  have nul (x : E) : fderiv ℝ (fun _ : E => (1:ℝ)) x v * β x = 0 := by simp
  simp only [one_mul, nul, integral_zero, neg_zero] at parts
  rw [← parts, ← integral_indicator ho.measurableSet]
  congr 1
  ext x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx, (near x hx).fderiv_eq]
  · rw [indicator_of_notMem hx, (far x (fun k => hx (sub k))).fderiv_eq]; simp


/-- top.degree.degree.proof, step 1. The integral is constant under a deformation. -/
theorem deform (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (sφ : ∀ y, 1 ≤ ‖y‖ → φ y = 0) {G : ℝ × E → E}
    (hG : ContDiff ℝ ∞ G) (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier Ω, 1 < ‖G (t,x)‖) :
    I φ Ω (fun x => G (0,x)) = I φ Ω (fun x => G (1,x)) := by
  let b := finBasis ℝ E
  let c := coeff b φ G
  have sc (i) : ContDiff ℝ 1 (c i) := coeff_smooth b hφ hG i
  obtain ⟨K,sub,hK,far⟩ := commonSupport ho hb hG.continuous h
  have vanish (i) (t) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ Ω) (hn : x ∉ K) : c i (t,x) = 0 := by
    change φ (G (t,x)) * _ = 0
    rw [sφ _ (far t ht x hx hn).le, zero_mul]
  -- the time derivative of `a` is a sum of space derivatives of the `bᵢ`
  let a' := fun z : ℝ × E => fderiv ℝ (c 0) z (1,0)
  have ca' : Continuous a' :=
    ((sc 0).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have split (z) : a' z = ∑ i : Fin (finrank ℝ E),
      -((-1:ℝ) ^ (i.val+1) * fderiv ℝ (c i.succ) z (0,b i)) := by
    have e := closed b hφ hG z
    rw [Fin.sum_univ_succ] at e
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ] at e
    rw [Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left e
  have inner (t) (ht : t ∈ Icc (0:ℝ) 1) : ∫ x in Ω, a' (t,x) = 0 := by
    have one (i : Fin (finrank ℝ E)) (x) : fderiv ℝ (fun y => c i.succ (t,y)) x (b i)
        = fderiv ℝ (c i.succ) (t,x) (0,b i) := by
      have := (((sc i.succ).differentiable one_ne_zero (t,x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right t x)).fderiv
      exact congrArg (fun A : E →L[ℝ] ℝ => A (b i)) this
    simp only [split]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i _
      rw [integral_neg, integral_const_mul]
      simp only [← one]
      rw [cut (h := fun y => c i.succ (t,y)) ho hK sub
        ((sc i.succ).comp (contDiff_const.prodMk contDiff_id)) (vanish i.succ t ht),
        mul_zero, neg_zero]
    · intro i _
      have : Continuous fun x => -((-1:ℝ) ^ (i.val+1) * fderiv ℝ (c i.succ) (t,x) (0,b i)) :=
        (continuous_const.mul ((((sc i.succ).continuous_fderiv one_ne_zero).comp
          (Continuous.prodMk_right t)).clm_apply continuous_const)).neg
      exact (this.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  -- integrate over time first
  have ftc (x) : ∫ t in (0:ℝ)..1, a' (t,x) = c 0 (1,x) - c 0 (0,x) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => c 0 (t,x))
    · intro t _
      exact ((sc 0).differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    · exact (ca'.comp (Continuous.prodMk_left x)).intervalIntegrable _ _
  have swap := intervalIntegral_integral_swap (a := 0) (b := 1)
    (μ := (volume : Measure E).restrict Ω) (f := fun t x => a' (t,x)) (by
      rw [Measure.prod_restrict, uIoc_of_le zero_le_one]
      exact (ca'.continuousOn.integrableOn_compact
        (isCompact_Icc.prod hb.isCompact_closure)).mono_set
          (prod_mono Ioc_subset_Icc_self subset_closure))
  have int (t : ℝ) : IntegrableOn (fun x => c 0 (t,x)) Ω :=
    (((sc 0).continuous.comp (Continuous.prodMk_right t)).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  have res : (0:ℝ) = (∫ x in Ω, c 0 (1,x)) - ∫ x in Ω, c 0 (0,x) := by
    rw [← integral_sub (int 1) (int 0)]
    simp only [← ftc]
    rw [← swap, intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    exact inner t (by rwa [uIcc_of_le zero_le_one] at ht)
  have e (t : ℝ) : I φ Ω (fun x => G (t,x)) = ∫ x in Ω, c 0 (t,x) := by
    simp only [I, c, coeff_zero b hG]
  rw [e, e]
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- top.degree.degree.proof, step 2. Isolate each regular solution by local inversion. -/
theorem finiteFibre (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {g : E → E}
    (hg : ContDiff ℝ ∞ g) (h : ∀ x ∈ frontier Ω, g x ≠ 0)
    (hr : ∀ x ∈ Ω, g x = 0 → (fderiv ℝ g x).det ≠ 0) :
    {x ∈ Ω | g x = 0}.Finite ∧ ∀ x ∈ Ω, g x = 0 →
      ∃ u : OpenPartialHomeomorph E E, x ∈ u.source ∧ ∀ y, u y = g y := by
  have loc : ∀ x ∈ Ω, g x = 0 →
      ∃ u : OpenPartialHomeomorph E E, x ∈ u.source ∧ ∀ y, u y = g y := by
    intro x hx hz
    let A := (fderiv ℝ g x).toLinearMap
    have ha : A.det ≠ 0 := hr x hx hz
    let e := (A.equivOfDetNeZero ha).toContinuousLinearEquiv
    have he : (e : E →L[ℝ] E) = fderiv ℝ g x := by
      ext y
      change (A.equivOfDetNeZero ha) y = A y
      simp [LinearMap.equivOfDetNeZero]
    have hd : HasFDerivAt g (e : E →L[ℝ] E) x := by
      rw [he]; exact (hg.differentiable (by simp) x).hasFDerivAt
    exact ⟨hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp),
      hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), fun _ => rfl⟩
  refine ⟨?_, loc⟩
  have eq : {x ∈ Ω | g x = 0} = closure Ω ∩ g ⁻¹' {0} := by
    ext x
    exact ⟨fun hx => ⟨subset_closure hx.1,hx.2⟩, fun hx =>
      ⟨by by_contra hn; exact h x (by rw [frontier,ho.interior_eq]; exact ⟨hx.1,hn⟩) hx.2,hx.2⟩⟩
  have hk : IsCompact {x ∈ Ω | g x = 0} := by
    rw [eq]
    exact hb.isCompact_closure.inter_right (isClosed_singleton.preimage hg.continuous)
  apply hk.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨u,hu,ug⟩ := loc x hx.1 hx.2
  refine ⟨u.source,u.open_source,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hu,hx⟩)⟩
  intro y hy
  exact u.injOn hy.1 hu (by rw [ug,ug,hy.2.2,hx.2])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma fderiv_scaled {g : E → E} (hg : ContDiff ℝ ∞ g) (l : ℝ) (x : E) :
    fderiv ℝ (fun y => l • g y) x = l • fderiv ℝ g x :=
  fderiv_fun_const_smul (hg.differentiable (by simp) x) l

/-- One neighbourhood of a regular zero contributes the sign of the determinant. -/
lemma single {φ : E → ℝ} (sφ : ∀ y, 1 ≤ ‖y‖ → φ y = 0) (iφ : ∫ y, φ y = 1) {g : E → E}
    (hg : ContDiff ℝ ∞ g) {V : Set E} (oV : IsOpen V) {ρ l s : ℝ} (hl : 0 < l) (hs : 1 ≤ l * ρ)
    (inj : InjOn g V) (im : g '' V = ball 0 ρ) (sg : ∀ y ∈ V, (fderiv ℝ g y).det = s * |(fderiv ℝ g y).det|) :
    ∫ x in V, φ (l • g x) * (fderiv ℝ (fun y => l • g y) x).det = s := by
  let G := fun x => l • g x
  have dG : ∀ x ∈ V, HasFDerivWithinAt G (fderiv ℝ G x) V x := fun x _ =>
    ((contDiff_const.smul hg).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) x).hasFDerivAt.hasFDerivWithinAt
  have iG : InjOn G V := fun x hx y hy e => inj hx hy (smul_right_injective E hl.ne' e)
  have change := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E)
    oV.measurableSet dG iG φ
  have full : ∫ y in G '' V, φ y = 1 := by
    rw [← iφ]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    apply sφ
    by_contra! hn
    apply hy
    have : l⁻¹ • y ∈ g '' V := by
      rw [im, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hl.le,
        inv_mul_lt_iff₀ hl]
      linarith
    obtain ⟨x,hx,e⟩ := this
    exact ⟨x,hx,by simp only [G, e, smul_inv_smul₀ hl.ne']⟩
  rw [full] at change
  calc
    _ = ∫ x in V, s * (|(fderiv ℝ G x).det| • φ (G x)) := by
      apply setIntegral_congr_fun oV.measurableSet
      intro x hx
      have d : (fderiv ℝ G x).det = l ^ finrank ℝ E * (fderiv ℝ g x).det := by
        rw [fderiv_scaled hg]
        exact LinearMap.det_smul l (fderiv ℝ g x : E →ₗ[ℝ] E)
      change φ (G x) * (fderiv ℝ G x).det = s * (|(fderiv ℝ G x).det| • φ (G x))
      rw [d, abs_mul, abs_of_pos (pow_pos hl _), smul_eq_mul]
      nth_rw 1 [sg x hx]
      ring
    _ = s := by rw [integral_const_mul, ← change, mul_one]

/-- top.degree.degree.proof, step 2. For a regular zero set the integral counts. -/
theorem count (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {φ : E → ℝ}
    (sφ : ∀ y, 1 ≤ ‖y‖ → φ y = 0) (iφ : ∫ y, φ y = 1) (cφ : Continuous φ) {g : E → E}
    (hg : ContDiff ℝ ∞ g) (h : ∀ x ∈ frontier Ω, g x ≠ 0)
    (hr : ∀ x ∈ Ω, g x = 0 → (fderiv ℝ g x).det ≠ 0) :
    ∀ᶠ l : ℝ in atTop, I φ Ω (fun x => l • g x) =
      ((∑ᶠ x ∈ {x ∈ Ω | g x = 0}, (SignType.sign (fderiv ℝ g x).det : ℤ) : ℤ) : ℝ) := by
  classical
  obtain ⟨fin,loc⟩ := finiteFibre ho hb hg h hr
  let S := {x ∈ Ω | g x = 0}
  change S.Finite at fin
  let sg := fun x => (SignType.sign (fderiv ℝ g x).det : ℝ)
  have cd : Continuous fun x => (fderiv ℝ g x).det :=
    ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by simp))
  obtain ⟨U,hU,dU⟩ := fin.t2_separation
  -- a neighbourhood with an inverse and a constant sign
  have nb (x) (hx : x ∈ S) : ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U x ∩ Ω ∧ InjOn g W ∧
      (∃ ρ > 0, ball 0 ρ ⊆ g '' W) ∧ ∀ y ∈ W, (fderiv ℝ g y).det = sg x * |(fderiv ℝ g y).det| := by
    obtain ⟨u,hu,ug⟩ := loc x hx.1 hx.2
    let W := u.source ∩ (U x ∩ (Ω ∩ {y | 0 < (fderiv ℝ g x).det * (fderiv ℝ g y).det}))
    have oW : IsOpen W := u.open_source.inter ((hU x).2.inter (ho.inter
      (isOpen_lt continuous_const (continuous_const.mul cd))))
    have xW : x ∈ W := ⟨hu,(hU x).1,hx.1,mul_self_pos.mpr (hr x hx.1 hx.2)⟩
    refine ⟨W,oW,xW,fun y hy => ⟨hy.2.1,hy.2.2.1⟩,?_,?_,?_⟩
    · intro y hy z hz e
      exact u.injOn hy.1 hz.1 (by rw [ug,ug,e])
    · have op := u.isOpen_image_of_subset_source oW inter_subset_left
      have eq : u '' W = g '' W := image_congr fun y _ => ug y
      rw [eq] at op
      exact Metric.isOpen_iff.mp op 0 ⟨x,xW,hx.2⟩
    · intro y hy
      have p : 0 < (fderiv ℝ g x).det * (fderiv ℝ g y).det := hy.2.2.2
      rcases lt_trichotomy (fderiv ℝ g x).det 0 with n|n|n
      · have : (fderiv ℝ g y).det < 0 := by nlinarith
        simp [sg, sign_neg n, abs_of_neg this]
      · simp [n] at p
      · have : 0 < (fderiv ℝ g y).det := by nlinarith
        simp [sg, sign_pos n, abs_of_pos this]
  choose! W oW xW sW iW bW gW using nb
  choose! r pr br using bW
  obtain ⟨ρ,hρ,le⟩ : ∃ ρ > 0, ∀ x ∈ S, ρ ≤ r x := by
    rcases S.eq_empty_or_nonempty with e|ne
    · exact ⟨1,one_pos,by simp [e]⟩
    · obtain ⟨x,hx,m⟩ := S.exists_min_image r fin ne
      exact ⟨r x,pr x hx,m⟩
  let V := fun x => W x ∩ g ⁻¹' ball 0 ρ
  have oV (x) (hx : x ∈ S) : IsOpen (V x) := (oW x hx).inter (isOpen_ball.preimage hg.continuous)
  have im (x) (hx : x ∈ S) : g '' V x = ball 0 ρ := by
    rw [image_inter_preimage]
    exact inter_eq_right.mpr ((ball_subset_ball (le x hx)).trans (br x hx))
  have dV : (S : Set E).PairwiseDisjoint V := by
    intro x hx y hy n
    exact (dU hx hy n).mono (fun z hz => (sW x hx hz.1).1) (fun z hz => (sW y hy hz.1).1)
  -- outside the neighbourhoods the map stays away from zero
  let R := closure Ω \ ⋃ x ∈ S, V x
  have cR : IsCompact R := hb.isCompact_closure.diff (isOpen_biUnion oV)
  obtain ⟨m,hm,low⟩ : ∃ m > 0, ∀ x ∈ R, m ≤ ‖g x‖ := by
    apply cR.exists_forall_le' hg.continuous.norm.continuousOn
    intro x hx
    rw [norm_pos_iff]
    intro z
    have hΩ : x ∈ Ω := by
      by_contra n
      exact h x (by rw [frontier,ho.interior_eq]; exact ⟨hx.1,n⟩) z
    exact hx.2 (mem_biUnion (show x ∈ S from ⟨hΩ,z⟩)
      ⟨xW x ⟨hΩ,z⟩, by simpa [z] using hρ⟩)
  filter_upwards [eventually_ge_atTop ρ⁻¹, eventually_ge_atTop m⁻¹, eventually_gt_atTop 0]
    with l l1 l2 hl
  have subV : (⋃ x ∈ fin.toFinset, V x) ⊆ Ω := by
    intro y hy
    simp only [mem_iUnion, Finite.mem_toFinset] at hy
    obtain ⟨x,hx,hy⟩ := hy
    exact (sW x hx hy.1).2
  have int (x) (hx : x ∈ S) : IntegrableOn
      (fun y => φ (l • g y) * (fderiv ℝ (fun y => l • g y) y).det) (V x) := by
    have : Continuous fun y => φ (l • g y) * (fderiv ℝ (fun y => l • g y) y).det :=
      (cφ.comp (hg.continuous.const_smul l)).mul (ContinuousLinearMap.continuous_det.comp
        ((contDiff_const.smul hg).continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)))
    exact (this.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
      (fun y hy => subset_closure (sW x hx hy.1).2)
  rw [I, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet subV,
    integral_biUnion_finset]
  · change _ = ((∑ᶠ x ∈ S, (SignType.sign (fderiv ℝ g x).det : ℤ) : ℤ) : ℝ)
    rw [finsum_mem_eq_finite_toFinset_sum _ fin, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finite.mem_toFinset] at hx
    rw [single sφ iφ hg (oV x hx) hl (by rwa [inv_le_iff_one_le_mul₀ hρ] at l1)
      ((iW x hx).mono inter_subset_left) (im x hx) (fun y hy => gW x hx y hy.1)]
    simp only [sg]
    cases SignType.sign (fderiv ℝ g x).det <;> simp
  · intro x hx
    exact (oV x (by simpa using hx)).measurableSet
  · rw [Finite.coe_toFinset]; exact dV
  · intro x hx
    exact int x (by simpa using hx)
  · intro y hy
    have : y ∈ R := ⟨subset_closure hy.1, by simpa using hy.2⟩
    rw [sφ, zero_mul]
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    rw [inv_le_iff_one_le_mul₀ hm] at l2
    exact l2.trans (mul_le_mul_of_nonneg_left (low y this) hl.le)

end Arche.Lessons.Degree.DegreeIntegral
