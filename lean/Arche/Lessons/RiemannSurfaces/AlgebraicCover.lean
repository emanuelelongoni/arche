import Arche.Lessons.RiemannSurfaces.AlgebraicPoly
import Arche.Lessons.RiemannSurfaces.AlgebraicTrace
import Arche.Lessons.RiemannSurfaces.Punctures
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The curve `F = 0` without its bad fibres is a covering, step 1 of
`geo.riemann-surfaces.algebraic.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.AlgebraicCover
noncomputable section
open Set Filter Metric Polynomial Topology
open Arche.Lessons.RiemannSurfaces Shared Functions EgSphereTorus AlgebraicPoly
open scoped Topology Manifold ContDiff
set_option linter.unusedSectionVars false

/-- Near a simple solution the equation is solved by an analytic function. -/
lemma implicit {F : ℂ[X][X]} {a₀ b₀ : ℂ} (h0 : F.evalEval a₀ b₀ = 0)
    (h1 : (derivative F).evalEval a₀ b₀ ≠ 0) : ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ a₀ ∧ σ a₀ = b₀ ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (a₀, b₀), F.evalEval v.1 v.2 = 0 ↔ σ v.1 = v.2 := by
  let G : ℂ × ℂ → ℂ := fun v => F.evalEval v.1 v.2
  have e (v : ℂ × ℂ) : G v = ∑ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).eval v.1 * v.2 ^ i := by
    simp only [G]
    rw [← eval_spec, eval_eq_sum_range' (n := F.natDegree + 1)
      (Nat.lt_succ_of_le natDegree_map_le)]
    simp
  have cd : ContDiff ℂ ω G := by
    have : G = fun v => ∑ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).eval v.1 * v.2 ^ i :=
      funext e
    rw [this]
    refine ContDiff.sum fun i _ => ContDiff.mul ?_ (contDiff_snd.pow i)
    exact ((F.coeff i).differentiable.contDiff (n := ω)).comp contDiff_fst
  have cda := cd.contDiffAt (x := (a₀, b₀))
  have d2 : HasDerivAt (fun t => G (a₀, t)) ((derivative F).evalEval a₀ b₀) b₀ := by
    have := (spec F a₀).hasDerivAt b₀
    rw [spec, derivative_map, eval_spec (F := derivative F)] at this
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    exact (eval_spec a₀ t).symm
  have key : (fderiv ℂ G (a₀, b₀) ∘L .inr ℂ ℂ ℂ) =
      ContinuousLinearMap.toSpanSingleton ℂ ((derivative F).evalEval a₀ b₀) := by
    have h2 := (cda.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun t : ℂ => (a₀, t)) (.inr ℂ ℂ ℂ) b₀ := hasFDerivAt_prodMk_right a₀ b₀
    exact (h2.comp b₀ h3).unique d2.hasFDerivAt
  have inv : (fderiv ℂ G (a₀, b₀) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    rw [key]
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ h1), ?_⟩
    ext; simp
  refine ⟨cda.implicitFunction (by simp) inv, ?_, ?_, ?_⟩
  · exact (cda.contDiffAt_implicitFunction (by simp) inv).analyticAt
  · exact cda.implicitFunction_apply_self (by simp) inv
  · have := cda.eventually_apply_eq_iff_implicitFunction (by simp) inv
    simpa [G, h0] using this

/-- `D` vanishes at all bad values of the first coordinate. -/
structure Good (F : ℂ[X][X]) (D : ℂ[X]) : Prop where
  ne : D ≠ 0
  lead : ∀ a, D.eval a ≠ 0 → F.leadingCoeff.eval a ≠ 0
  der : ∀ a b, D.eval a ≠ 0 → F.evalEval a b = 0 → (derivative F).evalEval a b ≠ 0
  card : ∀ a, D.eval a ≠ 0 → {b | F.evalEval a b = 0}.ncard = F.natDegree

lemma exists_good {F : ℂ[X][X]} (hF : Irreducible F) (hd : F.natDegree ≠ 0) : ∃ D, Good F D := by
  obtain ⟨A, B, r, hr, e⟩ := derivative_identity hF hd
  have h (a) (h : (F.leadingCoeff * r).eval a ≠ 0) :
      F.leadingCoeff.eval a ≠ 0 ∧ r.eval a ≠ 0 := by rwa [eval_mul, mul_ne_zero_iff] at h
  exact ⟨F.leadingCoeff * r, mul_ne_zero (leadingCoeff_ne_zero.mpr hF.ne_zero) hr,
    fun a ha => (h a ha).1, fun a b ha => derivative_ne e (h a ha).2,
    fun a ha => zeros_card e (h a ha).1 (h a ha).2⟩

/-- A bound for the solutions over `a`. -/
def bound (F : ℂ[X][X]) (a : ℂ) : ℝ :=
  ∑ i ∈ Finset.range F.natDegree, ‖(F.coeff i).eval a / F.leadingCoeff.eval a‖ + 1

lemma le_bound {F : ℂ[X][X]} {a b : ℂ} (h : F.leadingCoeff.eval a ≠ 0) (h0 : F.evalEval a b = 0) :
    ‖b‖ ≤ bound F a := by
  have h1 := IsRoot.norm_lt_cauchyBound (p := spec F a) (spec_ne h) (a := b)
    (by rw [IsRoot, eval_spec, h0])
  have h2 : ‖b‖ < (cauchyBound (spec F a) : ℝ) := by exact_mod_cast h1
  refine h2.le.trans ?_
  unfold cauchyBound bound
  rw [spec_degree h]
  have lc : (spec F a).leadingCoeff = F.leadingCoeff.eval a := by
    rw [leadingCoeff, spec_degree h]; simp
  rw [lc]
  push_cast
  refine add_le_add_left ?_ _
  have h3 : ((Finset.range F.natDegree).sup fun x => ‖(spec F a).coeff x‖₊) ≤
      ∑ i ∈ Finset.range F.natDegree, ‖(F.coeff i).eval a‖₊ :=
    Finset.sup_le fun i hi => by
      have := Finset.single_le_sum (f := fun i => ‖(F.coeff i).eval a‖₊)
        (fun _ _ => zero_le) hi
      simpa using this
  have h4 : (((Finset.range F.natDegree).sup fun x => ‖(spec F a).coeff x‖₊ : NNReal) : ℝ) ≤
      ∑ i ∈ Finset.range F.natDegree, ‖(F.coeff i).eval a‖ := by
    have := NNReal.coe_le_coe.mpr h3
    rwa [NNReal.coe_sum] at this
  simp_rw [norm_div, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right h4 (norm_nonneg _)

lemma bound_cont {F : ℂ[X][X]} {A : Set ℂ} (h : ∀ a ∈ A, F.leadingCoeff.eval a ≠ 0) :
    ContinuousOn (bound F) A := by
  have cp (P : ℂ[X]) : ContinuousOn (fun a => P.eval a) A := P.continuous.continuousOn
  have t (i : ℕ) : ContinuousOn (fun a => ‖(F.coeff i).eval a / F.leadingCoeff.eval a‖) A :=
    ((cp (F.coeff i)).div (cp F.leadingCoeff) h).norm
  have s : ContinuousOn (fun a => ∑ i ∈ Finset.range F.natDegree,
      ‖(F.coeff i).eval a / F.leadingCoeff.eval a‖) A := continuousOn_finsetSum _ fun i _ => t i
  exact s.add continuousOn_const

/-- The bad points of the sphere. -/
def bad (D : ℂ[X]) : Set (OnePoint ℂ) := {x | x = OnePoint.infty ∨ D.eval (toC x) = 0}

lemma bad_finite {D : ℂ[X]} (h : D ≠ 0) : (bad D).Finite := by
  refine ((finite_singleton OnePoint.infty).union
    ((D.roots.toFinset.finite_toSet).image ((↑) : ℂ → OnePoint ℂ))).subset ?_
  rintro x hx
  by_cases hi : x = OnePoint.infty
  · exact .inl hi
  · refine .inr ⟨toC x, ?_, coe_toC hi⟩
    simpa [h] using hx.resolve_left hi

lemma not_bad {D : ℂ[X]} {x : OnePoint ℂ} (h : x ∈ (bad D)ᶜ) :
    x ≠ OnePoint.infty ∧ D.eval (toC x) ≠ 0 := by
  simpa [bad] using h

lemma coe_not_bad {D : ℂ[X]} {a : ℂ} : (a : OnePoint ℂ) ∈ (bad D)ᶜ ↔ D.eval a ≠ 0 := by
  simp [bad]

variable {F : ℂ[X][X]} {D : ℂ[X]}

/-- The curve without the bad fibres. -/
abbrev Curve (F : ℂ[X][X]) (D : ℂ[X]) :=
  {v : ℂ × ℂ // F.evalEval v.1 v.2 = 0 ∧ D.eval v.1 ≠ 0}

/-- The projection to the first coordinate. -/
def fst (e : Curve F D) : ↥(bad D)ᶜ := ⟨(e.1.1 : OnePoint ℂ), coe_not_bad.mpr e.2.2⟩

lemma toC_fst (e : Curve F D) : toC (fst e).1 = e.1.1 := rfl

lemma continuous_fst' : Continuous (fst : Curve F D → _) :=
  (OnePoint.continuous_coe.comp (_root_.continuous_fst.comp continuous_subtypeVal)).subtype_mk _

lemma continuous_toC : Continuous fun y : ↥(bad D)ᶜ => toC y.1 := by
  have : (fun y : ↥(bad D)ᶜ => toC y.1) = fun y => finChart y.1 :=
    funext fun y => (finChart_eq (not_bad y.2).1).symm
  rw [this]
  exact finChart.continuousOn.comp_continuous continuous_subtypeVal
    fun y => by simpa using (not_bad y.2).1

lemma toC_inj {y y' : ↥(bad D)ᶜ} (h : toC y.1 = toC y'.1) : y = y' := Subtype.ext (by
  rw [← coe_toC (not_bad y.2).1, h, coe_toC (not_bad y'.2).1])

lemma curve_cont (F : ℂ[X][X]) : Continuous fun v : ℂ × ℂ => F.evalEval v.1 v.2 := by
  have : (fun v : ℂ × ℂ => F.evalEval v.1 v.2) =
      fun v => ∑ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).eval v.1 * v.2 ^ i := by
    ext v
    rw [← eval_spec, eval_eq_sum_range' (n := F.natDegree + 1)
      (Nat.lt_succ_of_le natDegree_map_le)]
    simp
  rw [this]
  fun_prop

variable (g : Good F D)
include g

lemma local_homeo : IsLocalHomeomorph (fst : Curve F D → _) := by
  have loc (e : Curve F D) := implicit e.2.1 (g.der _ _ e.2.2 e.2.1)
  have op : IsOpenMap (fst : Curve F D → _) := by
    refine isOpenMap_iff_nhds_le.mpr fun e W hW => ?_
    replace hW : fst ⁻¹' W ∈ 𝓝 e := hW
    obtain ⟨σ, aσ, σ0, hσ⟩ := loc e
    obtain ⟨V, hV, sV⟩ := (mem_nhds_induced (Subtype.val : Curve F D → ℂ × ℂ) e _).mp hW
    have c : ContinuousAt (fun a => (a, σ a)) e.1.1 := continuousAt_id.prodMk aσ.continuousAt
    have c' : Tendsto (fun a => (a, σ a)) (𝓝 e.1.1) (𝓝 (e.1.1, e.1.2)) := by
      have := c.tendsto; rwa [σ0] at this
    have n1 := (c'.eventually hσ).and (c'.eventually hV)
    have n2 := (continuous_toC (D := D)).continuousAt (x := fst e) |>.eventually n1
    filter_upwards [n2] with y hy
    have hD := (not_bad y.2).2
    let e' : Curve F D := ⟨(toC y.1, σ (toC y.1)), hy.1.mpr rfl, hD⟩
    have : fst e' = y := toC_inj rfl
    rw [← this]
    exact sV (show e' ∈ Subtype.val ⁻¹' V from hy.2)
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro e
  obtain ⟨σ, aσ, σ0, hσ⟩ := loc e
  have n : ∀ᶠ e' : Curve F D in 𝓝 e, σ e'.1.1 = e'.1.2 := by
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hσ] with e' h
    exact h.mp e'.2.1
  obtain ⟨U, hU, oU, mU⟩ := _root_.eventually_nhds_iff.mp n
  refine ⟨U, oU.mem_nhds mU, .of_continuous_injective_isOpenMap
    (continuous_fst'.comp continuous_subtypeVal) ?_ (op.domRestrict oU)⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  have h1 : a.1.1 = b.1.1 := congrArg (fun y : ↥(bad D)ᶜ => toC y.1) h
  refine Subtype.ext (Subtype.ext (Prod.ext h1 ?_))
  have := hU a ha
  have := hU b hb
  simp_all

lemma proper : IsProperMap (fst : Curve F D → _) := by
  have : LocallyCompactSpace ↥(bad D)ᶜ :=
    (bad_finite g.ne).isClosed.isOpen_compl.locallyCompactSpace
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_fst', fun K hK => ?_⟩
  have cK := hK.image continuous_toC
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have nz : ∀ a ∈ (fun y : ↥(bad D)ᶜ => toC y.1) '' K, D.eval a ≠ 0 := by
    rintro _ ⟨y, -, rfl⟩; exact (not_bad y.2).2
  have cb := bound_cont fun a ha => g.lead a (nz a ha)
  obtain ⟨R, hR⟩ := (cK.image_of_continuousOn cb).bddAbove
  have e : Subtype.val '' ((fst : Curve F D → _) ⁻¹' K) =
      (((fun y : ↥(bad D)ᶜ => toC y.1) '' K) ×ˢ closedBall (0 : ℂ) R) ∩
        {v | F.evalEval v.1 v.2 = 0} := by
    ext v
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨⟨⟨_, he, rfl⟩, ?_⟩, e.2.1⟩
      rw [mem_closedBall_zero_iff]
      exact (le_bound (g.lead _ e.2.2) e.2.1).trans (hR ⟨_, ⟨_, he, rfl⟩, rfl⟩)
    · rintro ⟨⟨⟨y, hy, e⟩, -⟩, h0⟩
      refine ⟨⟨v, h0, by rw [← e]; exact (not_bad y.2).2⟩, ?_, rfl⟩
      have : fst (⟨v, h0, by rw [← e]; exact (not_bad y.2).2⟩ : Curve F D) = y := toC_inj e.symm
      rwa [mem_preimage, this]
  rw [e]
  exact (cK.prod (isCompact_closedBall _ _)).inter_right
    (isClosed_singleton.preimage (curve_cont F))

omit g in
lemma fibre_eq (y : ↥(bad D)ᶜ) : (fun e : Curve F D => e.1.2) '' (fst ⁻¹' {y}) =
    {b | F.evalEval (toC y.1) b = 0} := by
  ext b
  constructor
  · rintro ⟨e, rfl, rfl⟩; exact e.2.1
  · intro h
    exact ⟨⟨(toC y.1, b), h, (not_bad y.2).2⟩, toC_inj rfl, rfl⟩

omit g in
lemma fibre_inj (y : ↥(bad D)ᶜ) : InjOn (fun e : Curve F D => e.1.2) (fst ⁻¹' {y}) := by
  intro e he e' he' h
  have : toC (fst e).1 = toC (fst e').1 := by rw [show fst e = y from he, show fst e' = y from he']
  exact Subtype.ext (Prod.ext this h)

lemma fibre_ncard (y : ↥(bad D)ᶜ) : ((fst : Curve F D → _) ⁻¹' {y}).ncard = F.natDegree := by
  rw [← (fibre_inj y).ncard_image, fibre_eq]
  exact g.card _ (not_bad y.2).2

lemma fibre_finite (hd : F.natDegree ≠ 0) (y : ↥(bad D)ᶜ) :
    ((fst : Curve F D → _) ⁻¹' {y}).Finite :=
  finite_of_ncard_ne_zero (by rw [fibre_ncard g]; exact hd)

/-- Step 1, for the whole curve and for each part that is open and closed. -/
theorem covering (hd : F.natDegree ≠ 0) {K : Set (Curve F D)}
    (hK : IsClopen K) : IsCoveringMap (fun e : K => fst e.1) := by
  have cl : IsClosedMap (fun e : K => fst e.1) :=
    (proper g).isClosedMap.comp hK.isClosed.isClosedMap_subtypeVal
  have lh : IsLocalHomeomorph (fun e : K => fst e.1) :=
    (local_homeo g).comp hK.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine cl.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => ?_) fun e _ => lh e
  exact (fibre_finite g hd y).preimage (f := (Subtype.val : K → Curve F D))
    Subtype.val_injective.injOn

end
end Arche.Lessons.RiemannSurfaces.AlgebraicCover
