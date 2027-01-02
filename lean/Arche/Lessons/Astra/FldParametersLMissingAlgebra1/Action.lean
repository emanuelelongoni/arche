import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Shared
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Separate
noncomputable section
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Action
open Filter Arche.Lessons.RiemannSurfaces.Shared Arche.Lessons.RiemannSurfaces.Functions
open scoped Topology Manifold ContDiff
set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

lemma compose {g : X → ℂ} {d : X → X} (hg : Mero g) (hd : Holo d) : Mero (g ∘ d) := by
  intro p
  let e := chartAt ℂ p
  let c := chartAt ℂ (d p)
  have hp : p ∈ e.source := mem_chart_source _ _
  have hq : d p ∈ c.source := mem_chart_source _ _
  have hd' : AnalyticAt ℂ (inCharts e c d) (e p) :=
    HoloAt.analytic (hd p) (IsManifold.chart_mem_maximalAtlas p)
      (IsManifold.chart_mem_maximalAtlas (d p)) hp hq
  have hg' : MeromorphicAt (fun z => g (c.symm z)) (inCharts e c d (e p)) := by
    rw [show inCharts e c d (e p) = c (d p) by simp [inCharts,e.left_inv hp]]
    exact hg (d p)
  refine (hg'.comp_analyticAt hd').congr ?_
  have hv := near_chart (P := fun x => d x ∈ c.source) hp
    ((hd p).continuousAt (c.open_source.mem_nhds hq))
  filter_upwards [nhdsWithin_le_nhds hv] with z hz
  exact congrArg g (c.left_inv hz)

variable {D : Type*} [Group D] [MulAction D X]
variable (act : ∀ d : D, Holo (fun x : X => d • x))

def pre (d : D) (g : Shared.M X) : Shared.M X :=
  ⟨g.val.compTendsto (fun x => d⁻¹ • x) (MulAction.injective d⁻¹).tendsto_cofinite, by
    obtain ⟨g, f,hf,rfl⟩ := g
    exact ⟨_,compose hf (act d⁻¹),rfl⟩⟩

lemma pre_one (g : Shared.M X) : pre act 1 g = g := by
  obtain ⟨g,f,hf,rfl⟩ := g
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun x => show f ((1 : D)⁻¹ • x) = f x by simp

lemma pre_mul (a b : D) (g : Shared.M X) : pre act (a*b) g = pre act a (pre act b g) := by
  obtain ⟨g,f,hf,rfl⟩ := g
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun x => show f ((a*b)⁻¹ • x) = f (b⁻¹ • a⁻¹ • x) by simp [mul_smul]

variable [T2Space X] [ConnectedSpace X] [CompactSpace X] [Infinite X]

def action [Algebra (RatFunc ℂ) (Shared.M X)]
    (fixes : ∀ d : D, ∀ r, pre act d (algebraMap (RatFunc ℂ) (Shared.M X) r) =
      algebraMap (RatFunc ℂ) (Shared.M X) r) : D →* Gal(Shared.M X / RatFunc ℂ) where
  toFun d :=
    { toFun := pre act d
      invFun := pre act d⁻¹
      left_inv := by intro g; rw [← pre_mul,inv_mul_cancel,pre_one]
      right_inv := by intro g; rw [← pre_mul,mul_inv_cancel,pre_one]
      map_add' := by
        rintro ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩
        rfl
      map_mul' := by
        rintro ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩
        rfl
      map_smul' := by
        intro r g
        rw [Algebra.smul_def,Algebra.smul_def]
        conv_rhs => lhs;rw [← fixes d r]
        generalize algebraMap (RatFunc ℂ) (Shared.M X) r = a
        obtain ⟨_,f,hf,rfl⟩ := a
        obtain ⟨_,g,hg,rfl⟩ := g
        rfl }
  map_one' := AlgEquiv.ext (pre_one act)
  map_mul' a b := AlgEquiv.ext (pre_mul act a b)

lemma faithful [FaithfulSMul D X]
    (sep : ∀ x y : X, x ≠ y → ∃ g : X → OnePoint ℂ, Holo g ∧ g x ≠ g y)
    {a b : D} (eq : ∀ g, pre act a g = pre act b g) : a = b := by
  apply inv_injective
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro x
  by_contra h
  let u : Bool → X := fun t => if t then a⁻¹ • x else b⁻¹ • x
  have inj : Function.Injective u := by
    intro i j
    cases i <;> cases j <;> simp [u,h,Ne.symm h]
  obtain ⟨g,hg,reg,diff⟩ := Separate.certificate u inj sep
  have equal : (fun y => g (a⁻¹ • y)) =ᶠ[cofinite] fun y => g (b⁻¹ • y) :=
    Germ.coe_eq.mp (congrArg Subtype.val (eq (Shared.mk g hg)))
  have ha : ContinuousAt (fun y : X => g (a⁻¹ • y)) x :=
    (reg true).continuousAt.comp (f := fun x : X => a⁻¹ • x) (act a⁻¹ x).continuousAt
  have hb : ContinuousAt (fun y : X => g (b⁻¹ • y)) x :=
    (reg false).continuousAt.comp (f := fun x : X => b⁻¹ • x) (act b⁻¹ x).continuousAt
  have := punctured x
  have e := tendsto_nhds_unique_of_eventuallyEq
    (ha.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))) (hb.mono_left nhdsWithin_le_nhds)
    (equal.filter_mono (nhdsNE_le_cofinite x))
  exact (by decide : true ≠ false) (@diff true false e)

theorem certificate (D : Type*) [Group D] [MulAction D X] [FaithfulSMul D X]
    (f : X → OnePoint ℂ) (hf : Holo f) (ht : Tendsto (toC ∘ f) cofinite cofinite)
    (act : ∀ d : D, Holo (fun x : X => d • x)) (comm : ∀ d : D, ∀ x : X, f (d • x) = f x)
    (sep : ∀ x y : X, x ≠ y → ∃ g : X → OnePoint ℂ, Holo g ∧ g x ≠ g y) :
    letI := (Shared.pull (toC ∘ f) (mero_toC hf) ht).toAlgebra
    ∃ ρ : D →* Gal(Shared.M X / RatFunc ℂ), Function.Injective ρ := by
  let := (Shared.pull (toC ∘ f) (mero_toC hf) ht).toAlgebra
  have fixes (d : D) (r : RatFunc ℂ) :
      pre act d (algebraMap (RatFunc ℂ) (Shared.M X) r) =
        algebraMap (RatFunc ℂ) (Shared.M X) r := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro x
    change Shared.value (toC ∘ f) r (d⁻¹ • x) = Shared.value (toC ∘ f) r x
    simp [Shared.value,comm]
  exact ⟨action act fixes,fun {_ _} e => faithful act sep (fun g => DFunLike.congr_fun e g)⟩

end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Action
