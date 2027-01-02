import Arche.Lessons.RiemannSurfaces.Sphere
import Mathlib
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Shared
noncomputable section
set_option linter.unusedSectionVars false
open Filter Polynomial Arche.Lessons.RiemannSurfaces Shared Functions
open scoped Topology Manifold ContDiff
variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]

abbrev Ambient := Germ (cofinite : Filter X) ℂ
def functions : Subring (Ambient X) where
  carrier := {g | ∃ h : X → ℂ, Mero h ∧ (h : Ambient X) = g}
  zero_mem' := ⟨0, fun _ => MeromorphicAt.const 0 _, rfl⟩
  one_mem' := ⟨1, fun _ => MeromorphicAt.const 1 _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    exact ⟨g+h, fun p => (hg p).add (hh p), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    exact ⟨g*h, fun p => MeromorphicAt.mul (hg p) (hh p), rfl⟩
  neg_mem' := by
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨-g, fun p => MeromorphicAt.neg (hg p), rfl⟩

abbrev M := ↥(functions X)
variable {X}
def mk (h : X → ℂ) (hh : Mero h) : M X := ⟨h, h, hh, rfl⟩

variable [IsManifold 𝓘(ℂ) ω X] [T2Space X] [ConnectedSpace X] [CompactSpace X] [Infinite X]

theorem fieldProof : IsField (M X) := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  rintro ⟨_,g,hg,rfl⟩ ne
  obtain ⟨q,hq⟩ : ∃ q, ord g q ≠ ⊤ := by
    by_contra! h
    apply ne
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact eventually_cofinite.mpr (finite_of_near fun p => (ord_eq_top.mp (h p)).mono
      fun x hx hn => hn hx)
  refine ⟨mk g⁻¹ (fun p => (hg p).inv), Subtype.ext ?_⟩
  change ((g * g⁻¹ : X → ℂ) : Ambient X) = ((1 : X → ℂ) : Ambient X)
  apply Germ.coe_eq.mpr
  apply eventually_cofinite.mpr
  apply finite_of_near
  intro p
  have ev : ∀ᶠ x in 𝓝[≠] p, g x ≠ 0 := of_near_chart_ne (mem_chart_source ℂ p)
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hg p)).mp (ord_top hg hq p))
  exact ev.mono fun x hx hn => hn (mul_inv_cancel₀ hx)

instance : Field (M X) := fieldProof.toField

variable (u : X → ℂ) (hu : Mero u) (ht : Tendsto u cofinite cofinite)
def value (r : RatFunc ℂ) (x : X) := RatFunc.eval (RingHom.id ℂ) (u x) r
include hu in
lemma meroValue (r : RatFunc ℂ) : Mero (value u r) := by
  intro p
  have poly (P : ℂ[X]) : MeromorphicAt (fun z => P.eval (u ((chartAt ℂ p).symm z)))
      (chartAt ℂ p p) := by
    induction P using Polynomial.induction_on' with
    | add P Q h1 h2 => simpa only [eval_add] using MeromorphicAt.fun_add h1 h2
    | monomial n a =>
      simpa only [eval_monomial] using (MeromorphicAt.const a _).fun_mul ((hu p).fun_pow n)
  exact (poly r.num).div (poly r.denom)

include ht in
lemma good (r : RatFunc ℂ) : ∀ᶠ x in cofinite, r.denom.eval (u x) ≠ 0 := by
  filter_upwards [ht.eventually (r.denom.roots.toFinset.eventually_cofinite_notMem)] with x hx
  exact fun he => hx (Multiset.mem_toFinset.mpr ((mem_roots (RatFunc.denom_ne_zero r)).mpr he))

def pull (ht : Tendsto u cofinite cofinite) : RatFunc ℂ →+* M X where
  toFun r := mk _ (meroValue u hu r)
  map_one' := Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun x => RatFunc.eval_one _ _))
  map_zero' := Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun x => RatFunc.eval_zero _ _))
  map_mul' r s := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [good u ht r, good u ht s] with x hr hs
    exact RatFunc.eval_mul _ _ hr hs
  map_add' r s := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [good u ht r, good u ht s] with x hr hs
    exact RatFunc.eval_add _ _ hr hs
end
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Shared
