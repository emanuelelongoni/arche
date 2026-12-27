import Mathlib
import Arche.Lessons.RiemannSurfaces.Functions

noncomputable section
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Separate
open Arche.Lessons.RiemannSurfaces.Shared Arche.Lessons.RiemannSurfaces.Functions
open Set Filter
open scoped Topology Manifold ContDiff

/-- Off the value c the fractional linear map z ↦ 1/(z-c) is finite, including at infinity. -/
def shift (c : ℂ) (x : OnePoint ℂ) : ℂ := x.elim 0 fun z => (z-c)⁻¹

theorem distinguish {x y : OnePoint ℂ} {c : ℂ} (hx : x ≠ c) (hy : y ≠ c)
    (eq : shift c x = shift c y) : x = y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp [shift] at * <;> grind [sub_eq_zero]

lemma patch {x : OnePoint ℂ} {c : ℂ} (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    shift c x = infChart x / (1 - c * infChart x) := by
  induction x using OnePoint.rec with
  | infty => simp [shift]
  | coe z =>
    have hz : z ≠ 0 := fun e => hx (by rw [e])
    rw [infChart_coe hz]
    change (z - c)⁻¹ = _
    rw [show 1 - c * z⁻¹ = (z-c) / z by rw [sub_div,div_self hz,div_eq_mul_inv], div_div_eq_mul_div,
      inv_mul_cancel₀ hz,one_div]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {f : X → OnePoint ℂ} {p : X} {c : ℂ}

lemma regular (hf : HoloAt f p) (h : f p ≠ c) : HoloAt (shift c ∘ f) p := by
  by_cases hp : f p = OnePoint.infty
  · have hu : HoloAt (infChart ∘ f) p :=
      ContMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas infChart_mem (by simp [hp])) hf
    have h₀ : f p ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hp]
    have hv : HoloAt (fun x => infChart (f x) / (1 - c * infChart (f x))) p :=
      hu.div₀ (contMDiffAt_const.sub (contMDiffAt_const.mul hu)) (by simp [hp])
    apply hv.congr_of_eventuallyEq
    filter_upwards [hf.continuousAt (isOpen_compl_singleton.mem_nhds h₀)] with x hx
    exact patch hx
  · have hz := zeroPart hf hp
    have hc : toC (f p) - c ≠ 0 := sub_ne_zero.mpr fun e => h (by rw [← e,coe_toC hp])
    have hv : HoloAt (fun x => (toC (f x) - c)⁻¹) p :=
      (hz.sub contMDiffAt_const).inv₀ hc
    apply hv.congr_of_eventuallyEq
    filter_upwards [hf.continuousAt (isOpen_compl_singleton.mem_nhds hp)] with x hx
    simp only [Function.comp_apply]
    rw [← coe_toC hx]
    rfl

lemma mero (hf : Holo f) (c : ℂ) : Mero (shift c ∘ f) := by
  intro p
  by_cases hp : f p = OnePoint.infty
  · have hv := regular (hf p) (show f p ≠ c by simp [hp])
    exact (HoloAt.analytic hv (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas _)
      (mem_chart_source ℂ _) (mem_chart_source ℂ _)).meromorphicAt
  · have hm : MeroAt (fun x => (toC (f x) - c)⁻¹) p :=
      ((mero_toC hf p).sub (analyticAt_const (v := c)).meromorphicAt).inv
    apply hm.congr
    filter_upwards [(hf p).continuousAt.continuousWithinAt
      (isOpen_compl_singleton.mem_nhds hp)] with x hx
    simp only [Function.comp_apply]
    rw [← coe_toC hx]
    rfl


abbrev Pairs (I : Type*) := {a : I × I // a.1 ≠ a.2}

lemma coefficients {I : Type*} [Fintype I] [DecidableEq I] (v : Pairs I → I → ℂ)
    (hv : ∀ a, v a a.val.1 ≠ v a a.val.2) :
    ∃ l : Pairs I → ℂ, Function.Injective (fun i => ∑ a, l a * v a i) := by
  let L : I → (Pairs I → ℂ) →ₗ[ℂ] ℂ := fun i =>
    { toFun := fun l => ∑ a, l a * v a i
      map_add' := by intros;simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intros;simp [Finset.mul_sum,mul_assoc] }
  let bad : Pairs I → Subspace ℂ (Pairs I → ℂ) :=
    fun a => LinearMap.ker (L a.val.1 - L a.val.2)
  have ex : (⋃ a, (bad a : Set (Pairs I → ℂ))) ≠ univ := by
    intro cover
    obtain ⟨a,ha⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := bad) cover
    have h : (fun i => if i = a then (1 : ℂ) else 0) ∈ bad a := by rw [ha];trivial
    simp [bad,LinearMap.mem_ker,sub_eq_zero,L,ite_mul] at h
    exact hv a h
  obtain ⟨l,hl⟩ := show ∃ x, x ∉ (⋃ a, (bad a : Set (Pairs I → ℂ))) from by
    by_contra! h
    exact ex (Set.eq_univ_of_forall h)
  refine ⟨l,fun {i j} eq => ?_⟩
  by_contra h
  apply hl
  apply Set.mem_iUnion.mpr
  refine ⟨⟨(i,j),h⟩,LinearMap.mem_ker.mpr ?_⟩
  rw [LinearMap.sub_apply]
  exact sub_eq_zero.mpr eq

theorem certificate {I : Type*} [Fintype I] (u : I → X) (hu : Function.Injective u)
    (sep : ∀ x y : X, x ≠ y → ∃ f : X → OnePoint ℂ, Holo f ∧ f x ≠ f y) :
    ∃ g : X → ℂ, Mero g ∧ (∀ i, HoloAt g (u i)) ∧ Function.Injective (g ∘ u) := by
  classical
  choose G hg hd using fun a : Pairs I =>
    sep (u a.val.1) (u a.val.2) (hu.ne a.property)
  obtain ⟨c,hc⟩ := (Set.finite_range (fun p : Pairs I × I => toC (G p.1 (u p.2)))).exists_notMem
  have avoid (a : Pairs I) (i : I) : G a (u i) ≠ c := by
    intro e
    exact hc ⟨(a,i),by simp [e]⟩
  let z := fun a => shift c ∘ G a
  obtain ⟨l,hl⟩ := coefficients (fun a i => z a (u i)) (fun a eq =>
    hd a (distinguish (avoid a _) (avoid a _) eq))
  refine ⟨fun x => ∑ a, l a * z a x,?_,?_,hl⟩
  · intro x
    have hm : ∀ a ∈ Finset.univ, MeromorphicAt (fun y => l a * z a ((chartAt ℂ x).symm y))
        (chartAt ℂ x x) := fun a _ =>
      analyticAt_const.meromorphicAt.mul (mero (hg a) c x)
    exact MeromorphicAt.fun_sum hm
  · intro i
    apply ContMDiffAt.sum
    intro a _
    exact contMDiffAt_const.mul (regular (hg a (u i)) (avoid a i))

end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Separate
