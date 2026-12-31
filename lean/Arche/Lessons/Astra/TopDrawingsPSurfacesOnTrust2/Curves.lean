import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Arcs
import Mathlib

/-! Smooth arcs, with their parameters, subarcs and ends. This is equivalent to the definition in Arcs using an open parameter domain. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Curves

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open TopologicalSpace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev J := Icc (0:ℝ) 1
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]

def Regular (f : ℝ → M) (t : ℝ) :=
  ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ f t ∧ Injective (mfderiv 𝓘(ℝ) (𝓡 2) f t)

/-- All derivatives and regularity are required in a neighbourhood of
the closed parameter interval. Injectivity is only required on it. -/
structure Curve (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] where
  a : ℝ
  b : ℝ
  ab : a < b
  f : ℝ → M
  smooth : ∀ t ∈ Icc a b, ∀ᶠ u in 𝓝 t, Regular f u
  inj : InjOn f (Icc a b)

namespace Curve
variable (p : Curve M)

def dom := Icc p.a p.b
def trace := p.f '' p.dom
def core := p.f '' Ioo p.a p.b
def ends : Set M := {p.f p.a,p.f p.b}
lemma left : p.a ∈ p.dom := left_mem_Icc.mpr p.ab.le
lemma right : p.b ∈ p.dom := right_mem_Icc.mpr p.ab.le
lemma reg {t} (ht : t ∈ p.dom) : Regular p.f t := (p.smooth _ ht).self_of_nhds
lemma continuous : ContinuousOn p.f p.dom := fun _ h =>
  (p.reg h).1.continuousAt.continuousWithinAt
lemma compact : IsCompact p.trace := isCompact_Icc.image_of_continuousOn p.continuous
lemma ne : p.f p.a ≠ p.f p.b := fun e => p.ab.ne (p.inj p.left p.right e)
lemma subset : p.core ⊆ p.trace := image_mono Ioo_subset_Icc_self

lemma image {t : ℝ} (ht : t ∈ p.dom) : p.f t ∈ p.trace := mem_image_of_mem _ ht
lemma end_mem : p.ends ⊆ p.trace := by
  rintro _ (rfl|rfl)
  · exact p.image p.left
  · exact p.image p.right

lemma end_iff {t : ℝ} (ht : t ∈ p.dom) : p.f t ∈ p.ends ↔ t = p.a ∨ t = p.b := by
  simp only [ends,mem_insert_iff,mem_singleton_iff]
  exact ⟨Or.imp (p.inj ht p.left) (p.inj ht p.right),Or.imp (congrArg p.f) (congrArg p.f)⟩

lemma core_iff {t : ℝ} (ht : t ∈ p.dom) : p.f t ∈ p.core ↔ t ∈ Ioo p.a p.b :=
  ⟨fun ⟨_,h,e⟩ => p.inj (Ioo_subset_Icc_self h) ht e ▸ h,fun h => ⟨_,h,rfl⟩⟩

lemma core_eq : p.core = p.trace \ p.ends := by
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨p.image (Ioo_subset_Icc_self ht),fun e =>
      ((p.end_iff (Ioo_subset_Icc_self ht)).mp e).elim ht.1.ne' ht.2.ne⟩
  · rintro _ ⟨⟨t,ht,rfl⟩,e⟩
    rw [p.core_iff ht]
    exact ⟨lt_of_le_of_ne ht.1 (fun h => e ((p.end_iff ht).mpr (.inl h.symm))),
      lt_of_le_of_ne ht.2 (fun h => e ((p.end_iff ht).mpr (.inr h)))⟩

lemma closed [T2Space M] : closure p.core = p.trace := by
  refine Subset.antisymm (closure_minimal p.subset p.compact.isClosed) ?_
  rintro _ ⟨t,ht,rfl⟩
  have m : t ∈ closure (Ioo p.a p.b) := by rwa [closure_Ioo p.ab.ne]
  exact mem_closure_image (p.reg ht).1.continuousAt m

def cut {x y : ℝ} (lt : x < y) (sub : Icc x y ⊆ p.dom) : Curve M :=
  ⟨x,y,lt,p.f,fun _ h => p.smooth _ (sub h),p.inj.mono sub⟩

def affine (t : ℝ) := p.a + (p.b-p.a) * t
def unit := p.f ∘ p.affine

lemma bij : BijOn p.affine J p.dom := by
  have pos := sub_pos.mpr p.ab
  refine ⟨fun t ht => ⟨?_,?_⟩,?_,?_⟩
  · unfold affine; nlinarith [ht.1]
  · unfold affine; nlinarith [ht.2]
  · intro x _ y _ e
    exact mul_left_cancel₀ pos.ne' (add_left_cancel e)
  · intro t ht
    refine ⟨(t-p.a)/(p.b-p.a),⟨div_nonneg (sub_nonneg.mpr ht.1) pos.le,
      (div_le_one pos).mpr (by linarith [ht.2])⟩,?_⟩
    rw [affine,mul_div_cancel₀ _ pos.ne',add_sub_cancel]

lemma unit_image : p.unit '' J = p.trace := by
  rw [unit,image_comp,p.bij.image_eq]; rfl

lemma unit_inj : InjOn p.unit J := p.inj.comp p.bij.injOn p.bij.mapsTo
lemma unit_cont : ContinuousOn p.unit J :=
  p.continuous.comp (by unfold affine; fun_prop) p.bij.mapsTo

lemma unit_reg {x} (hx : Regular p.f (p.affine x)) : Regular p.unit x := by
  have d : HasDerivAt p.affine (p.b-p.a) x := by
    simpa only [affine,mul_one] using! ((hasDerivAt_id' x).const_mul (p.b-p.a)).const_add p.a
  have c : ContDiff ℝ ∞ p.affine := by unfold affine; fun_prop
  refine ⟨hx.1.comp x (c.contMDiff x),?_⟩
  rw [unit,mfderiv_comp x (hx.1.mdifferentiableAt (by simp))
    ((c.contMDiff x).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,d.hasFDerivAt.fderiv]
  exact hx.2.comp (show Injective (fun t : ℝ => t • (p.b-p.a)) from
    fun _ _ e => mul_right_cancel₀ (sub_pos.mpr p.ab).ne' e)

lemma smooth_unit {t} (ht : t ∈ J) : ∀ᶠ u in 𝓝 t, Regular p.unit u := by
  have c : Continuous p.affine := by unfold affine; fun_prop
  exact (c.continuousAt.eventually (p.smooth _ (p.bij.mapsTo ht))).mono fun _ e =>
    p.unit_reg e
end Curve

lemma to_arc (p : Curve M) : Arcs.Arc (𝓡 2) p.trace := by
  let U : Opens ℝ := ⟨interior {x | Regular p.unit x},isOpen_interior⟩
  have inside : J ⊆ U := fun _ h => mem_interior_iff_mem_nhds.mpr (p.smooth_unit h)
  have atU : ∀ t : U, Regular p.unit t := fun t => interior_subset t.2
  refine ⟨U,p.unit ∘ Subtype.val,inside,fun t =>
    contMDiffAt_subtype_iff.mpr (atU t).1,?_,?_,?_⟩
  · intro t
    rw [mfderiv_comp t ((atU t).1.mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (I := 𝓘(ℝ)) (n := ∞) t).mdifferentiableAt (by simp))]
    exact (atU t).2.comp (TauCeti.bijective_mfderiv_subtype_val (I := 𝓘(ℝ)) t).1
  · exact p.unit_inj.comp Subtype.val_injective.injOn fun _ h => h
  · rw [← p.unit_image,image_comp]
    congr 1
    ext t
    exact ⟨fun ht => ⟨⟨t,inside ht⟩,ht,rfl⟩,by rintro ⟨x,h,rfl⟩; exact h⟩

lemma of_arc {A : Set M} (h : Arcs.Arc (𝓡 2) A) : ∃ p : Curve M, p.trace = A := by
  obtain ⟨U,f,sub,c,df,inj,rfl⟩ := h
  let g : ℝ → M := fun t => if h : t ∈ U then f ⟨t,h⟩ else f ⟨0,sub (left_mem_Icc.mpr zero_le_one)⟩
  have eq : g ∘ (Subtype.val : U → ℝ) = f := by
    funext x; exact dite_eq_left x.2
  have reg (x : U) : Regular g x := by
    have d : ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ g x := by
      apply (contMDiffAt_subtype_iff (x := x)).mp
      change ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ (g ∘ (Subtype.val : U → ℝ)) x
      rw [eq]; exact c x
    have a := df x
    rw [← eq,mfderiv_comp x (d.mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (I := 𝓘(ℝ)) (n := ∞) x).mdifferentiableAt (by simp))] at a
    refine ⟨d,fun u v h => ?_⟩
    have onto := (TauCeti.bijective_mfderiv_subtype_val (I := 𝓘(ℝ)) x).2
    obtain ⟨s,rfl⟩ := onto u
    obtain ⟨t,rfl⟩ := onto v
    exact congrArg _ (a h)
  have su : ∀ t ∈ J, ∀ᶠ u in 𝓝 t, Regular g u := by
    intro t ht
    filter_upwards [U.isOpen.mem_nhds (sub ht)] with u uh using reg ⟨u,uh⟩
  have gi : InjOn g J := by
    intro x hx y hy e
    have eq' (t : U) : g t = f t := congrFun eq t
    exact congrArg Subtype.val (inj (show (⟨x,sub hx⟩ : U) ∈ Subtype.val ⁻¹' J from hx)
      (show (⟨y,sub hy⟩ : U) ∈ Subtype.val ⁻¹' J from hy)
      ((eq' ⟨x,sub hx⟩).symm.trans (e.trans (eq' ⟨y,sub hy⟩))))
  refine ⟨⟨0,1,zero_lt_one,g,su,gi⟩,?_⟩
  change g '' J = _
  rw [← eq,image_comp]
  congr 1
  ext t
  exact ⟨fun ht => ⟨⟨t,sub ht⟩,ht,rfl⟩,by rintro ⟨x,h,rfl⟩; exact h⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Curves
