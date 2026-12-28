import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Windows
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Subarcs

/-! Project to the real axis. Between consecutive critical parameters Rolle's theorem gives injectivity. This also proves finiteness of the fibres, including those over exceptional coordinates. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.AxisCuts

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves Windows Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


lemma one_pass {a b : ℝ} {x : ℝ → ℝ} (c : ContinuousOn x (Icc a b))
    (nz : ∀ t ∈ Ioo a b, deriv x t ≠ 0) : InjOn x (Icc a b) := by
  have n {u v} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (lt : u < v) (e : x u = x v) : False := by
    obtain ⟨t,h,z⟩ := exists_deriv_eq_zero lt (c.mono (Icc_subset_Icc hu.1 hv.2)) e
    exact nz t (Ioo_subset_Ioo hu.1 hv.2 h) z
  intro u hu v hv e
  exact le_antisymm (le_of_not_gt (fun h => n hv hu h e.symm)) (le_of_not_gt (fun h => n hu hv h e))

structure Axis where
  x : ℝ → ℝ
  smooth : ∀ t ∈ J, ContDiffAt ℝ ∞ x t
  crit : {t ∈ J | deriv x t = 0}.Finite

namespace Axis
variable (A : Axis)
def exceptional := {t ∈ J | deriv A.x t = 0} ∪ {0,1}
lemma finite : A.exceptional.Finite := A.crit.union ((finite_singleton _).insert _)
lemma zero : (0:ℝ) ∈ A.exceptional := .inr (.inl rfl)
lemma one : (1:ℝ) ∈ A.exceptional := .inr (.inr rfl)
lemma sub : A.exceptional ⊆ J := by
  rintro t (h|rfl|rfl)
  · exact h.1
  · exact left_mem_Icc.mpr zero_le_one
  · exact right_mem_Icc.mpr zero_le_one
lemma cont : ContinuousOn A.x J := fun _ h => (A.smooth _ h).continuousAt.continuousWithinAt

def ticks (X : Set ℝ) := J ∩ A.x ⁻¹' X
lemma finite_ticks {X : Set ℝ} (f : X.Finite) : (A.ticks X).Finite := by
  have := Window.finite A.finite
  let L (w : Window A.exceptional) := Icc w.a w.b ∩ A.x ⁻¹' X
  have small (w) : (L w).Finite := by
    have d : Icc w.a w.b ⊆ J := Icc_subset_Icc (A.sub w.left).1 (A.sub w.right).2
    have inj := one_pass (A.cont.mono d) (fun t ht e =>
      w.clear t ht (.inl ⟨d (Ioo_subset_Icc_self ht),e⟩))
    exact (f.subset (show A.x '' L w ⊆ X by rintro _ ⟨t,h,rfl⟩; exact h.2)).of_finite_image
      (inj.mono inter_subset_left)
  apply (Set.finite_iUnion small).subset
  rintro t ⟨ht,h⟩
  obtain ⟨w,m,_⟩ := Window.find A.finite A.zero A.one zero_lt_one ht
  exact mem_iUnion.mpr ⟨w,m,h⟩

variable {X : Set ℝ}
abbrev Part (X) := Window (A.ticks X)
lemma parts (f : X.Finite) : Finite (A.Part X) := Window.finite (A.finite_ticks f)
variable (h : A.x '' A.exceptional ⊆ X) (w : A.Part X)

lemma domain : Icc w.a w.b ⊆ J := Icc_subset_Icc w.left.1.1 w.right.1.2

include h in
lemma nz (t) (ht : t ∈ Ioo w.a w.b) : deriv A.x t ≠ 0 := by
  have m := A.domain w (Ioo_subset_Icc_self ht)
  exact fun e => w.clear _ ht ⟨m,h (mem_image_of_mem _ (.inl ⟨m,e⟩))⟩
include h in
lemma inj : InjOn A.x (Icc w.a w.b) := one_pass (A.cont.mono (A.domain w)) (A.nz h w)
include h in
lemma map : ∃ v : Window X, A.x '' Icc w.a w.b = Icc v.a v.b ∧
    A.x '' Ioo w.a w.b = Ioo v.a v.b := by
  have c := A.cont.mono (A.domain w)
  have no : ∀ x ∈ A.x '' Ioo w.a w.b, x ∉ X := by
    rintro _ ⟨t,ht,rfl⟩ m
    exact w.clear _ ht ⟨A.domain w (Ioo_subset_Icc_self ht),m⟩
  have l := left_mem_Icc.mpr w.ab.le
  have r := right_mem_Icc.mpr w.ab.le
  rcases c.strictMonoOn_of_injOn_Icc' w.ab.le (A.inj h w) with m|m
  · have a := c.image_Ioo_of_strictMonoOn w.ab.le m
    rw [a] at no
    exact ⟨⟨_,_,w.left.2,w.right.2,m l r w.ab,no⟩,c.image_Icc_of_monotoneOn w.ab.le m.monotoneOn,a⟩
  · have a := c.image_Ioo_of_strictAntiOn w.ab.le m
    rw [a] at no
    exact ⟨⟨_,_,w.right.2,w.left.2,m l r w.ab,no⟩,c.image_Icc_of_antitoneOn w.ab.le m.antitoneOn,a⟩

def inv := invFunOn A.x (Icc w.a w.b)
variable {v : Window X}
  (a : A.x '' Icc w.a w.b = Icc v.a v.b)
  (b : A.x '' Ioo w.a w.b = Ioo v.a v.b)

include a in
lemma value : MapsTo (A.inv w) (Icc v.a v.b) (Icc w.a w.b) ∧
    RightInvOn (A.inv w) A.x (Icc v.a v.b) := by
  have r : SurjOn A.x (Icc w.a w.b) (Icc v.a v.b) := a.symm.subset
  exact ⟨r.mapsTo_invFunOn,r.rightInvOn_invFunOn⟩

include h in
lemma left : LeftInvOn (A.inv w) A.x (Icc w.a w.b) :=
  (A.inj h w).leftInvOn_invFunOn

include a h in
lemma cinv : ContinuousOn (A.inv w) (Icc v.a v.b) := by
  rw [← a]
  obtain ⟨e,he⟩ := Subarcs.parametrize isCompact_Icc (A.cont.mono (A.domain w)) (A.inj h w)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (continuous_subtypeVal.comp e.symm.continuous).congr
  intro t
  symm
  change A.inv w t.val = (e.symm t).val
  have k := he (e.symm t)
  rw [e.apply_symm_apply] at k
  rw [k]
  exact A.left h w (e.symm t).2

include h b in
lemma inner : MapsTo (A.inv w) (Ioo v.a v.b) (Ioo w.a w.b) := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := b.symm.subset hx
  rw [A.left h w (Ioo_subset_Icc_self ht)]
  exact ht

include h a b in
lemma smooth_inv {x} (hx : x ∈ Ioo v.a v.b) : ContDiffAt ℝ ∞ (A.inv w) x := by
  let E : OpenPartialHomeomorph ℝ ℝ := {
    toFun := A.x
    invFun := A.inv w
    source := Ioo w.a w.b
    target := Ioo v.a v.b
    map_source' := mapsTo_iff_image_subset.mpr b.subset
    map_target' := A.inner h w b
    left_inv' := (A.left h w).mono Ioo_subset_Icc_self
    right_inv' := (A.value w a).2.mono Ioo_subset_Icc_self
    continuousOn_toFun := A.cont.mono (Ioo_subset_Icc_self.trans (A.domain w))
    continuousOn_invFun := (A.cinv h w a).mono Ioo_subset_Icc_self
    open_source := isOpen_Ioo
    open_target := isOpen_Ioo }
  have m := A.inner h w b hx
  have c := A.smooth _ (A.domain w (Ioo_subset_Icc_self m))
  exact E.contDiffAt_symm_deriv (A.nz h w _ m) hx (c.differentiableAt (by simp)).hasDerivAt c

include h in
lemma find (fin : X.Finite) {t} (ht : t ∈ J) :
    ∃ i : A.Part X, t ∈ Icc i.a i.b := by
  obtain ⟨i,hi,_⟩ := Window.find (A.finite_ticks fin)
    (show (0:ℝ) ∈ A.ticks X from ⟨left_mem_Icc.mpr zero_le_one,h (mem_image_of_mem _ A.zero)⟩)
    (show (1:ℝ) ∈ A.ticks X from ⟨right_mem_Icc.mpr zero_le_one,h (mem_image_of_mem _ A.one)⟩)
    zero_lt_one ht
  exact ⟨i,hi⟩
end Axis

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.AxisCuts
