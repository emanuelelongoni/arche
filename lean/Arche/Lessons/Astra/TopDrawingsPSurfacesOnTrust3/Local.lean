import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Zeros
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Local
noncomputable section
open Zeros Shared Set Filter Topology
open scoped ContDiff

abbrev Plane := ℝ × ℝ

def regularIn {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M Plane)
    (s : Set M) := s ⊆ e.source ∧ RegularArc (e '' s)

/-- An embedded arc would give an injective continuous image of [0,1].
This obstruction applies even without any regularity of such an arc. -/
def HasArc {M : Type*} [TopologicalSpace M] (s : Set M) : Prop :=
  ∃ γ : unitInterval → M, Continuous γ ∧ Function.Injective γ ∧ range γ ⊆ s

theorem noArc {M : Type*} [TopologicalSpace M] {s : Set M} (hs : IsTotallyDisconnected s) :
    ¬ HasArc s := by
  rintro ⟨γ,hc,hi,sub⟩
  have hh := hs _ sub (isPreconnected_range hc)
  exact zero_ne_one (hi (hh (mem_range_self 0) (mem_range_self 1)))

lemma rescale {s : Set Plane} (h : RegularArc s) (p : Plane) {r : ℝ} (hr : 0 < r) :
    RegularArc ((fun x => p + r • x) '' s) := by
  obtain ⟨γ,hg,inj,d,rfl⟩ := h
  refine ⟨fun t => p + r • γ t, by fun_prop, ?_,?_,(image_image (fun x : Plane => p + r • x) γ (Icc (0:ℝ) 1)).symm⟩
  · intro x y he
    exact inj (smul_right_injective _ hr.ne' (add_left_cancel he))
  · intro t
    have hd := ((((hg.differentiable (by simp)) t).hasDerivAt).const_smul r).const_add p
    change deriv (fun t => p + (r • γ) t) t ≠ 0
    rw [hd.deriv]
    exact smul_ne_zero hr.ne' (d t)

lemma compactArc {s : Set Plane} (h : RegularArc s) : IsCompact s := by
  obtain ⟨γ,hg,_,_,rfl⟩ := h
  exact isCompact_Icc.image hg.continuous

theorem inChart {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (p : M) {s t : Set Plane} (hs : RegularArc s) (ht : RegularArc t)
    (hi : (s ∩ t).Infinite) (hc : (s ∩ t).Countable) :
    ∃ a b : Set M, regularIn (chartAt Plane p) a ∧ regularIn (chartAt Plane p) b ∧
      (a ∩ b).Infinite ∧ IsTotallyDisconnected (a ∩ b) := by
  let e := chartAt Plane p
  let f (r : ℝ) (x : Plane) := e p + r • x
  have op : IsOpen {z : ℝ × Plane | f z.1 z.2 ∈ e.target} :=
    e.open_target.preimage (show Continuous (fun z : ℝ × Plane => f z.1 z.2) by unfold f; fun_prop)
  have sub : ({0} : Set ℝ) ×ˢ (s ∪ t) ⊆ {z : ℝ × Plane | f z.1 z.2 ∈ e.target} := by
    rintro ⟨r,x⟩ ⟨hr,_⟩
    change r = 0 at hr
    simpa [f,hr] using e.map_source (mem_chart_source Plane p)
  obtain ⟨u,v,hu,_,h0,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton
    ((compactArc hs).union (compactArc ht)) op sub
  obtain ⟨r,hr,hr0⟩ := ((eventually_mem_set.mpr (hu.mem_nhds (h0 (mem_singleton _)))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
  have pos : 0 < r := hr0
  have hm : MapsTo (f r) (s ∪ t) e.target := fun x hx =>
    hsub (show (r,x) ∈ u ×ˢ v from ⟨hr,hv hx⟩)
  let g := e.symm ∘ f r
  have inj : InjOn g (s ∪ t) := fun x hx y hy eq =>
    smul_right_injective _ pos.ne' (add_left_cancel (e.symm.injOn (hm hx) (hm hy) eq))
  have reg (w) (hw : w ⊆ s ∪ t) (h : RegularArc w) : regularIn e (g '' w) := by
    refine ⟨image_subset_iff.mpr (fun x hx => e.map_target (hm (hw hx))),?_⟩
    rw [image_image,show (fun x => e (g x)) '' w = f r '' w from
      image_congr (fun x hx => e.right_inv (hm (hw hx)))]
    exact rescale h _ pos
  refine ⟨_,_,reg _ subset_union_left hs,reg _ subset_union_right ht,?_⟩
  rw [← inj.image_inter subset_union_left subset_union_right]
  refine ⟨hi.image (inj.mono (inter_subset_left.trans subset_union_left)),?_⟩
  have sub : g '' (s ∩ t) ⊆ e.source :=
    (image_mono inter_subset_left).trans (reg s subset_union_left hs).1
  intro u hu hconn
  have hc' := (((hc.image g).mono hu).image e).isTotallyDisconnected
  have small := hc' _ Subset.rfl (hconn.image e (e.continuousOn.mono (hu.trans sub)))
  intro x hx y hy
  exact e.injOn (sub (hu hx)) (sub (hu hy)) (small (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Local
