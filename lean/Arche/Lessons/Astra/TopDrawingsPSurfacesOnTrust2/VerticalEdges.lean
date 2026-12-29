import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripNet

/-! A noncollapsed vertical side is a smooth arc. Inside one chart a vertical edge is determined by one of its nonvertex points, even when the adjacent faces traverse it in opposite directions. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.VerticalEdges

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves MatchEdges Shared Windows RimCuts SheetDisc StripNet ChartMetric Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]

lemma lift (c : SurfaceChart M) {f : ℝ → ℂ} {t : ℝ} (m : f t ∈ c.target)
    (h : ContDiffAt ℝ ∞ f t) (df : Injective (fderiv ℝ f t)) :
    Regular (c.symm ∘ f) t := by
  have sm := c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds m)
  refine ⟨sm.comp t h.contMDiffAt,?_⟩
  rw [mfderiv_comp t (sm.mdifferentiableAt (by simp))
    (h.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  exact (eEquiv c m).injective.comp df

def vert {s : Band} (p : s.Segment) := p.side = 1 ∨ p.side = 3

lemma regular {s : Band} (p : s.Segment) (h : vert p) (t : ℝ) :
    ContDiffAt ℝ ∞ p.line t ∧ Injective (fderiv ℝ p.line t) := by
  have c : ContDiff ℝ ∞ p.line := by
    have coe : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
    change ContDiff ℝ ∞ (fun x => p.line x)
    rcases h with h | h <;> simp [Band.Segment.line,Band.pt,h,Complex.mk_eq_add_mul_I] <;> fun_prop
  have id : Band.param p.side ∘ p.line = _root_.id := funext p.read
  have eq := fderiv_comp t ((Band.linear p.side).differentiableAt (x := p.line t))
    (c.differentiable (by simp) t)
  rw [id,fderiv_id] at eq
  refine ⟨c.contDiffAt,fun u v h => ?_⟩
  have a := DFunLike.congr_fun eq u
  have b := DFunLike.congr_fun eq v
  rw [ContinuousLinearMap.comp_apply,h] at a
  exact a.trans b.symm

variable {T U : Sheet M} {p : T.s.Segment} {q : U.s.Segment} {V : Set M}

lemma smooth (h : vert p) (cl : Clean T V p) : SmoothEdge V (T.edge p) := by
  have c : ∀ t ∈ p.dom, ∀ᶠ u in 𝓝 t, Regular (T.trace p) u := by
    intro t ht
    filter_upwards [(regular p h t).1.continuousAt.eventually
      (T.c.open_target.eventually_mem (T.at_edge ht))] with u hu
      using lift T.c hu (regular p h u).1 (regular p h u).2
  let r : Curve M := ⟨p.a,p.b,p.ab,T.trace p,c,T.injective p⟩
  refine ⟨r,rfl,Subset.antisymm (fun x hx => ⟨r.end_mem hx,?_⟩) ?_⟩
  · rcases hx with rfl|rfl
    · exact cl.1
    · exact cl.2.1
  · rintro _ ⟨⟨t,ht,rfl⟩,hm⟩
    refine (r.end_iff ht).mpr (Classical.byContradiction fun e => ?_)
    exact cl.2.2 t ⟨lt_of_le_of_ne ht.1 (fun a => e (.inl a.symm)),
      lt_of_le_of_ne ht.2 (fun a => e (.inr a))⟩ hm

lemma coord (h : vert p) {x y} (hx : x ∈ T.edge p) (hy : y ∈ T.edge p) :
    (T.c x).re = (T.c y).re := by
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨u,hu,rfl⟩ := hy
  rw [Sheet.trace,comp_apply,comp_apply,right_inv T.c (T.at_edge ht),right_inv T.c (T.at_edge hu)]
  rcases h with a|a <;> simp [Band.Segment.line,Band.pt,a]

lemma interval {f : ℝ → M} {a b : ℝ} (ab : a < b) (c : ContinuousOn f (Icc a b))
    (inj : InjOn f (Icc a b)) (ha : f a ∈ V) (hb : f b ∈ V) (avoid : ∀ t ∈ Ioo a b, f t ∉ V)
    {k : M → ℝ} {S : Set M} (s : MapsTo f (Icc a b) S)
    (ck : ContinuousOn k S) (ik : InjOn k S) :
    ∃ w : Window (k '' (S ∩ V)), k '' (f '' Icc a b) = Icc w.a w.b := by
  let g := k ∘ f
  have cg : ContinuousOn g (Icc a b) := ck.comp c s
  have i : InjOn g (Icc a b) := ik.comp inj s
  have l := left_mem_Icc.mpr ab.le
  have r := right_mem_Icc.mpr ab.le
  have m : g a ∈ k '' (S ∩ V) := ⟨_,⟨s l,ha⟩,rfl⟩
  have n : g b ∈ k '' (S ∩ V) := ⟨_,⟨s r,hb⟩,rfl⟩
  have e : ∀ t ∈ g '' Ioo a b, t ∉ k '' (S ∩ V) := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,⟨hy,h⟩,eq⟩
    exact avoid x hx (ik hy (s (Ioo_subset_Icc_self hx)) eq ▸ h)
  rw [image_image]
  rcases cg.strictMonoOn_of_injOn_Icc' ab.le i with h|h
  · rw [cg.image_Ioo_of_strictMonoOn ab.le h] at e
    exact ⟨⟨_,_,m,n,h l r ab,e⟩,cg.image_Icc_of_monotoneOn ab.le h.monotoneOn⟩
  · rw [cg.image_Ioo_of_strictAntiOn ab.le h] at e
    exact ⟨⟨_,_,n,m,h l r ab,e⟩,cg.image_Icc_of_antitoneOn ab.le h.antitoneOn⟩

theorem unique (hp : vert p) (hq : vert q) (mp : Clean T V p) (mq : Clean U V q)
    (e : T.c = U.c) {x} (hx : x ∈ T.edge p) (hy : x ∈ U.edge q) (out : x ∉ V) :
    T.edge p = U.edge q := by
  let S := T.edge p ∪ U.edge q
  let k := fun z => (T.c z).im
  have source : S ⊆ T.c.source := union_subset (T.edge_source p) (e.symm ▸ U.edge_source q)
  have ck : ContinuousOn k S :=
    Complex.continuous_im.comp_continuousOn (T.c.contMDiffOn.continuousOn.mono source)
  have re {z} (h : z ∈ S) : (T.c z).re = (T.c x).re := by
    rcases h with a|a
    · exact coord hp a hx
    · rw [e]; exact coord hq a hy
  have ik : InjOn k S := fun _ h _ g eq =>
    T.c.injOn (source h) (source g) (Complex.ext ((re h).trans (re g).symm) eq)
  have a : T.edge p ⊆ S := subset_union_left
  have b : U.edge q ⊆ S := subset_union_right
  obtain ⟨l,hl⟩ := interval p.ab (edge_cont T p) (T.injective p) mp.1 mp.2.1 mp.2.2
    (mapsTo_iff_image_subset.mpr a) ck ik
  obtain ⟨r,hr⟩ := interval q.ab (edge_cont U q) (U.injective q) mq.1 mq.2.1 mq.2.2
    (mapsTo_iff_image_subset.mpr b) ck ik
  have un : k x ∉ k '' (S ∩ V) := by
    rintro ⟨u,⟨hs,hv⟩,ee⟩
    exact out (ik hs (a hx) ee ▸ hv)
  have le : k x ∈ Icc l.a l.b := hl.subset (mem_image_of_mem k hx)
  have lt : k x ∈ Ioo l.a l.b :=
    ⟨lt_of_le_of_ne le.1 (fun h => un (h ▸ l.left)),lt_of_le_of_ne le.2 (fun h => un (h.symm ▸ l.right))⟩
  have idn := Window.equal l r lt (hr.subset (mem_image_of_mem k hy))
  subst r
  ext y
  constructor
  · intro h
    obtain ⟨z,hz,g⟩ := hr.symm.subset (hl.subset (mem_image_of_mem k h))
    exact ik (b hz) (a h) g ▸ hz
  · intro h
    obtain ⟨z,hz,g⟩ := hl.symm.subset (hr.subset (mem_image_of_mem k h))
    exact ik (a hz) (b h) g ▸ hz

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.VerticalEdges
