import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripNet

/-! The disc parametrization and the finite partition of its boundary circle. Degenerate sides have no intervals. Every point on such a side is already on an adjacent graph. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Boundary

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves RadialCells Shared MatchEdges SheetDisc RimCuts StripNet Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


lemma full (s : Band) {j : Fin 4} (D : s.Division j) (lt : s.lo j < s.hi j)
    {t} (ht : t ∈ Icc (s.lo j) (s.hi j)) :
    ∃ i : Fin D.n, t ∈ Icc (D.cut i.val) (D.cut (i.val+1)) := by
  let L (i : Fin D.n) := Icc (D.cut i.val) (D.cut (i.val+1))
  have sub : Ioo (s.lo j) (s.hi j) ⊆ ⋃ i, L i := fun _ h => mem_iUnion.mpr (between _ D h)
  have hc : IsClosed (⋃ i, L i) := isClosed_iUnion_of_finite fun _ => isClosed_Icc
  exact mem_iUnion.mp (closure_minimal sub hc ((closure_Ioo lt.ne).symm.subset ht))

lemma position (s : Band) {z} (h : z ∈ s.rim) :
    ∃ j t, s.lo j < s.hi j ∧ t ∈ Icc (s.lo j) (s.hi j) ∧ s.pt j t = z := by
  obtain ⟨⟨⟨a,b⟩,⟨l,u⟩⟩,n⟩ := h
  rcases l.eq_or_lt with e|l'
  · exact ⟨0,z.re,s.ab,⟨a,b⟩,Complex.ext rfl e⟩
  rcases u.eq_or_lt with e|u'
  · refine ⟨2,-z.re,neg_lt_neg s.ab,⟨neg_le_neg b,neg_le_neg a⟩,Complex.ext (neg_neg _) ?_⟩
    change s.u (- - z.re) = z.im
    rw [neg_neg,e]
  rcases a.eq_or_lt with e|a'
  · refine ⟨3,-z.im,neg_lt_neg (show s.l s.a < s.u s.a by rw [e]; exact l'.trans u'),
      ⟨neg_le_neg (e.symm ▸ u),neg_le_neg (e.symm ▸ l)⟩,Complex.ext e (neg_neg _)⟩
  rcases b.eq_or_lt with e|b'
  · exact ⟨1,z.im,show s.l s.b < s.u s.b by rw [← e]; exact l'.trans u',
      ⟨show s.l s.b ≤ _ by rwa [← e],show _ ≤ s.u s.b by rwa [← e]⟩,Complex.ext e.symm rfl⟩
  exact (n ⟨⟨a',b'⟩,l',u'⟩).elim

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]

variable (T : Sheet M) (V : Set M) (C : T.s.Cuts)

lemma entire {x : M} (h : x ∈ border T.interior) :
    ∃ i, x ∈ T.edge (T.s.part C i) := by
  rw [bd] at h
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨j,t,lt,m,rfl⟩ := position _ hz
  obtain ⟨k,hk⟩ := full _ (C j) lt m
  exact ⟨⟨j,k⟩,t,hk,rfl⟩

lemma on_border (p : T.s.Segment) {t} (h : t ∈ p.dom) : T.trace p t ∈ border T.interior := by
  rw [bd]
  exact edge_sub T p ⟨_,h,rfl⟩

lemma read (p : T.s.Segment) {t} (h : t ∈ p.dom) :
    Band.param p.side (T.c (T.trace p t)) = t := by
  rw [Sheet.trace,comp_apply,right_inv _ (T.at_edge h),p.read]

lemma open_arc (p : T.s.Segment) (h : Clean T V p) :
    ∃ H : Ioo p.a p.b ≃ₜ (T.edge p \ V : Set M),
      ∀ t, (H t).val = T.trace p t.val := by
  let f : Ioo p.a p.b → (T.edge p \ V : Set M) :=
    fun t => ⟨_,⟨t,Ioo_subset_Icc_self t.2,rfl⟩,h.2.2 _ t.2⟩
  let g := Band.param p.side ∘ T.c
  have inv (x : (T.edge p \ V : Set M)) :
      g x.val ∈ Ioo p.a p.b ∧ T.trace p (g x.val) = x.val := by
    obtain ⟨t,ht,eq⟩ := unmarked T V h x.2.1 x.2.2
    have e : g x.val = t := by rw [← eq]; exact read T p (Ioo_subset_Icc_self ht)
    rwa [e,and_iff_right ht]
  have sub : T.edge p \ V ⊆ T.c.source := by
    rintro _ ⟨⟨t,ht,rfl⟩,_⟩
    exact mem_source _ (T.at_edge ht)
  let H : Ioo p.a p.b ≃ₜ (T.edge p \ V : Set M) := {
    toFun := f
    invFun := fun x => ⟨_,(inv x).1⟩
    left_inv := fun t => Subtype.ext (read T p (Ioo_subset_Icc_self t.2))
    right_inv := fun x => Subtype.ext (inv x).2
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
      ((edge_cont T p).mono Ioo_subset_Icc_self)).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
      ((Band.linear p.side).continuous.comp_continuousOn
        (T.c.contMDiffOn.continuousOn.mono sub))).subtype_mk _ }
  exact ⟨H,fun _ => rfl⟩


variable (e : Disc ℂ ≃ₜ closure T.interior)

def arc (p : T.s.Segment) (t : p.dom) : Disc ℂ :=
  e.symm ⟨_,(on_border T p t.2).1⟩

lemma goes (p : T.s.Segment) (t : p.dom) : (e (arc T e p t)).val = T.trace p t.val := by
  rw [arc,e.apply_symm_apply]

lemma disc_arcs (p : T.s.Segment) :
    Continuous (arc T e p) ∧ Injective (arc T e p) := by
  refine ⟨e.symm.continuous.comp ((continuousOn_iff_continuous_domRestrict.mp
    (edge_cont T p)).subtype_mk _),?_⟩
  intro t u h
  exact Subtype.ext (T.injective p t.2 u.2 ((goes T e p t).symm.trans
    ((congrArg (fun z => (e z).val) h).trans (goes T e p u))))

def Circle :=
  (∀ z, (e z).val ∈ T.interior ↔ ‖z.val‖ < 1) ∧
  (∀ z : Disc ℂ, ‖z.val‖ = 1 ↔ ∃ i, z ∈ range (arc T e (T.s.part C i))) ∧
  (∃ z : Disc ℂ, ‖z.val‖ = 1 ∧ (e z).val ∈ V) ∧
  Injective (fun i => T.edge (T.s.part C i)) ∧
  ∀ i, let p := T.s.part C i
       Continuous (arc T e p) ∧ Injective (arc T e p) ∧
       (e (arc T e p ⟨p.a,left_mem_Icc.mpr p.ab.le⟩)).val ∈ V ∧
       (e (arc T e p ⟨p.b,right_mem_Icc.mpr p.ab.le⟩)).val ∈ V ∧
       ∃ H : Ioo p.a p.b ≃ₜ (T.edge p \ V : Set M),
         ∀ t, (H t).val = (e (arc T e p ⟨t.val,Ioo_subset_Icc_self t.2⟩)).val

theorem circle (c : Divides T V C) :
    ∃ d : Disc ℂ ≃ₜ closure T.interior, Circle T V C d := by
  obtain ⟨d,h⟩ := SheetDisc.disc T
  have b (z : Disc ℂ) : ‖z.val‖ = 1 ↔ (d z).val ∈ border T.interior := by
    refine ⟨fun a => ⟨(d z).2,fun m => a.not_lt ((h z).mp m)⟩,
      fun m => le_antisymm (mem_closedBall_zero_iff.mp z.2)
        (le_of_not_gt fun a => m.2 ((h z).mpr a))⟩
  have fullcircle (z : Disc ℂ) : ‖z.val‖ = 1 ↔ ∃ i, z ∈ range (arc T d (T.s.part C i)) := by
    rw [b]
    constructor
    · intro a
      obtain ⟨i,t,ht,eq⟩ := entire T C a
      exact ⟨i,⟨t,ht⟩,d.injective (Subtype.ext ((goes _ _ _ _).trans eq))⟩
    · rintro ⟨i,t,rfl⟩
      rw [goes]
      exact on_border T _ t.2
  refine ⟨d,h,fullcircle,?_,once T V c,fun i => ?_⟩
  · have m : (1:ℂ) ∈ Disc ℂ := mem_closedBall_zero_iff.mpr norm_one.le
    obtain ⟨i,_⟩ := (fullcircle ⟨1,m⟩).mp norm_one
    let p := T.s.part C i
    let t : p.dom := ⟨p.a,left_mem_Icc.mpr p.ab.le⟩
    exact ⟨arc T d p t,(fullcircle _).mpr ⟨i,t,rfl⟩,by rw [goes]; exact (c i).1⟩
  · let p := T.s.part C i
    obtain ⟨H,k⟩ := open_arc T V p (c i)
    exact ⟨(disc_arcs T d p).1,(disc_arcs T d p).2,by rw [goes]; exact (c i).1,
      by rw [goes]; exact (c i).2.1,H,fun t => (k t).trans (goes T d p ⟨t.val,Ioo_subset_Icc_self t.2⟩).symm⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Boundary
