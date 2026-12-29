import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Exchanges

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Paths
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Exchanges


variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {P : Solid W}

private theorem follow {I : Type*} {G : SimpleGraph I} {A : Type*} (p : A → Prop)
    (slot : I → A → Prop)
    (withinSlot : ∀ i x y, slot i x → slot i y → (p x ↔ p y))
    (crossing : ∀ i j, G.Adj i j → ∃ x y, slot i x ∧ slot j y ∧ (p x ↔ p y))
    {i j : I} (w : G.Walk i j) :
    ∀ x y, slot i x → slot j y → (p x ↔ p y) := by
  induction w with
  | nil => exact withinSlot _
  | cons h _ ih =>
    intro x y hx hy
    obtain ⟨u,v,hu,hv,e⟩ := crossing _ _ h
    exact (withinSlot _ _ _ hx hu).trans (e.trans (ih _ _ hv hy))

/-- The vertex graph of a polytope transports a predicate between flags,
provided it is constant at each vertex and can cross each edge. -/
theorem travel {Q : Set W} (h : IsPolytope Q) (pos : 0 < dim Q)
    (p : Flag P → Prop) (slot : ↥(Q.extremePoints ℝ) → Flag P → Prop)
    (withinSlot : ∀ i x y, slot i x → slot i y → (p x ↔ p y))
    (crossing : ∀ i j, (edgeGraph Q).Adj i j →
      ∃ x y, slot i x ∧ slot j y ∧ (p x ↔ p y))
    (x y : Flag P) (sx : ∃ i, slot i x) (sy : ∃ j, slot j y) : p x ↔ p y := by
  obtain ⟨i,hi⟩ := sx
  obtain ⟨j,hj⟩ := sy
  obtain ⟨w⟩ := Balinski.balinski h pos ∅ (by simp) ⟨i, by simp⟩ ⟨j, by simp⟩
  exact follow p (fun u => slot u.val) (fun u => withinSlot u.val)
    (fun u v huv => crossing u.val v.val huv) w x y hi hj

omit [FiniteDimensional ℝ W] in
theorem two_steps {p : Flag P → Prop} {a : Flip (Flag P)}
    (h : Holds a p) {x y : Flag P} (d : y = x ∨ y = a x) : p x ↔ p y := by
  rcases d with rfl|rfl
  · rfl
  · exact (h x).symm

theorem same_edge (x y : Flag P) (e : x.e = y.e) :
    key (a P) (c P) x = key (a P) (c P) y := by
  let z : Flag P := ⟨x.v, x.e, y.f, x.ve, e.symm ▸ y.ef⟩
  exact same.mpr fun _ ha hc => (two_steps hc (by_c x z rfl rfl)).trans
    (two_steps ha (by_a z y e.symm rfl))

theorem same_facet (x y : Flag P) (hf : x.f = y.f) :
    key (a P) (b P) x = key (a P) (b P) y := by
  apply same.mpr
  intro p ha hb
  let F := x.f
  let slot := fun (i : ↥(F.val.extremePoints ℝ)) (z : Flag P) =>
    z.f = F ∧ z.v.val = i.val
  have sx (z : Flag P) (hz : z.f = F) : ∃ i, slot i z := by
    have m : z.v.val ∈ F.val.extremePoints ℝ := by
      rw [face_vertices F.property.1]
      exact ⟨z.v.property, hz ▸ z.vf⟩
    exact ⟨⟨_,m⟩,hz,rfl⟩
  refine travel (face_polytope P.poly F.property.1)
    (by rw [F.property.2]; decide) p slot ?_ ?_ x y (sx _ rfl) (sx _ hf.symm)
  · intro i u v hu hv
    exact two_steps hb (by_b u v (Subtype.ext (hv.2.trans hu.2.symm)) (hv.1.trans hu.1.symm))
  · intro i j adj
    have ki := (face_vertices F.property.1).subset i.property
    have kj := (face_vertices F.property.1).subset j.property
    obtain ⟨fe,le⟩ := (face_iff P.poly F.property.1 _).mp adj.2
    let e : Edge P := ⟨segment ℝ i.val j.val, fe, dim_segment adj.1⟩
    let u : Flag P := ⟨⟨i.val,ki.1⟩,e,F,left_mem_segment ℝ _ _,le⟩
    let v : Flag P := ⟨⟨j.val,kj.1⟩,e,F,right_mem_segment ℝ _ _,le⟩
    exact ⟨u,v,⟨rfl,rfl⟩,⟨rfl,rfl⟩,two_steps ha (by_a u v rfl rfl)⟩
/-- Around a vertex the slots are the vertices of a plane section.
A step in that polygon lifts to two edges in a common facet. -/
theorem same_vertex (x y : Flag P) (hv : x.v = y.v) :
    key (b P) (c P) x = key (b P) (c P) y := by
  apply same.mpr
  intro p hb hc
  let v := x.v
  have pos : 0 < dim P.body := by rw [P.three]; decide
  obtain ⟨H, poly, _, dimQ, cut, liftF, reflect⟩ := figure P.poly v.property pos
  let Q := P.body ∩ H
  let I := ↥(Q.extremePoints ℝ)
  let slot := fun (i : I) (z : Flag P) => z.v = v ∧ z.e.val ∩ H = {i.val}
  have large (e : Edge P) : e.val ≠ {v.val} := by
    intro he
    have d := e.property.2
    rw [he, dim_singleton] at d
    contradiction
  have sx (z : Flag P) (hz : z.v = v) : ∃ i, slot i z := by
    obtain ⟨f,d⟩ := cut _ z.e.property.1 (hz ▸ z.ve) (large _)
    have one := z.e.property.2
    obtain ⟨i,hi,e⟩ := (face_dim_zero poly _).mp ⟨f,by omega⟩
    exact ⟨⟨i,hi⟩,hz,e⟩
  have get (i : I) {K} (hk : IsFace P.body K) (m : i.val ∈ K) :
      ∃ e : Edge P, v.val ∈ e.val ∧ e.val ⊆ K ∧ e.val ∩ H = {i.val} := by
    obtain ⟨E,he,ve,big,eq⟩ := liftF _ (singleton_face poly i.property)
    have d := (cut E he ve big).2
    rw [← eq, dim_singleton] at d
    exact ⟨⟨E,he,d.symm⟩,ve,reflect E K he ve big hk (by rwa [← eq, singleton_subset_iff]),
      eq.symm⟩
  refine travel poly (by have := P.three; omega) p slot ?_ ?_ x y (sx _ rfl) (sx _ hv.symm)
  · intro i u w hu hw
    have sub (z t : Flag P) (hz : slot i z) (ht : slot i t) : z.e.val ⊆ t.e.val :=
      reflect _ _ z.e.property.1 (hz.1 ▸ z.ve) (large _) t.e.property.1
        ((hz.2.trans ht.2.symm).subset.trans inter_subset_left)
    exact two_steps hc (by_c u w (hw.1.trans hu.1.symm)
      (Subtype.ext (Subset.antisymm (sub _ _ hw hu) (sub _ _ hu hw))))
  · intro i j adj
    obtain ⟨K,hk,m,big,eq⟩ := liftF _ adj.2
    have d := (cut K hk m big).2
    rw [← eq, dim_segment adj.1] at d
    let F : Facet P := ⟨K,hk,d.symm⟩
    have sub := eq.subset.trans inter_subset_left
    obtain ⟨e,ve,ek,ei⟩ := get i hk (sub (left_mem_segment ℝ _ _))
    obtain ⟨f,vf,fk,fj⟩ := get j hk (sub (right_mem_segment ℝ _ _))
    let u : Flag P := ⟨v,e,F,ve,ek⟩
    let w : Flag P := ⟨v,f,F,vf,fk⟩
    exact ⟨u,w,⟨rfl,ei⟩,⟨rfl,fj⟩,two_steps hb (by_b u w rfl rfl)⟩

theorem onto_v : Surjective (Flag.v (P := P)) := by
  intro v
  obtain ⟨H, poly, ne, _, cut, liftF, _⟩ := figure P.poly v.property (by rw [P.three]; decide)
  obtain ⟨i,hi,-⟩ := highest poly ne 0
  obtain ⟨E,he,m,big,eq⟩ := liftF _ (singleton_face poly hi)
  have d := (cut E he m big).2
  rw [← eq, dim_singleton] at d
  obtain ⟨x,hx,-⟩ := choose_ve v ⟨E,he,d.symm⟩ m
  exact ⟨x,hx⟩

instance (P : Solid W) : Nonempty (Flag P) := by
  obtain ⟨v,hv,-⟩ := two_vertices P.poly (by rw [P.three]; decide)
  obtain ⟨x,-⟩ := onto_v (P := P) ⟨v,hv⟩
  exact ⟨x⟩

def flags (P : Solid W) : Sheet (Flag P) where
  a := a P
  b := b P
  c := c P
  commute _ := rfl
  connected p ha hb hc x y := by
    refine travel P.poly (by rw [P.three]; decide) p (fun v z => z.v = v) ?_ ?_ x y
      ⟨x.v,rfl⟩ ⟨y.v,rfl⟩
    · intro i u w hu hw
      exact same.mp (same_vertex u w (hu.trans hw.symm)) p hb hc
    · intro i j adj
      let e : Edge P := ⟨_,adj.2,dim_segment adj.1⟩
      obtain ⟨u,vu,eu⟩ := choose_ve i e (left_mem_segment ℝ _ _)
      obtain ⟨w,vw,ew⟩ := choose_ve j e (right_mem_segment ℝ _ _)
      exact ⟨u,w,vu,vw,same.mp (same_edge u w (eu.trans ew.symm)) p ha hc⟩

theorem lab_v : Labels (flags P).b (flags P).c Flag.v :=
  ⟨onto_v, fun x y => ⟨same_vertex x y, along (f := Flag.v) (fun _ => rfl) (fun _ => rfl)⟩⟩
theorem lab_e : Labels (flags P).a (flags P).c Flag.e :=
  ⟨onto_e, fun x y => ⟨same_edge x y, along (f := Flag.e) (fun _ => rfl) (fun _ => rfl)⟩⟩
theorem lab_f : Labels (flags P).a (flags P).b Flag.f :=
  ⟨onto_f, fun x y => ⟨same_facet x y, along (f := Flag.f) (fun _ => rfl) (fun _ => rfl)⟩⟩

end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Paths

