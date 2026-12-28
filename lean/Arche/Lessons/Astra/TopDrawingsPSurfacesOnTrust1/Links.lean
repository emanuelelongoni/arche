import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LinksEdges

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Links
open LinksLocal LinksRanks LinksEdges
open Arche.Lessons.Singular.Space
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [LinearOrder V] {K : Complex V} {v : V}

abbrev link (hv : ({v} : Finset V) ∈ K.faces) := border hv (Finset.singleton_nonempty _)

def graph (L : Complex V) : SimpleGraph (Vertex L) where
  Adj := edge L
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma neighbours (hv : ({v} : Finset V) ∈ K.faces) (w : V) :
    ({w} : Finset V) ∈ (link hv).faces ↔ v ≠ w ∧ ({v,w} : Finset V) ∈ K.faces := by
  change ({v} ∪ {w} ∈ K.faces ∧ ¬ ({v} : Finset V) ⊆ {w}) ↔ _
  simp [Finset.singleton_union,and_comm]

lemma joins (hv : ({v} : Finset V) ∈ K.faces) (a b : Vertex (link hv)) :
    (graph (link hv)).Adj a b ↔ a ≠ b ∧ ({v,a.val,b.val} : Finset V) ∈ K.faces := by
  have ha := ((neighbours hv _).mp a.property).1
  have hb := ((neighbours hv _).mp b.property).1
  change (a ≠ b ∧ ({v} ∪ {a.val,b.val} ∈ K.faces ∧ ¬ ({v} : Finset V) ⊆ {a.val,b.val})) ↔ _
  rw [Finset.singleton_union]
  simp [ha,hb]

lemma degree (h : Plane (sp K)) (hv : ({v} : Finset V) ∈ K.faces)
    (a : Vertex (link hv)) : ((graph (link hv)).neighborSet a).ncard = 2 := by
  obtain ⟨ha,hav⟩ := (neighbours hv _).mp a.property
  have eq : Subtype.val '' ((graph (link hv)).neighborSet a) = third K {v,a.val} := by
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨ne,t⟩ := (joins hv a b).mp hb
      have nb := ((neighbours hv _).mp b.property).1
      refine ⟨by simp [nb.symm,show b.val ≠ a.val from fun e => ne (Subtype.ext e.symm)],?_⟩
      rw [Finset.insert_comm,Finset.pair_comm]
      exact t
    · rintro ⟨hx,hx'⟩
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      rw [Finset.insert_comm,Finset.pair_comm] at hx'
      have b : ({x} : Finset V) ∈ (link hv).faces :=
        (neighbours hv _).mpr ⟨Ne.symm hx.1,K.down hx' (by intro i; simp; tauto)⟩
      exact ⟨⟨x,b⟩,(joins hv a _).mpr ⟨fun e => hx.2 (congrArg Subtype.val e.symm),hx'⟩,rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,eq]
  exact step4 h hav (by simp [ha])

/-- A single cycle contains every vertex and every edge, with no chords. -/
def IsRingGraph {A : Type} (G : SimpleGraph A) : Prop :=
  ∃ (a : A) (p : G.Walk a a), p.IsCycle ∧ p.toSubgraph.verts = Set.univ ∧
    ∀ x, p.toSubgraph.neighborSet x = G.neighborSet x

theorem step5 (h : Plane (sp K)) (hv : ({v} : Finset V) ∈ K.faces) :
    IsRingGraph (graph (link hv)) := by
  let L := link hv
  let G := graph L
  obtain ⟨ss,⟨c⟩⟩ := LinksRanks.connected h hv (Finset.singleton_nonempty _)
  obtain ⟨a,_⟩ := Quotient.exists_rep c
  have reach (x y : Vertex L) : G.Reachable x y := by
    have e : Relation.EqvGen (edge L) x y := Quotient.exact (ss.elim (part _ x) (part _ y))
    induction e with
    | rel _ _ r => exact SimpleGraph.Adj.reachable (G := G) r
    | refl => exact SimpleGraph.Reachable.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  have cy : G.IsCycles := fun {_} _ => degree h hv _
  have hn : (G.neighborSet a).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [degree h hv a]; decide)
  obtain ⟨p,hp,he⟩ := cy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk a) (v := a) rfl hn
  have all (x) : x ∈ p.toSubgraph.verts := by
    rw [he, SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.sound (reach x a)
  refine ⟨a,p,hp,Set.eq_univ_of_forall all,fun x => ?_⟩
  exact Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x) (by
    rw [degree h hv x,hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp (all x))])

/-- The order complex in top.drawings.strips (b). Its vertices are the
cells of the net, of dimensions 0,1,2. Incidence is strict containment
in the closure. Every edge has an endpoint. -/
structure Net (K : Complex V) (dim : V → ℕ) (inc : V → V → Prop) : Prop where
  dim_le : ∀ v, dim v ≤ 2
  smaller : ∀ {a b}, inc a b → dim a < dim b
  trans : ∀ {a b c}, inc a b → inc b c → inc a c
  endpoint : ∀ e, dim e = 1 → ∃ v, dim v = 0 ∧ inc v e
  chains : ∀ s, s ∈ K.faces ↔ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → inc a b ∨ inc b a

theorem step6 (h : Plane (sp K)) {dim : V → ℕ} {inc : V → V → Prop}
    (N : Net K dim inc) (e : V) (he : dim e = 1) :
    {t | dim t = 2 ∧ inc e t}.ncard = 2 := by
  obtain ⟨v,hv,ve⟩ := N.endpoint e he
  have ne : v ≠ e := fun g => by rw [g,he] at hv; contradiction
  have edge' : ({v,e} : Finset V) ∈ K.faces := by
    apply (N.chains _).mpr
    simp only [Finset.mem_insert,Finset.mem_singleton]
    grind
  have eq : {t | dim t = 2 ∧ inc e t} = third K {v,e} := by
    ext t
    change (dim t = 2 ∧ inc e t) ↔ (t ∉ ({v,e} : Finset V) ∧ insert t {v,e} ∈ K.faces)
    rw [N.chains]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ht,et⟩
      have vt := N.trans ve et
      grind
    · rintro ⟨nt,c⟩
      have tv := c t (by simp) v (by simp) (by tauto)
      have te := c t (by simp) e (by simp) (by tauto)
      have vt : inc v t := tv.resolve_left fun g => by have := N.smaller g; omega
      have et : inc e t := te.resolve_left fun g => by
        have := N.smaller g
        have := N.smaller vt
        omega
      exact ⟨by have := N.smaller et; have := N.dim_le t; omega,et⟩
  rw [eq]
  exact step4 h edge' (by simp [ne])

theorem triangles (h : Plane (sp K)) {s : Finset V} (hs : s ∈ K.faces) (two : s.card = 2) :
    {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 3}.ncard = 2 := by
  let f := fun v => insert v s
  have eq : {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 3} = f '' third K s := by
    ext t
    constructor
    · rintro ⟨ht,g,e⟩
      obtain ⟨v,hv,nv⟩ := (Finset.ssubset_iff_of_subset g).mp
        ⟨g,fun u => by have := Finset.card_le_card u; omega⟩
      have a : insert v s = t := Finset.eq_of_subset_of_card_le (Finset.insert_subset hv g)
        (by rw [Finset.card_insert_of_notMem nv,two,e])
      exact ⟨v,⟨nv,a.symm ▸ ht⟩,a⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv.2,Finset.subset_insert _ _,by unfold f; rw [Finset.card_insert_of_notMem hv.1,two]⟩
  have inj : Set.InjOn f (third K s) := by
    intro x hx y _ e
    have mem : x ∈ insert y s := (show insert x s = insert y s from e).subset (by simp)
    exact (Finset.mem_insert.mp mem).resolve_right hx.1
  rw [eq,inj.ncard_image]
  exact step4 h hs two

lemma singular_border (R : Type) [Field R] (x : sp K) (k : ℕ) :
    Nonempty (Local R x k ≃ₗ[R] Arche.Lessons.Singular.Chains.HRed R
      (sp (border (s := supp x.val) (K := K) x.property (supp_ne x.val))) k) := by
  let L := border (K := K) (s := supp x.val) x.property (supp_ne x.val)
  have e := LinearEquiv.ofBijective _ (Arche.Lessons.Singular.Simplicial.step₂ (R := R) L k)
  have d := LinearEquiv.ofBijective _ (Arche.Lessons.Singular.Chains.sub_bij_red (R := R) (sp L) k)
  exact ⟨((step2 R x k).some.trans e).trans d.symm⟩

/-- Local homology, purity, the number of incident triangles, the precise
link graph and the face count in the order complex of a net. -/
theorem certificate (K : Complex V) (h : Plane (sp K)) :
    (∀ (R : Type) [Field R] (x : sp K), Nonempty (Local R x 2 ≃ₗ[R] R) ∧
      ∀ k, k ≠ 2 → Subsingleton (Local R x k)) ∧
    (∀ (R : Type) [Field R] (x : sp K) (k : ℕ),
      Nonempty (Local R x k ≃ₗ[R] Arche.Lessons.Singular.Chains.HRed R
        (sp (border (s := supp x.val) (K := K) x.property (supp_ne x.val))) k)) ∧
    (∀ s ∈ K.faces, s.card ≤ 3 ∧ (s.Nonempty → ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)) ∧
    (∀ s ∈ K.faces, s.card = 2 → {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 3}.ncard = 2) ∧
    (∀ (v : V) (hv : ({v} : Finset V) ∈ K.faces),
      (∀ w, ({w} : Finset V) ∈ (link hv).faces ↔ v ≠ w ∧ ({v,w} : Finset V) ∈ K.faces) ∧
      (∀ a b, (graph (link hv)).Adj a b ↔ a ≠ b ∧ ({v,a.val,b.val} : Finset V) ∈ K.faces) ∧
      IsRingGraph (graph (link hv))) ∧
    ∀ dim inc, Net K dim inc → ∀ e, dim e = 1 → {t | dim t = 2 ∧ inc e t}.ncard = 2 :=
  ⟨fun R _ => step1 R h,fun R _ => singular_border R,fun _ hs => ⟨bound h hs, step3 h hs⟩,
    fun _ hs => triangles h hs,fun _ hv => ⟨neighbours hv, joins hv, step5 h hv⟩,
    fun _ _ N => step6 h N⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Links
