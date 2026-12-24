import Mathlib

namespace Arche.Lessons.Matroids.Graphic
open Finset
variable {E : Type} [DecidableEq E] {I : Finset E → Prop}

structure Rules (I : Finset E → Prop) : Prop where
  empty : I ∅
  down : ∀ {A B}, A ⊆ B → I B → I A
  aug : ∀ {A B}, I A → I B → A.card < B.card → ∃ x ∈ B \ A, I (insert x A)

def Largest (I : Finset E → Prop) (X A : Finset E) :=
  A ⊆ X ∧ I A ∧ ∀ B, B ⊆ X → I B → B.card ≤ A.card

lemma extend (h : Rules I) {S X : Finset E} (s : I S) (sx : S ⊆ X) :
    ∃ A, S ⊆ A ∧ Largest I X A := by
  classical
  let F := X.powerset.filter fun A => S ⊆ A ∧ I A
  obtain ⟨A, ha, m⟩ := exists_max_image F card ⟨S, by simp [F, sx, s]⟩
  obtain ⟨ax, sa, ia⟩ := (show A ⊆ X ∧ S ⊆ A ∧ I A by simpa [F] using ha)
  refine ⟨A, sa, ax, ia, fun B bx ib => le_of_not_gt fun lt => ?_⟩
  obtain ⟨x, hx, hi⟩ := h.aug ia ib lt
  obtain ⟨xb, xa⟩ := mem_sdiff.mp hx
  have := m (insert x A) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (bx xb) ax),
    sa.trans (subset_insert _ _), hi⟩)
  simp [xa] at this

open SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def graph (A : Finset G.edgeSet) : SimpleGraph V :=
  fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))

def Forest (A : Finset G.edgeSet) := (graph A).IsAcyclic

noncomputable def components (A : Finset G.edgeSet) :=
  Nat.card (graph A).ConnectedComponent

lemma count {A : Finset G.edgeSet} (a : Forest A) :
    A.card + components A = Nat.card V := by
  have edges : (graph A).edgeSet = Subtype.val '' (A : Set G.edgeSet) := by
    rw [graph,edgeSet_fromEdgeSet]
    refine Set.Subset.antisymm Set.sdiff_subset ?_
    rintro _ ⟨e,he,rfl⟩
    exact ⟨⟨e,he,rfl⟩,G.not_isDiag_of_mem_edgeSet e.property⟩
  have size : (graph A).edgeSet.ncard = A.card := by
    rw [edges,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]
  let H := graph A
  let := Fintype.ofFinite H.ConnectedComponent
  unfold components
  rw [← size,← sum_connectedComponent_ncard_edgeSet,← H.sum_connectedComponent_ncard_supp,
    ← Fintype.card_eq_nat_card, Fintype.card_eq_sum_ones,← Finset.sum_add_distrib]
  unfold Forest at a
  simp_rw [a.isTree_connectedComponent _ |>.ncard_edgeSet_add_one]
  rfl

lemma refineCount {A B : Finset G.edgeSet}
    (inside : ∀ u v, (graph B).Adj u v → (graph A).Reachable u v) :
    components A ≤ components B := by
  have reach : ∀ u v, (graph B).Reachable u v → (graph A).Reachable u v := by
    intro u v h
    rw [reachable_eq_reflTransGen] at h
    induction h with
    | refl => exact Reachable.rfl
    | tail _ adj ih => exact ih.trans (inside _ _ adj)
  let f : (graph B).ConnectedComponent → (graph A).ConnectedComponent :=
    Quot.lift (graph A).connectedComponentMk (fun u v h => ConnectedComponent.sound (reach u v h))
  apply Nat.card_le_card_of_surjective f
  intro c
  obtain ⟨u,rfl⟩ := Quot.exists_rep c
  exact ⟨(graph B).connectedComponentMk u,rfl⟩

omit [Fintype V] in
lemma monotone {A B : Finset G.edgeSet} (ab : A ⊆ B) : graph A ≤ graph B :=
  fromEdgeSet_mono (Set.image_mono (coe_subset.mpr ab))

lemma crossing {A B : Finset G.edgeSet} (a : Forest A)
    (lt : components B < components A) : ∃ e ∈ B \ A, Forest (insert e A) := by
  by_contra! no
  apply lt.not_ge
  apply refineCount
  intro u v adj
  by_contra sep
  obtain ⟨⟨e,eb,eq⟩,ne⟩ := adj
  have ea : e ∉ A := fun ha => sep (Adj.reachable
    (⟨⟨e,ha,eq⟩,ne⟩))
  apply no e (mem_sdiff.mpr ⟨eb,ea⟩)
  have step : graph (insert e A) = graph A ⊔ edge u v := by
    unfold graph edge
    rw [coe_insert,Set.image_insert_eq,eq,← fromEdgeSet_union,Set.union_singleton]
  rw [Forest,step]
  exact IsAcyclic.sup_edge_of_not_reachable sep a

lemma rules (G : SimpleGraph V) : Rules (Forest (G := G)) := by
  constructor
  · simp [Forest,graph]
  · intro A B ab b
    exact IsAcyclic.anti (monotone ab) b
  · intro A B a b lt
    have := count a
    have := count b
    exact crossing a (by omega)

lemma rank {X A : Finset G.edgeSet} (a : Largest Forest X A) :
    A.card = Nat.card V - components X ∧ components A = components X := by
  obtain ⟨ax,i,m⟩ := a
  have le : components X ≤ components A := refineCount fun _ _ adj =>
    (monotone ax adj).reachable
  have ge : components A ≤ components X := by
    by_contra! lt
    obtain ⟨e,he,j⟩ := crossing i lt
    obtain ⟨ex,ea⟩ := mem_sdiff.mp he
    have := m _ (insert_subset ex ax) j
    simp [ea] at this
  have := count i
  omega

/-- comb.matroids.graphic.proof -/
theorem graphic (G : SimpleGraph V) : Rules (Forest (G := G)) ∧
    (∀ X A : Finset G.edgeSet, Largest Forest X A → A.card = Nat.card V - components X) ∧
    (G.Connected → ∀ A : Finset G.edgeSet, (Forest A ∧ ∀ B, A ⊆ B → Forest B → B ⊆ A) ↔
      (graph A).IsTree) := by
  refine ⟨rules G,fun _ _ a => (rank a).1,?_⟩
  intro conn A
  have all : graph (univ : Finset G.edgeSet) = G := by
    ext x y
    simp [graph]
  have one : components (univ : Finset G.edgeSet) = 1 := by
    rw [components,all,card_connectedComponent_eq_one_iff]; exact conn
  constructor
  · rintro ⟨a,m⟩
    obtain ⟨B,ab,b⟩ := extend (rules G) a (subset_univ A)
    have eq := Subset.antisymm ab (m B ab b.2.1)
    refine ⟨card_connectedComponent_eq_one_iff.mp ?_,a⟩
    change components A = 1
    rw [eq,(rank b).2,one]
  · intro tree
    refine ⟨tree.2,fun B ab b => ?_⟩
    have k : components A = 1 := card_connectedComponent_eq_one_iff.mpr tree.1
    have := count (show Forest A from tree.2)
    have := count b
    have : components (univ : Finset G.edgeSet) ≤ components B :=
      refineCount fun _ _ adj => (monotone (subset_univ B) adj).reachable
    exact (eq_of_subset_of_card_le ab (by omega)).symm.subset


/-- Graph corollary of comb.matroids.greedy.proof-by-levels and
comb.matroids.greedy.proof-by-comparing-places, applied to their optimal forest. -/
theorem heaviestTree (conn : G.Connected) {A : Finset G.edgeSet} (a : Forest A)
    (w : G.edgeSet → ℝ) (pos : ∀ e, 0 < w e)
    (optimal : ∀ C, Forest C → ∑ e ∈ C, w e ≤ ∑ e ∈ A, w e) :
    (graph A).IsTree ∧ ∀ C : Finset G.edgeSet, (graph C).IsTree →
      ∑ e ∈ C, w e ≤ ∑ e ∈ A, w e := by
  refine ⟨((graphic G).2.2 conn A).mp ⟨a,?_⟩,fun C tree => optimal C tree.2⟩
  intro B ab b x xb
  by_contra xa
  have fit := (rules G).down (insert_subset xb ab) b
  have bound := optimal _ fit
  rw [sum_insert xa] at bound
  exact (not_lt_of_ge bound) (lt_add_of_pos_left _ (pos x))

end Arche.Lessons.Matroids.Graphic
