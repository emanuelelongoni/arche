import Arche.Lessons.Morse.SurfaceBounds
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! The tree of triangles of a closed surface (step 1 of top.morse.surfaces.proof). -/
noncomputable section
namespace Arche.Lessons.Morse.SurfaceTrees
open Relation Matching Finset Paths
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Collapse
open Arche.Lessons.Morse.OneSimplex (betti)
open Arche.Lessons.Morse.SurfaceBounds (around)

/-- A tree in a connected graph that contains all vertices, with the root `r`: from each other vertex
`x` one goes to `p x`, and the distance `d` from the root decreases. -/
lemma tree {X : Type} (e : X → X → Prop) (sym : ∀ x y, e x y → e y x) (r : X)
    (h : ∀ x, EqvGen e x r) : ∃ (d : X → ℕ) (p : X → X), ∀ x, x ≠ r → e x (p x) ∧ d (p x) < d x := by
  let G : SimpleGraph X := .fromRel e
  have adj {x y : X} (a : G.Adj x y) : e x y := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp a with ⟨_,a | a⟩
    · exact a
    · exact sym _ _ a
  have reach {x y : X} (a : EqvGen e x y) : G.Reachable x y := by
    induction a with
    | rel x y a =>
      by_cases ne : x = y
      · rw [ne]
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,.inl a⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  have next (x : X) : ∃ y, x ≠ r → e x y ∧ G.dist y r < G.dist x r := by
    by_cases ne : x = r
    · exact ⟨x,fun h => (h ne).elim⟩
    obtain ⟨w,hw⟩ := (reach (h x)).exists_walk_length_eq_dist
    cases w with
    | nil => exact (ne rfl).elim
    | @cons _ y _ a w =>
      refine ⟨y,fun _ => ⟨adj a,?_⟩⟩
      have := SimpleGraph.dist_le w
      rw [SimpleGraph.Walk.length_cons] at hw
      omega
  choose p hp using next
  exact ⟨fun x => G.dist x r,p,hp⟩

variable {V : Type} [Finite V]

/-- Two triangles have a common edge. -/
def Neighbours (K : Complex V) (s t : Face K 3) : Prop :=
  s ≠ t ∧ ∃ e ∈ K.faces, e.card = 2 ∧ e ⊆ s.val ∧ e ⊆ t.val

/-- The hypotheses of top.morse.surfaces: `K` is connected and of dimension 2, each vertex lies on an
edge, each edge lies in exactly two triangles, and one can go from each triangle to each other one
through common edges. -/
structure IsClosed (K : Complex V) : Prop where
  dim : ∀ s ∈ K.faces, s.card ≤ 3
  tri : ∃ t ∈ K.faces, t.card = 3
  conn : Connected K
  onEdge : ∀ v, {v} ∈ K.faces → ∃ e ∈ K.faces, e.card = 2 ∧ v ∈ e
  two : ∀ e ∈ K.faces, e.card = 2 → (around K e).ncard = 2
  strong : ∀ s t : Face K 3, EqvGen (Neighbours K) s t

variable [LinearOrder V] {K : Complex V}

/-- The tree of triangles with the root `ρ`: from `τ` one goes to `p τ`. -/
structure Tree (K : Complex V) (ρ : Face K 3) (d : Face K 3 → ℕ) (p : Face K 3 → Face K 3) : Prop where
  step : ∀ τ, τ ≠ ρ → Neighbours K τ (p τ)
  less : ∀ τ, τ ≠ ρ → d (p τ) < d τ

/-- The edge through which one leaves `τ` in the direction of `ρ`. -/
def door (p : Face K 3 → Face K 3) (τ : Face K 3) : Finset V := τ.val ∩ (p τ).val

variable {ρ : Face K 3} {d : Face K 3 → ℕ} {p : Face K 3 → Face K 3} (T : Tree K ρ d p)
include T

lemma doorCard {τ : Face K 3} (h : τ ≠ ρ) : (door p τ).card = 2 := by
  obtain ⟨ne,e,_,c,a,b⟩ := T.step τ h
  have l : e.card ≤ (door p τ).card := card_le_card (subset_inter a b)
  have u : (door p τ).card < τ.val.card := by
    refine card_lt_card ⟨inter_subset_left,fun g => ne (Subtype.ext ?_)⟩
    exact eq_of_subset_of_card_le (g.trans inter_subset_right) (by rw [τ.prop.2,(p τ).prop.2])
  rw [τ.prop.2] at u
  omega

omit T [LinearOrder V] in
/-- An edge lies in no third triangle. -/
lemma noThird (two : ∀ e ∈ K.faces, e.card = 2 → (around K e).ncard = 2) {e : Finset V}
    (h : e.card = 2) {s t u : Face K 3} (ne : s ≠ t) (hs : e ⊆ s.val) (ht : e ⊆ t.val)
    (hu : e ⊆ u.val) : u = s ∨ u = t := by
  obtain ⟨a,b,_,g⟩ := Set.ncard_eq_two.mp (two e (K.down s.prop.1 hs) h)
  have m (x : Face K 3) (hx : e ⊆ x.val) : x.val = a ∨ x.val = b := by
    have : x.val ∈ around K e := ⟨x.prop.1,x.prop.2,hx⟩
    rwa [g] at this
  have ne' : s.val ≠ t.val := fun e => ne (Subtype.ext e)
  rw [Subtype.ext_iff,Subtype.ext_iff]
  rcases m s hs with a | a <;> rcases m t ht with b | b <;> rcases m u hu with c | c <;>
    simp_all

variable (hK : IsClosed K)
include hK

/-- Different triangles have different doors. -/
lemma doorInj {τ σ : Face K 3} (h : τ ≠ ρ) (g : σ ≠ ρ) (e : door p τ = door p σ) : τ = σ := by
  by_contra ne
  have a : p τ = σ := by
    refine (noThird hK.two (doorCard T h) ne inter_subset_left ?_ inter_subset_right).resolve_left
      (T.step τ h).1.symm
    rw [e]; exact inter_subset_left
  have b : p σ = τ := by
    refine (noThird hK.two (doorCard T g) ne ?_ inter_subset_left inter_subset_right).resolve_right
      (T.step σ g).1.symm
    rw [← e]; exact inter_subset_left
  have c := T.less τ h
  have d := T.less σ g
  rw [a] at c
  rw [b] at d
  omega

omit T hK in
/-- `S` is a set of triangles different from the root that contains with `τ` also `p τ`. -/
def Down (ρ : Face K 3) (p : Face K 3 → Face K 3) (S : Set (Face K 3)) : Prop :=
  ρ ∉ S ∧ ∀ τ ∈ S, p τ = ρ ∨ p τ ∈ S

omit T hK [LinearOrder V] in
lemma notRoot {S : Set (Face K 3)} (h : Down ρ p S) {τ : Face K 3} (g : τ ∈ S) : τ ≠ ρ :=
  fun e => h.1 (e ▸ g)

/-- What remains if one removes the root, the triangles in `S` and their doors. -/
def cut {S : Set (Face K 3)} (h : Down ρ p S) : Complex V where
  faces := {s | s ∈ K.faces ∧ s ≠ ρ.val ∧ ∀ τ ∈ S, s ≠ τ.val ∧ s ≠ door p τ}
  empty := by
    refine ⟨K.empty,?_,fun τ hτ => ⟨?_,?_⟩⟩
    · intro e; simpa [← e] using ρ.prop.2
    · intro e; simpa [← e] using τ.prop.2
    · intro e; simpa [← e] using doorCard T (notRoot h hτ)
  down := by
    rintro s t ⟨hs,a,b⟩ sub
    have big {u : Finset V} (c : u.card = 3) (e : t = u) : s = u := by
      rw [← e]
      exact (eq_of_subset_of_card_le sub (by rw [e,c]; exact hK.dim s hs)).symm
    refine ⟨K.down hs sub,fun e => a (big ρ.prop.2 e),fun τ hτ =>
      ⟨fun e => (b τ hτ).1 (big τ.prop.2 e),fun e => ?_⟩⟩
    have c := doorCard T (notRoot h hτ)
    have l := card_le_card sub
    rw [e,c] at l
    have r := hK.dim s hs
    rcases l.eq_or_lt with l | l
    · exact (b τ hτ).2 (by rw [← e]; exact (eq_of_subset_of_card_le sub (by rw [e,c,l])).symm)
    · -- a triangle that contains the door is `τ` or `p τ`
      have := noThird hK.two c (u := ⟨s,hs,by omega⟩) (T.step τ (notRoot h hτ)).1 inter_subset_left
        inter_subset_right (e ▸ sub)
      rcases this with g | g
      · exact (b τ hτ).1 (congrArg Subtype.val g)
      · rcases h.2 τ hτ with k | k
        · exact a (congrArg Subtype.val (g.trans k))
        · exact (b _ k).1 (congrArg Subtype.val g)

omit T hK in
/-- Complexes with the same simplices of at most two vertices have the same `b_0`. Here one triangle
is removed. -/
lemma removeTriangle {L N : Complex V} {t : Finset V} (h : N.faces = insert t L.faces)
    (no : t ∉ L.faces) (c : t.card = 3) : betti ℚ N 0 = betti ℚ L 0 := by
  rcases OneSimplex.oneSimplex (R := ℚ) h no (m := 2) c with b | ⟨_,b⟩
  · simpa using b 0
  · simpa using b 0

/-- Step 1. If one removes `ρ` and then the pairs in the order of their distance from `ρ`, each step
is a collapse. So what remains is connected. -/
lemma cutConnected {S : Set (Face K 3)} (h : Down ρ p S) : Connected (cut T hK h) := by
  induction hn : S.ncard generalizing S with
  | zero =>
    rw [Set.ncard_eq_zero (Set.toFinite _)] at hn
    subst hn
    rw [connectedBetti ℚ,← removeTriangle (N := K) (t := ρ.val) ?_ ?_ ρ.prop.2]
    · exact (connectedBetti ℚ).mp hK.conn
    · ext s
      simp only [cut,Set.mem_insert_iff,Set.mem_ofPred_eq,Set.mem_empty_iff_false,false_implies,
        implies_true,and_true]
      constructor
      · intro g
        by_cases e : s = ρ.val
        · exact .inl e
        · exact .inr ⟨g,e⟩
      · rintro (rfl | g)
        · exact ρ.prop.1
        · exact g.1
    · exact fun g => g.2.1 rfl
  | succ n ih =>
    have ne : S.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    obtain ⟨τ,hτ,max⟩ := Set.exists_max_image S d (Set.toFinite _) ne
    have root := notRoot h hτ
    have h' : Down ρ p (S \ {τ}) := by
      refine ⟨fun g => h.1 g.1,fun σ hσ => (h.2 σ hσ.1).imp_right fun g => ⟨g,fun e => ?_⟩⟩
      have := T.less σ (notRoot h hσ.1)
      rw [show p σ = τ from e] at this
      exact this.not_ge (max σ hσ.1)
    have cn := ih h' (by rw [Set.ncard_sdiff_singleton_of_mem hτ,hn]; rfl)
    have c := doorCard T root
    obtain ⟨a,ha,ea⟩ : ∃ a ∉ door p τ, insert a (door p τ) = τ.val :=
      exists_eq_insert_iff.mpr ⟨inter_subset_left,by rw [c,τ.prop.2]⟩
    have free : Free (cut T hK h') (door p τ) a := by
      refine ⟨card_pos.mp (by omega),ha,?_,?_⟩
      · rw [ea]
        refine ⟨τ.prop.1,fun e => root (Subtype.ext e),fun σ hσ => ⟨fun e => ?_,fun e => ?_⟩⟩
        · exact hσ.2 (Subtype.ext e.symm)
        · have := doorCard T (notRoot h hσ.1)
          rw [← e,τ.prop.2] at this
          omega
      · rintro t ⟨ht,b,b'⟩ sub
        have l := card_le_card sub
        have r := hK.dim t ht
        rw [c] at l
        rcases l.eq_or_lt with l | l
        · exact .inl (eq_of_subset_of_card_le sub (by omega)).symm
        · right
          rw [ea]
          rcases noThird hK.two c (u := ⟨t,ht,by omega⟩) (T.step τ root).1 inter_subset_left
            inter_subset_right sub with g | g
          · exact congrArg Subtype.val g
          · exfalso
            rcases h.2 τ hτ with k | k
            · exact b (congrArg Subtype.val (g.trans k))
            · exact (b' _ ⟨k,(T.step τ root).1.symm⟩).1 (congrArg Subtype.val g)
    have e : cut T hK h = remove free := by
      refine Building.equal (Set.ext fun t => ?_)
      rw [pairRemoved free,ea]
      constructor
      · rintro ⟨x,y,z⟩
        exact ⟨⟨x,y,fun σ hσ => z σ hσ.1⟩,(z τ hτ).2,(z τ hτ).1⟩
      · rintro ⟨⟨x,y,z⟩,u,w⟩
        refine ⟨x,y,fun σ hσ => ?_⟩
        by_cases g : σ = τ
        · rw [g]; exact ⟨w,u⟩
        · exact z σ ⟨hσ,g⟩
    rw [e,connectedBetti ℚ]
    rw [connectedBetti ℚ] at cn
    rw [← cn]
    exact (LinearEquiv.ofBijective _ (isomorphism free ℚ false 1)).finrank_eq

end Arche.Lessons.Morse.SurfaceTrees
