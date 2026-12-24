import Arche.Lessons.Polytopes.Shared2

/-! Directions of the edges without circles, and Step 1 of geo.polytopes.kalai.proof. -/

open Set Module
namespace Arche.Lessons.Polytopes.KalaiDirections
open Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2

section Graph
variable {V : Type*} {G : SimpleGraph V}

/-- A direction of all edges without circles. Here `rel x y` says that the edge goes from `x` to
`y`. Both directions at once would be a circle. -/
structure Direction (G : SimpleGraph V) where
  rel : V → V → Prop
  adj : ∀ x y, G.Adj x y ↔ rel x y ∨ rel y x
  acyclic : ∀ x, ¬ Relation.TransGen rel x x

/-- The number `w(O)`. It uses the graph only. -/
noncomputable def weight (O : Direction G) : ℕ := ∑ᶠ v, 2 ^ {u | O.rel u v}.ncard

/-- The directions with the least value of `w`. -/
def Good (O : Direction G) : Prop := ∀ O' : Direction G, weight O ≤ weight O'

/-- In a nonempty set of vertices some vertex `v` has no edge to the set. So all edges of the set
at `v` arrive. -/
lemma last [Finite V] (O : Direction G) {S : Set V} (ne : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, G.Adj u v → O.rel u v := by
  let R : V → V → Prop := fun x y => Relation.TransGen O.rel y x
  have : IsTrans V R := ⟨fun x y z h k => k.trans h⟩
  have : Std.Irrefl R := ⟨O.acyclic⟩
  obtain ⟨v, hv, top⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min S ne
  exact ⟨v, hv, fun u hu a => ((O.adj u v).mp a).resolve_right fun k => top u hu (.single k)⟩

/-- Follow the edges of a set `S`. If `v` is the only vertex of `S` at which all edges of `S` arrive,
then from each vertex of `S` a directed path in `S` leads to `v`. -/
lemma path [Finite V] (O : Direction G) {S : Set V} {v : V}
    (one : ∀ w ∈ S, (∀ u ∈ S, G.Adj u w → O.rel u w) → w = v) {x : V} (hx : x ∈ S) :
    Relation.ReflTransGen (fun a b => O.rel a b ∧ a ∈ S ∧ b ∈ S) x v := by
  let R : V → V → Prop := fun x y => Relation.TransGen O.rel y x
  have : IsTrans V R := ⟨fun x y z h k => k.trans h⟩
  have : Std.Irrefl R := ⟨O.acyclic⟩
  induction x using (Finite.wellFounded_of_trans_of_irrefl R).induction with
  | _ x ih =>
  by_cases s : ∀ u ∈ S, G.Adj u x → O.rel u x
  · rw [one x hx s]
  · push Not at s
    obtain ⟨u, hu, a, no⟩ := s
    have r := ((O.adj u x).mp a).resolve_left no
    exact .head ⟨r, hx, hu⟩ (ih u (.single r) hu)

end Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- The vertices of `P` in `F`. -/
def inside (P F : Set E) : Set (P.extremePoints ℝ) := {v | (v : E) ∈ F}

/-- The vertex `v` is a sink of the face `F`: all edges of `F` at `v` arrive. -/
def Sink (O : Direction (edgeGraph P)) (F : Set E) (v : P.extremePoints ℝ) : Prop :=
  v ∈ inside P F ∧ ∀ u ∈ inside P F, (edgeGraph P).Adj u v → O.rel u v

/-- The neighbours of `v` in a face. -/
def near (P F : Set E) (v : P.extremePoints ℝ) : Set (P.extremePoints ℝ) :=
  {u | u ∈ inside P F ∧ (edgeGraph P).Adj v u}

lemma edges_near (h : IsPolytope P) {F : Set E} (hF : IsFace P F) {v : P.extremePoints ℝ}
    (vF : v ∈ inside P F) :
    edgesAt F v = (fun u : P.extremePoints ℝ => segment ℝ (v : E) u) '' near P F v := by
  rw [edges_ends h v.2 hF vF]
  ext K
  constructor
  · rintro ⟨w, ⟨hw, a, m⟩, rfl⟩
    exact ⟨⟨w, hw⟩, ⟨m, a⟩, rfl⟩
  · rintro ⟨u, ⟨m, a⟩, rfl⟩
    exact ⟨u, ⟨u.2, a, m⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
lemma near_sub (F : Set E) (v : P.extremePoints ℝ) : near P F v ⊆ {u | (edgeGraph P).Adj v u} :=
  fun _ k => k.2

omit [FiniteDimensional ℝ E] in
lemma near_inj (v : P.extremePoints ℝ) :
    InjOn (fun u : P.extremePoints ℝ => segment ℝ (v : E) u) {u | (edgeGraph P).Adj v u} :=
  fun u hu _ hw e => Subtype.ext (edge_inj u.2 hu hw e)

/-- Each vertex of a face of dimension `k` has `k` neighbours in it. -/
lemma card_near (h : IsPolytope P) (hS : IsSimple P) {F : Set E} (hF : IsFace P F)
    {v : P.extremePoints ℝ} (vF : v ∈ inside P F) : (near P F v).ncard = dim F := by
  rw [← card_edges h hS v.2 hF vF, edges_near h hF vF,
    ((near_inj v).mono (near_sub F v)).ncard_image]

lemma near_unique (h : IsPolytope P) {F F' : Set E} (hF : IsFace P F) (hF' : IsFace P F')
    {v : P.extremePoints ℝ} (vF : v ∈ inside P F) (vF' : v ∈ inside P F')
    (e : near P F v = near P F' v) : F = F' :=
  face_unique h v.2 hF hF' vF vF' (by rw [edges_near h hF vF, edges_near h hF' vF', e])

/-- A choice of neighbours of `v` belongs to one face. -/
lemma face_near (h : IsPolytope P) (hS : IsSimple P) (v : P.extremePoints ℝ)
    (A : Set (P.extremePoints ℝ)) (hA : ∀ u ∈ A, (edgeGraph P).Adj v u) :
    ∃ F, IsFace P F ∧ v ∈ inside P F ∧ near P F v = A := by
  obtain ⟨F, ⟨hF, -, vF, e⟩, -⟩ := (hS v v.2).2
    ((fun u : P.extremePoints ℝ => segment ℝ (v : E) u) '' A) (by
      rintro _ ⟨u, hu, rfl⟩
      exact edge_mem (hA u hu))
  refine ⟨F, hF, vF, ?_⟩
  rw [edges_near h hF vF] at e
  exact (near_inj v).image_eq_image_iff (near_sub F v) hA |>.mp e

lemma inside_nonempty (h : IsPolytope P) {F : Set E} (hF : IsFace P F) : (inside P F).Nonempty := by
  obtain ⟨v, hv, -⟩ := highest (face_polytope h hF) hF.1 0
  rw [face_vertices hF] at hv
  exact ⟨⟨v, hv.1⟩, hv.2⟩

/-- Step 1. At a vertex each choice of arriving edges belongs to one face with this sink. -/
lemma count_sink (h : IsPolytope P) (hS : IsSimple P) (O : Direction (edgeGraph P))
    (v : P.extremePoints ℝ) :
    {F | IsFace P F ∧ Sink O F v}.ncard = 2 ^ {u | O.rel u v}.ncard := by
  have := ((twoDescriptions P).2 h).1.to_subtype
  rw [← ncard_powerset _ (toFinite _)]
  refine ncard_congr (fun F _ => near P F v) ?_ ?_ ?_
  · rintro F ⟨-, -, s⟩ u ⟨hu, a⟩
    exact s u hu a.symm
  · rintro F F' ⟨hF, vF, -⟩ ⟨hF', vF', -⟩ e
    exact near_unique h hF hF' vF vF' e
  · intro A hA
    have adj (u) (hu : u ∈ A) : (edgeGraph P).Adj v u := (O.adj v u).mpr (.inr (hA hu))
    obtain ⟨F, hF, vF, e⟩ := face_near h hS v A adj
    exact ⟨F, ⟨hF, vF, fun u hu a => hA (e.subset ⟨hu, a.symm⟩)⟩, e⟩

/-- Step 1. So `w(O)` counts the pairs of a face and a sink of it. -/
lemma weight_eq (h : IsPolytope P) (hS : IsSimple P) (O : Direction (edgeGraph P)) :
    weight O = ∑ F ∈ faceSet P, {v | Sink O F v}.ncard := by
  classical
  have := ((twoDescriptions P).2 h).1.to_subtype
  have := Fintype.ofFinite (P.extremePoints ℝ)
  rw [weight, finsum_eq_sum_of_fintype]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
    ((Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := faceSet P)
      (t := Finset.univ) (Sink O)).symm.trans (Finset.sum_congr rfl fun F _ => ?_))
  · rw [← count_sink h hS O v, ← ncard_coe_finset]
    congr 1
    ext F
    simp [Finset.bipartiteBelow, mem_faceSet h]
  · rw [← ncard_coe_finset]
    congr 1
    ext v
    simp [Finset.bipartiteAbove]

/-- The idea. Each face has a sink. -/
lemma one_le (h : IsPolytope P) (O : Direction (edgeGraph P)) {F : Set E} (hF : IsFace P F) :
    1 ≤ {v | Sink O F v}.ncard := by
  have := ((twoDescriptions P).2 h).1.to_subtype
  obtain ⟨v, hv, s⟩ := last O (inside_nonempty h hF)
  exact (ncard_pos (toFinite _)).mpr ⟨v, hv, s⟩

/-- The direction by a linear function with different values at the vertices. -/
def linear (c : E →ₗ[ℝ] ℝ) (inj : InjOn c (P.extremePoints ℝ)) : Direction (edgeGraph P) where
  rel x y := (edgeGraph P).Adj x y ∧ c x < c y
  adj x y := by
    constructor
    · intro a
      have : c x ≠ c y := fun e => a.1 (inj x.2 y.2 e)
      exact (lt_or_gt_of_ne this).imp (fun l => ⟨a, l⟩) fun l => ⟨a.symm, l⟩
    · rintro (k | k)
      · exact k.1
      · exact k.1.symm
  acyclic x k := by
    have up {x y : P.extremePoints ℝ}
        (k : Relation.TransGen (fun x y => (edgeGraph P).Adj x y ∧ c x < c y) x y) : c x < c y := by
      induction k with
      | single k => exact k.2
      | tail _ k ih => exact ih.trans k.2
    exact lt_irrefl _ (up k)

/-- Step 1. A direction by a linear function has only one sink in each face, the highest vertex. -/
lemma linear_sink (h : IsPolytope P) {c : E →ₗ[ℝ] ℝ} (inj : InjOn c (P.extremePoints ℝ))
    {F : Set E} (hF : IsFace P F) : {v | Sink (linear c inj) F v}.ncard = 1 := by
  have := ((twoDescriptions P).2 h).1.to_subtype
  refine le_antisymm ((ncard_le_one (toFinite _)).mpr ?_) (one_le h _ hF)
  have top (v) (s : Sink (linear c inj) F v) : ∀ y ∈ F, c y ≤ c v := by
    refine (top_iff h c v.2 hF s.1).mpr ?_
    rw [edges_near h hF s.1]
    rintro _ ⟨u, ⟨hu, a⟩, rfl⟩
    exact ⟨edge_mem a, (convex_halfSpace_le c.isLinear _).segment_subset (le_refl (c v))
      (s.2 u hu a.symm).2.le⟩
  intro v hv w hw
  exact Subtype.ext (inj v.2 w.2 (le_antisymm (top w hw v hv.1) (top v hv w hw.1)))

/-- Step 1. The good directions are those with exactly one sink in each face, and their weight is
the number of the faces. -/
lemma good_iff (h : IsPolytope P) (hS : IsSimple P) (O : Direction (edgeGraph P)) :
    (Good O ↔ ∀ F, IsFace P F → {v | Sink O F v}.ncard = 1) ∧
      (Good O → weight O = {F | IsFace P F}.ncard) := by
  have number : {F | IsFace P F}.ncard = (faceSet P).card := by
    rw [← ncard_coe_finset]
    congr 1
    ext F
    exact (mem_faceSet h).symm
  have least (O' : Direction (edgeGraph P)) : (faceSet P).card ≤ weight O' := by
    rw [weight_eq h hS, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun F hF => one_le h O' ((mem_faceSet h).mp hF)
  have eq (O' : Direction (edgeGraph P)) (one : ∀ F, IsFace P F → {v | Sink O' F v}.ncard = 1) :
      weight O' = (faceSet P).card := by
    rw [weight_eq h hS, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun F hF => one F ((mem_faceSet h).mp hF)
  obtain ⟨c, inj⟩ := generic ((twoDescriptions P).2 h).1
  have attained (g : Good O) : weight O = (faceSet P).card :=
    le_antisymm ((g _).trans_eq (eq (linear c inj) fun F hF => linear_sink h inj hF)) (least O)
  refine ⟨⟨fun g F hF => ?_, fun one O' => (eq O one).trans_le (least O')⟩,
    fun g => (attained g).trans number.symm⟩
  have := attained g
  rw [weight_eq h hS, Finset.card_eq_sum_ones] at this
  exact ((Finset.sum_eq_sum_iff_of_le fun F hF => one_le h O ((mem_faceSet h).mp hF)).mp
    this.symm F ((mem_faceSet h).mpr hF)).symm

end Arche.Lessons.Polytopes.KalaiDirections
