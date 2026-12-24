import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! Two trees joined by one edge, and the sides of their edges. Used for Gomory-Hu trees. -/

namespace Arche.Lessons.NetworkFlows.GluedTree
open SimpleGraph

variable {I I₁ I₂ : Type*}

/-- The points connected with `x` after the edge `xy` is removed. -/
def side (T : SimpleGraph I) (x y : I) : Set I := {z | (T.deleteEdges {s(x, y)}).Reachable x z}

lemma side_self (T : SimpleGraph I) (x y : I) : x ∈ side T x y := Reachable.refl x

lemma side_closed {T : SimpleGraph I} {x y a b : I} (ha : a ∈ side T x y) (h : T.Adj a b)
    (ne : s(a, b) ≠ s(x, y)) : b ∈ side T x y :=
  Reachable.trans ha (Adj.reachable (by simpa [deleteEdges_adj, h] using ne))

/-- What passes along every edge passes along a walk. -/
lemma carry {T : SimpleGraph I} {P : I → Prop} (step : ∀ a b, T.Adj a b → P a → P b) {a z : I}
    (w : T.Walk a z) : P a → P z := by
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun ha => ih (step _ _ h ha)

lemma side_least {T : SimpleGraph I} {x y : I} {K : Set I} (hx : x ∈ K)
    (closed : ∀ a b, a ∈ K → T.Adj a b → s(a, b) ≠ s(x, y) → b ∈ K) : side T x y ⊆ K := by
  rintro z ⟨w⟩
  refine carry (P := (· ∈ K)) (fun a b h ha => ?_) w hx
  rw [deleteEdges_adj] at h
  exact closed a b ha h.1 (by simpa using h.2)

/-- If `x` and `y` are exchanged, the side is replaced by its complement. -/
lemma side_compl {T : SimpleGraph I} (tree : T.IsTree) {x y : I} (h : T.Adj x y) (z : I) :
    z ∈ side T y x ↔ z ∉ side T x y := by
  have bridge := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic h)
  constructor
  · intro a b
    unfold side at a b
    rw [Set.mem_ofPred_eq, Sym2.eq_swap] at a
    exact bridge (Reachable.trans b (Reachable.symm a))
  · intro out
    obtain ⟨w⟩ := tree.connected.preconnected x z
    refine (carry (P := fun a => a ∈ side T x y ∨ a ∈ side T y x) (fun a b h ha => ?_) w
      (.inl (side_self ..))).resolve_left out
    by_cases e : s(a, b) = s(x, y)
    · rcases Sym2.eq_iff.mp e with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inr (side_self ..)
      · exact .inl (side_self ..)
    · exact ha.imp (side_closed · h e) (side_closed · h (by rwa [Sym2.eq_swap (a := y)]))

/-- The two trees and one new edge. -/
def glue (f : I₁ ↪ I) (g : I₂ ↪ I) (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (r₁ : I₁) (r₂ : I₂) :
    SimpleGraph I := T₁.map f ⊔ T₂.map g ⊔ edge (f r₁) (g r₂)

variable {f : I₁ ↪ I} {g : I₂ ↪ I} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {r₁ : I₁} {r₂ : I₂}

lemma glue_comm : glue f g T₁ T₂ r₁ r₂ = glue g f T₂ T₁ r₂ r₁ := by
  unfold glue
  rw [sup_comm (T₁.map f), edge_comm]

lemma glue_adj {a b : I} : (glue f g T₁ T₂ r₁ r₂).Adj a b ↔
    (∃ x y, T₁.Adj x y ∧ f x = a ∧ f y = b) ∨ (∃ x y, T₂.Adj x y ∧ g x = a ∧ g y = b) ∨
      ((a = f r₁ ∧ b = g r₂ ∨ a = g r₂ ∧ b = f r₁) ∧ a ≠ b) := by
  simp only [glue, sup_adj, map_adj, edge_adj, or_assoc]

/-- A connected graph with one edge fewer than vertices is a tree. -/
lemma glue_tree [Finite I] [Finite I₁] [Finite I₂] (t₁ : T₁.IsTree) (t₂ : T₂.IsTree)
    (cover : ∀ i, (∃ a, f a = i) ∨ ∃ b, g b = i) (apart : ∀ a b, f a ≠ g b) :
    (glue f g T₁ T₂ r₁ r₂).IsTree := by
  let G := glue f g T₁ T₂ r₁ r₂
  let F : T₁ →g G := ⟨f, fun h => glue_adj.mpr (.inl ⟨_, _, h, rfl, rfl⟩)⟩
  let F' : T₂ →g G := ⟨g, fun h => glue_adj.mpr (.inr (.inl ⟨_, _, h, rfl, rfl⟩))⟩
  have new : G.Reachable (f r₁) (g r₂) :=
    Adj.reachable (glue_adj.mpr (.inr (.inr ⟨.inl ⟨rfl, rfl⟩, apart _ _⟩)))
  have conn : G.Connected := by
    refine (connected_iff_exists_forall_reachable G).mpr ⟨f r₁, fun i => ?_⟩
    rcases cover i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (t₁.connected.preconnected r₁ a).map F
    · exact new.trans ((t₂.connected.preconnected r₂ b).map F')
  refine isTree_iff_connected_and_card.mpr ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  have e₁ := (isTree_iff_connected_and_card.mp t₁).2
  have e₂ := (isTree_iff_connected_and_card.mp t₂).2
  have verts : Nat.card I₁ + Nat.card I₂ ≤ Nat.card I := by
    rw [← Nat.card_sum]
    refine Nat.card_le_card_of_injective (Sum.elim f g) ?_
    exact f.injective.sumElim g.injective apart
  have edges : Nat.card G.edgeSet ≤ Nat.card T₁.edgeSet + Nat.card T₂.edgeSet + 1 := by
    simp only [Nat.card_coe_set_eq]
    change (T₁.map f ⊔ T₂.map g ⊔ edge (f r₁) (g r₂)).edgeSet.ncard ≤ _
    rw [edgeSet_sup, edgeSet_sup, edgeSet_map, edgeSet_map]
    refine (Set.ncard_union_le _ _).trans (add_le_add ((Set.ncard_union_le _ _).trans
      (add_le_add (Set.ncard_image_le) (Set.ncard_image_le))) ?_)
    exact (Set.ncard_le_ncard edgeSet_edge_subset).trans (by simp)
  change Nat.card G.edgeSet + 1 ≤ _
  omega

/-- The side of `x` is the same in the glued tree if the new edge leaves from the side of `y`. -/
lemma glue_side (apart : ∀ a b, f a ≠ g b) {x y : I₁} (out : r₁ ∉ side T₁ x y) :
    side (glue f g T₁ T₂ r₁ r₂) (f x) (f y) = f '' side T₁ x y := by
  have edgeMap (a b : I₁) : s(f a, f b) = s(f x, f y) ↔ s(a, b) = s(x, y) := by
    simp
  apply Set.Subset.antisymm
  · refine side_least (K := f '' side T₁ x y) ⟨x, side_self .., rfl⟩ ?_
    rintro _ b ⟨a, ha, rfl⟩ h ne
    rcases glue_adj.mp h with ⟨p, q, pq, e, rfl⟩ | ⟨p, q, pq, e, rfl⟩ | ⟨⟨e, rfl⟩ | ⟨e, rfl⟩, -⟩
    · obtain rfl := f.injective e
      exact ⟨q, side_closed ha pq (mt (edgeMap _ _).mpr ne), rfl⟩
    · exact (apart _ _ e.symm).elim
    · exact (out (f.injective e ▸ ha)).elim
    · exact (apart _ _ e).elim
  · suffices side T₁ x y ⊆ f ⁻¹' side (glue f g T₁ T₂ r₁ r₂) (f x) (f y) by
      rintro _ ⟨a, ha, rfl⟩; exact this ha
    refine side_least (K := f ⁻¹' side (glue f g T₁ T₂ r₁ r₂) (f x) (f y)) (side_self _ (f x) _) ?_
    intro a b ha h ne
    exact side_closed ha (glue_adj.mpr (.inl ⟨_, _, h, rfl, rfl⟩)) (mt (edgeMap _ _).mp ne)

/-- The side of `r₁` for the new edge is the first tree. -/
lemma glue_side_new (t₁ : T₁.IsTree) (apart : ∀ a b, f a ≠ g b) :
    side (glue f g T₁ T₂ r₁ r₂) (f r₁) (g r₂) = Set.range f := by
  apply Set.Subset.antisymm
  · refine side_least (K := Set.range f) ⟨r₁, rfl⟩ ?_
    rintro _ b ⟨a, rfl⟩ h ne
    rcases glue_adj.mp h with ⟨p, q, pq, e, rfl⟩ | ⟨p, q, pq, e, rfl⟩ | ⟨⟨e, rfl⟩ | ⟨e, rfl⟩, -⟩
    · exact ⟨q, rfl⟩
    · exact (apart _ _ e.symm).elim
    · exact (ne (by rw [e])).elim
    · exact (apart _ _ e).elim
  · rintro _ ⟨a, rfl⟩
    obtain ⟨w⟩ := t₁.connected.preconnected r₁ a
    refine carry (P := fun b => f b ∈ side (glue f g T₁ T₂ r₁ r₂) (f r₁) (g r₂))
      (fun b c h hb => ?_) w (side_self ..)
    refine side_closed hb (glue_adj.mpr (.inl ⟨_, _, h, rfl, rfl⟩)) fun e => ?_
    rcases Sym2.eq_iff.mp e with ⟨-, e⟩ | ⟨e, -⟩ <;> exact apart _ _ e

end Arche.Lessons.NetworkFlows.GluedTree
