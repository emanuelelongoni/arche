import Mathlib

namespace Arche.Lessons.Astra.ClaimsColouring1.Hajos

open SimpleGraph Function
open scoped Classical
noncomputable section

variable {V W : Type} {q : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Erase u and send it to the retained vertex v. -/
def foldPair (u v : V) (hne : v ≠ u) (x : V) : {x : V // x ≠ u} :=
  if h : x = u then ⟨v,hne⟩ else ⟨x,h⟩

/-- Only the two designated vertices from the disjoint copies coincide. -/
def right (u : V) (v : W) (x : W) : V ⊕ {x : W // x ≠ v} :=
  if h : x = v then .inl u else .inr ⟨x,h⟩

lemma right_inj (u : V) (v : W) : Injective (right u v) := by
  intro a b h
  unfold right at h
  split_ifs at h <;> simp_all

def couple (G : SimpleGraph V) (H : SimpleGraph W) (u x : V) (v y : W) :
    SimpleGraph (V ⊕ {w : W // w ≠ v}) :=
  (G \ edge u x).map Sum.inl ⊔ (H \ edge v y).map (right u v) ⊔
    edge (.inl x) (right u v y)

/-- One induction constructor per rule, with an injective placement for addition.
Graph.map coalesces duplicate edges in an identification. -/
inductive Built (q : ℕ) : {V : Type} → SimpleGraph V → Prop
  | block : Built q (⊤ : SimpleGraph (Fin (q+1)))
  | add {V W : Type} [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
      (made : Built q G) (f : V → W) (inj : Injective f)
      (pres : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) : Built q H
  | unite {V : Type} {G : SimpleGraph V} (made : Built q G)
      (u v : V) (hne : v ≠ u) (h : ¬ G.Adj u v) : Built q (G.map (foldPair u v hne))
  | join {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
      (first : Built q G) (second : Built q H)
      (u x : V) (v y : W) (hx : G.Adj u x) (hy : H.Adj v y) :
      Built q (couple G H u x v y)

/-- When a legal fold is made, no edge collapses. -/
lemma fold_ne {u v a b : V} (hne : v ≠ u) (h : ¬ G.Adj u v) (hab : G.Adj a b) :
    foldPair u v hne a ≠ foldPair u v hne b := by
  have hn := hab.ne
  have hs := hab.symm
  unfold foldPair
  split_ifs <;> simp <;> grind

/-- A colouring of the deleted-edge graph must identify the two ends. -/
lemma forced {u x : V} (h : ¬ G.Colorable q) (c : V → Fin q)
    (ok : ∀ ⦃a b⦄, (G \ edge u x).Adj a b → c a ≠ c b) : c u = c x := by
  by_contra hn
  apply h
  refine ⟨Coloring.mk c ?_⟩
  intro a b hab
  by_cases e : (edge u x).Adj a b
  · rcases (edge_adj _ _ _ _ |>.mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn
    · exact hn.symm
  exact ok ⟨hab,e⟩

theorem sound (h : Built q G) : ¬ G.Colorable q := by
  induction h with
  | block =>
    rintro ⟨c⟩
    have hc : Injective c := fun a b e => by
      by_contra hn
      exact c.valid (top_adj.mpr hn) e
    simpa using Fintype.card_le_of_injective c hc
  | add _ f _ pres ih =>
    rintro ⟨c⟩
    exact ih ⟨Coloring.mk (c ∘ f) (fun h => c.valid (pres h))⟩
  | unite _ u v hne h ih =>
    rintro ⟨c⟩
    exact ih ⟨Coloring.mk (c ∘ foldPair u v hne)
      (fun e => c.valid (map_adj_apply' e (fold_ne hne h e)))⟩
  | @join V W G H _ _ u x v y hx hy ihG ihH =>
    rintro ⟨c⟩
    have e₁ : c (.inl u) = c (.inl x) :=
      forced ihG (c ∘ Sum.inl) (fun e => c.valid (Or.inl (Or.inl
        (map_adj_apply' e (Sum.inl_injective.ne e.ne)))))
    have e₂ : c (right u v v) = c (right u v y) :=
      forced ihH (c ∘ right u v) (fun e => c.valid (Or.inl (Or.inr
        (map_adj_apply' e ((right_inj u v).ne e.ne)))))
    rw [show right u v v = .inl u by simp [right]] at e₂
    have ne : Sum.inl x ≠ right u v y := by simp [right, hy.ne.symm]
    exact c.valid (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩))
      (e₁.symm.trans e₂)

#check Set.Finite.exists_maximal
#check Function.Embedding.nonempty_iff_card_le
#check Quotient.out_eq
#check Quotient.mk_out
#check SimpleGraph.top_adj
#check Sum.inl_injective
#check Fintype.card_subtype_lt
end
end Arche.Lessons.Astra.ClaimsColouring1.Hajos
