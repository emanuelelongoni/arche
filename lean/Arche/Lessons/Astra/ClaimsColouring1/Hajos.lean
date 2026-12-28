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
    · exact Ne.symm hn
  exact ok ⟨hab,e⟩

theorem sound (h : Built q G) : ¬ G.Colorable q := by
  induction h with
  | block =>
    rintro ⟨c⟩
    have hc : Injective c := fun a b e => by
      by_contra hn
      exact c.valid ((top_adj _ _).mpr hn) e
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
      forced ihG (c ∘ Sum.inl) (fun ⦃_ _⦄ e => c.valid (Or.inl (Or.inl
        (map_adj_apply' e (Sum.inl_injective.ne e.ne)))))
    have e₂ : c (right u v v) = c (right u v y) :=
      forced ihH (c ∘ right u v) (fun ⦃_ _⦄ e => c.valid (Or.inl (Or.inr
        (map_adj_apply' e ((right_inj u v).ne e.ne)))))
    rw [show right u v v = .inl u by simp [right]] at e₂
    have ne : Sum.inl x ≠ right u v y := by simp [right, hy.ne.symm]
    exact c.valid (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩))
      (e₁.symm.trans e₂)

/-- Realise a homomorphism by uniting just one pair of non-neighbours
at a time, then adding any remaining vertices and edges. -/
lemma foldFibres {V : Type} {G : SimpleGraph V} [Finite V] [Finite W] (h : Built q G) (f : V → W)
    (pres : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) : Built q H := by
  by_cases inj : Injective f
  · exact h.add f inj pres
  unfold Injective at inj
  push Not at inj
  obtain ⟨u,v,e,ne⟩ := inj
  have miss : ¬ G.Adj u v := fun huv => (pres huv).ne e
  have eq (a : V) : f (foldPair u v ne.symm a).val = f a := by
    unfold foldPair
    split <;> simp_all
  apply foldFibres (h.unite u v ne.symm miss) (fun x => f x.val)
  intro x y he
  obtain ⟨_, a,b,hab,rfl,rfl⟩ := (map_adj' _ _ _ _).mp he
  rw [eq, eq]
  exact pres hab
termination_by Nat.card V
decreasing_by
  let _ := Fintype.ofFinite V
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := u) (fun h => h rfl)

/-- With transitive nonadjacency the classes either colour the graph
or give a block by taking representatives. -/
lemma classes [Finite V] (hard : ¬ G.Colorable q)
    (tr : ∀ a b c, ¬ G.Adj a b → ¬ G.Adj b c → ¬ G.Adj a c) :
    Built q G := by
  let s : Setoid V := ⟨fun a b => ¬ G.Adj a b,
    ⟨fun a => fun e => e.ne rfl, fun h e => h e.symm, fun h k => tr _ _ _ h k⟩⟩
  let _ := Fintype.ofFinite (Quotient s)
  have many : q < Fintype.card (Quotient s) := by
    by_contra! h
    obtain ⟨i⟩ := (Function.Embedding.nonempty_iff_card_le (α := Quotient s)
      (β := Fin q)).mpr (by simpa using h)
    apply hard
    refine ⟨Coloring.mk (fun a => i (Quotient.mk s a)) ?_⟩
    intro a b hab he
    exact (show ¬ G.Adj a b from Quotient.exact (i.injective he)) hab
  obtain ⟨j⟩ := (Function.Embedding.nonempty_iff_card_le (α := Fin (q+1))
    (β := Quotient s)).mpr (by simpa using Nat.succ_le_of_lt many)
  have back (a : Fin (q+1)) : Quotient.mk s (j a).out = j a := Quotient.out_eq _
  have inj : Injective (fun a => (j a).out) := by
    intro a b e
    apply j.injective
    simpa only [back] using congrArg (Quotient.mk s) e
  apply Built.add Built.block _ inj
  intro a b hab
  by_contra hn
  have he : Quotient.mk s (j a).out = Quotient.mk s (j b).out := Quotient.sound hn
  rw [back, back] at he
  exact hab.ne (j.injective he)

/-- Couple the two augmented copies and identify each vertex with its copy. -/
lemma glue [Finite V] {x y z : V} (hx : x ≠ y) (hz : z ≠ y) (edgeXZ : G.Adj x z)
    (first : Built q (G ⊔ edge y x)) (second : Built q (G ⊔ edge y z)) : Built q G := by
  have added {a : V} (h : a ≠ y) : (G ⊔ edge y a).Adj y a :=
    Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩, h.symm⟩)
  have coupled := Built.join first second y x y z (added hx) (added hz)
  let f : V ⊕ {v : V // v ≠ y} → V := Sum.elim id Subtype.val
  have back (a : V) : f (right y y a) = a := by
    unfold right
    split <;> simp_all [f]
  apply foldFibres coupled f
  intro a b hab
  rcases hab with (h|h)|h
  · obtain ⟨_,u,v,huv,rfl,rfl⟩ := h
    exact huv.1.resolve_right huv.2
  · obtain ⟨_,u,v,huv,rfl,rfl⟩ := h
    rw [back, back]
    exact huv.1.resolve_right huv.2
  · rcases ((edge_adj _ _ _ _).mp h).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [back]
      exact edgeXZ
    · rw [back]
      exact edgeXZ.symm

theorem certificate [Finite V] (G : SimpleGraph V) (q : ℕ) (_hq : 1 ≤ q) :
    ¬ G.Colorable q ↔ Built q G := by
  refine ⟨?_, sound⟩
  intro hard
  by_contra fail
  let bad : Set (SimpleGraph V) := {H | ¬ H.Colorable q ∧ ¬ Built q H}
  obtain ⟨H, ⟨hc, hn⟩, hm⟩ := (Set.toFinite bad).exists_maximal ⟨G,hard,fail⟩
  have extra (a b : V) (hne : a ≠ b) (missing : ¬ H.Adj a b) :
      Built q (H ⊔ edge a b) := by
    by_contra h
    have le : H ≤ H ⊔ edge a b := le_sup_left
    have rev : H ⊔ edge a b ≤ H := hm ⟨fun col => hc (col.mono_left le), h⟩ le
    exact missing (rev (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩, hne⟩)))
  apply hn
  by_cases tr : ∀ a b c, ¬ H.Adj a b → ¬ H.Adj b c → ¬ H.Adj a c
  · exact classes hc tr
  push Not at tr
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := tr
  have hx : x ≠ y := by rintro rfl; exact hyz hxz
  have hz : z ≠ y := by rintro rfl; exact hxy hxz
  exact glue hx hz hxz (extra y x hx.symm (fun e => hxy e.symm)) (extra y z hz.symm hyz)

end
end Arche.Lessons.Astra.ClaimsColouring1.Hajos
