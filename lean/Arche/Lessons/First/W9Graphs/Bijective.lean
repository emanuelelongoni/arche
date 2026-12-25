import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic

/-!
# A bijective homomorphism of graphs need not be an isomorphism

A homomorphism may add edges. It is an isomorphism as soon as the numbers of edges are equal.
-/

namespace Arche.Lessons.First.W9Graphs.Bijective

open Finset SimpleGraph

/-- The map `f` is an isomorphism of graphs: bijective, and neighbours in both directions. -/
def IsIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) : Prop :=
  Function.Bijective f ∧ ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)

/-- The refuted claim: a homomorphism of finite graphs that is bijective on the vertices is an
isomorphism. -/
def Claim : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H),
    Function.Bijective f → IsIso f

/-- Every map from the graph with two vertices and no edge to the graph with two vertices and the
edge between them is a homomorphism. -/
def anyMap (f : Bool → Bool) : (⊥ : SimpleGraph Bool) →g (⊤ : SimpleGraph Bool) where
  toFun := f
  map_rel' h := h.elim

/-- None of these maps is an isomorphism: a bijective one has neighbours as values at vertices that
are not neighbours. -/
theorem anyMap_not_iso (f : Bool → Bool) : ¬ IsIso (anyMap f) := by
  rintro ⟨bij, h⟩
  have edge : (⊤ : SimpleGraph Bool).Adj (f false) (f true) :=
    fun e => Bool.false_ne_true (bij.injective e)
  exact (h false true).mpr edge

section WhatIsTrue

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] in
/-- A bijective homomorphism sends different edges to different edges. -/
theorem edges_injective (f : G →g H) (hf : Function.Bijective f) :
    Function.Injective (Sym2.map f) := by
  intro d e
  induction d with | _ x y =>
  induction e with | _ u v =>
  simp only [Sym2.map_mk, Sym2.eq_iff, hf.injective.eq_iff]
  exact id

/-- The images of the edges of `G` are edges of `H`. -/
theorem image_subset [DecidableEq W] (f : G →g H) :
    G.edgeFinset.image (Sym2.map f) ⊆ H.edgeFinset := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := mem_image.mp he
  induction d with | _ x y =>
  simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_mk] at hd ⊢
  exact f.map_adj hd

/-- So `H` has at least as many edges as `G`. -/
theorem card_edges_le (f : G →g H) (hf : Function.Bijective f) :
    #G.edgeFinset ≤ #H.edgeFinset := by
  classical
  rw [← card_image_of_injective _ (edges_injective f hf)]
  exact card_le_card (image_subset f)

/-- If the numbers are equal, every edge of `H` is the image of an edge of `G`, and `f` is an
isomorphism. -/
theorem iso_of_card_eq (f : G →g H) (hf : Function.Bijective f)
    (h : #G.edgeFinset = #H.edgeFinset) : IsIso f := by
  classical
  have all : G.edgeFinset.image (Sym2.map f) = H.edgeFinset :=
    eq_of_subset_of_card_le (image_subset f)
      (by rw [card_image_of_injective _ (edges_injective f hf), h])
  refine ⟨hf, fun x y => ⟨f.map_adj, fun e => ?_⟩⟩
  have mem : Sym2.map f s(x, y) ∈ G.edgeFinset.image (Sym2.map f) := by
    rw [all]; simpa using e
  obtain ⟨d, hd, ed⟩ := mem_image.mp mem
  rw [edges_injective f hf ed] at hd
  simpa using hd

/-- In particular every bijective homomorphism from a finite graph to itself is an isomorphism. -/
theorem iso_of_self (f : G →g G) (hf : Function.Bijective f) : IsIso f :=
  iso_of_card_eq f hf rfl

end WhatIsTrue

/-- The comparison: for groups the inverse map of a bijective homomorphism is a homomorphism,
because a product is the value of an operation. -/
theorem group_inverse {A B : Type*} [Group A] [Group B] (f : A →* B) (g : B → A)
    (gf : ∀ a, g (f a) = a) (fg : ∀ b, f (g b) = b) (x y : B) : g (x * y) = g x * g y := by
  rw [← gf (g x * g y), map_mul, fg, fg]

/-- comb.walks.false-bijective.witness, with "What is true". The claim is false, by the two graphs
with two vertices. A bijective homomorphism of finite graphs does not lower the number of edges; it
is an isomorphism if the numbers are equal, and in particular if both graphs are the same. -/
theorem false_bijective :
    ¬ Claim ∧
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
      [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G →g H), Function.Bijective f →
      #G.edgeFinset ≤ #H.edgeFinset ∧ (#G.edgeFinset = #H.edgeFinset → IsIso f)) ∧
    (∀ (V : Type) [Finite V] (G : SimpleGraph V) (f : G →g G),
      Function.Bijective f → IsIso f) := by
  refine ⟨fun h => ?_, fun V W _ _ G H _ _ f hf => ⟨card_edges_le f hf, iso_of_card_eq f hf⟩,
    fun V _ G f hf => ?_⟩
  · exact anyMap_not_iso id (h _ _ _ _ (anyMap id) Function.bijective_id)
  · classical
    have := Fintype.ofFinite V
    exact iso_of_self f hf

end Arche.Lessons.First.W9Graphs.Bijective
