import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# Colourings are homomorphisms to a complete graph

Two consequences: the chromatic number grows along homomorphisms, and it is at least the number of
vertices of a clique.
-/

namespace Arche.Lessons.First.W9Graphs.ColourMap

open Finset SimpleGraph

variable {V W : Type*}

/-- A colouring: neighbours have different colours. -/
def IsColouring {α : Type*} (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ x y, G.Adj x y → c x ≠ c y

/-- A homomorphism sends neighbours to neighbours. -/
def IsHom (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ x y, G.Adj x y → H.Adj (f x) (f y)

/-- The complete graph with the vertices `1, …, q`. -/
abbrev K (q : ℕ) : SimpleGraph (Fin q) := ⊤

/-- Step 1. The colourings with `q` colours are exactly the homomorphisms to `K_q`: in `K_q` the
word "different" means the same as "neighbours". -/
theorem colouring_iff_hom (G : SimpleGraph V) (q : ℕ) (c : V → Fin q) :
    IsColouring G c ↔ IsHom G (K q) c :=
  forall₃_congr fun _ _ _ => (top_adj _ _).symm

/-- The composition of two homomorphisms: neighbours go to neighbours and then again to
neighbours. -/
theorem IsHom.comp {U : Type*} {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    {g : V → W} {f : U → V} (hg : IsHom G H g) (hf : IsHom F G f) : IsHom F H (g ∘ f) :=
  fun x y h => hg _ _ (hf x y h)

/-- The least number of colours for which there is a colouring. -/
noncomputable def chi (G : SimpleGraph V) : ℕ := sInf {q | ∃ c : V → Fin q, IsColouring G c}

theorem chi_le {G : SimpleGraph V} {q : ℕ} (c : V → Fin q) (hc : IsColouring G c) : chi G ≤ q :=
  Nat.sInf_le ⟨c, hc⟩

/-- A finite graph has a colouring with `χ(G)` colours, since its vertices can get different
colours. -/
theorem exists_colouring [Finite V] (G : SimpleGraph V) :
    ∃ c : V → Fin (chi G), IsColouring G c := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  exact Nat.sInf_mem (s := {q | ∃ c : V → Fin q, IsColouring G c})
    ⟨n, e, fun x y h he => h.ne (e.injective he)⟩

/-- This is Mathlib's chromatic number. -/
theorem chi_eq [Finite V] (G : SimpleGraph V) : (chi G : ℕ∞) = G.chromaticNumber := by
  apply le_antisymm
  · obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
    have fin : G.chromaticNumber ≠ ⊤ :=
      chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_chromaticNumber_of_fintype⟩
    rw [← ENat.natCast_toNat fin]
    exact Nat.cast_le.mpr (chi_le c fun _ _ h => c.valid h)
  · obtain ⟨c, hc⟩ := exists_colouring G
    exact chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk c fun h => hc _ _ h⟩

/-- Step 2. A homomorphism `G → H` gives `χ(G) ≤ χ(H)`. If `H` has no vertex, then `G` has none, and
the empty composition is a colouring with no colour. -/
theorem chi_mono [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : IsHom G H f) : chi G ≤ chi H := by
  obtain ⟨c, hc⟩ := exists_colouring H
  have toK : IsHom H (K (chi H)) c := (colouring_iff_hom H _ c).mp hc
  exact chi_le (c ∘ f) ((colouring_iff_hom G _ _).mpr (toK.comp hf))

/-- In `K_ω` any two different vertices are neighbours, so `χ(K_ω) = ω`. -/
theorem chi_complete (w : ℕ) : chi (K w) = w := by
  apply le_antisymm (chi_le id fun x y h => h.ne)
  obtain ⟨c, hc⟩ := exists_colouring (K w)
  have inj : Function.Injective c := fun x y e => by
    by_contra ne
    exact hc x y ((top_adj x y).mpr ne) e
  simpa using Fintype.card_le_of_injective c inj

/-- Step 3. `ω(G) ≤ χ(G)`: the numbering of a largest clique is a homomorphism `K_ω → G`. -/
theorem clique_le_chi [Finite V] (G : SimpleGraph V) : G.cliqueNum ≤ chi G := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  let number : Fin G.cliqueNum ≃ s := (s.equivFinOfCardEq hs.card_eq).symm
  have hom : IsHom (K G.cliqueNum) G (fun i => (number i : V)) := by
    intro i j h
    refine hs.isClique (number i).2 (number j).2 fun e => h.ne ?_
    exact number.injective (Subtype.ext e)
  calc G.cliqueNum = chi (K G.cliqueNum) := (chi_complete _).symm
    _ ≤ chi G := chi_mono _ hom

/-- comb.walks.colour-map.proof, the parts (a), (b) and (c). -/
theorem colour_map [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (∀ q : ℕ, 1 ≤ q → ∀ c : V → Fin q, IsColouring G c ↔ IsHom G (K q) c) ∧
    ((∃ f : V → W, IsHom G H f) → G.chromaticNumber ≤ H.chromaticNumber) ∧
    (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := by
  refine ⟨fun q _ c => colouring_iff_hom G q c, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    rw [← chi_eq, ← chi_eq]
    exact Nat.cast_le.mpr (chi_mono f hf)
  · rw [← chi_eq]
    exact Nat.cast_le.mpr (clique_le_chi G)

end Arche.Lessons.First.W9Graphs.ColourMap
