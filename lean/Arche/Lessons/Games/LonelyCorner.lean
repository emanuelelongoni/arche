import Mathlib
namespace Arche.Lessons.Games.LonelyCorner
abbrev Cell := Fin 8 × Fin 8
def adjacent (p q : Cell) : Prop :=
  Nat.dist p.1 q.1 + Nat.dist p.2 q.2 = 1
instance (p q : Cell) : Decidable (adjacent p q) := by unfold adjacent; infer_instance

def leftOver : Finset Cell :=
  Finset.univ \ {(1,0),(0,1),(7,7),(6,6)}

def black (p : Cell) : Bool := (p.1.val + p.2.val) % 2 == 0

def tiled (s : Finset Cell) : Prop :=
  ∃ mate : Cell → Cell, ∀ p ∈ s,
    mate p ∈ s ∧ adjacent p (mate p) ∧ mate (mate p) = p

/-- comb.games.false-colours.witness. The two neighbours of (0,0) are gone. -/
theorem lonely :
    (leftOver.filter fun p => black p).card = 30 ∧
    (leftOver.filter fun p => !black p).card = 30 ∧ ¬ tiled leftOver := by
  have counts : (leftOver.filter fun p => black p).card = 30 ∧
      (leftOver.filter fun p => !black p).card = 30 := by decide
  have isolated : ∀ q : Cell, q ∈ leftOver → ¬ adjacent (0,0) q := by decide
  refine ⟨counts.1, counts.2, ?_⟩
  rintro ⟨m, hm⟩
  obtain ⟨h, e, _⟩ := hm (0,0) (by decide)
  exact isolated _ h e

-- A domino tiling pairs each remaining white square bijectively
-- with one of its remaining black neighbours.
def criterion := ∀ (W B : Type) [Fintype W] [Fintype B] [DecidableEq B]
    (neighbours : W → Finset B),
    (∃ f : W → B, Function.Bijective f ∧ ∀ x, f x ∈ neighbours x) ↔
      Fintype.card W = Fintype.card B ∧
        ∀ s : Finset W, s.card ≤ (s.biUnion neighbours).card

/-- comb.games.false-colours.witness, the concluding Hall criterion. -/
theorem hall : criterion := by
  intro W B _ _ _ neighbours
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨f,b,h⟩
    exact ⟨Fintype.card_of_bijective b,f,b.1,h⟩
  · rintro ⟨e,f,i,h⟩
    exact ⟨f,(Fintype.bijective_iff_injective_and_card f).mpr ⟨i,e⟩,h⟩
end Arche.Lessons.Games.LonelyCorner
