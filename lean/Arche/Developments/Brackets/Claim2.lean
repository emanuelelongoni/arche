import Arche.Lessons.Category.ProductArrows

set_option autoImplicit false

namespace Arche.Developments.Brackets.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.families.regroup.brackets`, stated in "Whose triples are right?".
In Lean `f ≫ g` is first `f`, then `g`. `pairing hP a b` is the `⟨a, b⟩` of the text.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Product)
open Arche.Lessons.Category.ProductArrows (pairing pairing_fst pairing_snd recognise)

universe v u

variable {C : Type u} [Category.{v} C] {X Y Z : C}

/-- Claim `m2`. First part: `P` with `p`, `q` is a product of `X` and `Y`, and `Q` with `r`, `s` is a product
of `P` and `Z`, so `Q` is `(X × Y) × Z`. An arrow `u : S → Q` has the three components `a`, `b`, `c` exactly
if it is `⟨⟨a, b⟩, c⟩`. Second part: `P` with `p`, `q` is a product of `Y` and `Z`, and `Q` with `r`, `s` is
a product of `X` and `P`, so `Q` is `X × (Y × Z)`. Here `u` has to be `⟨a, ⟨b, c⟩⟩`. -/
theorem certificate :
    (∀ {P Q : C} {p : P ⟶ X} {q : P ⟶ Y} {r : Q ⟶ P} {s : Q ⟶ Z} (hP : Product p q) (hQ : Product r s)
      {S : C} (a : S ⟶ X) (b : S ⟶ Y) (c : S ⟶ Z) (u : S ⟶ Q),
      (u ≫ r ≫ p = a ∧ u ≫ r ≫ q = b ∧ u ≫ s = c) ↔ u = pairing hQ (pairing hP a b) c) ∧
    ∀ {P Q : C} {p : P ⟶ Y} {q : P ⟶ Z} {r : Q ⟶ X} {s : Q ⟶ P} (hP : Product p q) (hQ : Product r s)
      {S : C} (a : S ⟶ X) (b : S ⟶ Y) (c : S ⟶ Z) (u : S ⟶ Q),
      (u ≫ r = a ∧ u ≫ s ≫ p = b ∧ u ≫ s ≫ q = c) ↔ u = pairing hQ a (pairing hP b c) := by
  constructor
  · intro P Q p q r s hP hQ S a b c u
    constructor
    · rintro ⟨ha, hb, hc⟩
      exact recognise hQ (recognise hP ((Category.assoc _ _ _).trans ha)
        ((Category.assoc _ _ _).trans hb)) hc
    · rintro rfl
      refine ⟨?_, ?_, pairing_snd hQ _ _⟩
      · rw [← Category.assoc, pairing_fst, pairing_fst]
      · rw [← Category.assoc, pairing_fst, pairing_snd]
  · intro P Q p q r s hP hQ S a b c u
    constructor
    · rintro ⟨ha, hb, hc⟩
      exact recognise hQ ha (recognise hP ((Category.assoc _ _ _).trans hb)
        ((Category.assoc _ _ _).trans hc))
    · rintro rfl
      refine ⟨pairing_fst hQ _ _, ?_, ?_⟩
      · rw [← Category.assoc, pairing_snd, pairing_fst]
      · rw [← Category.assoc, pairing_snd, pairing_snd]

end Arche.Developments.Brackets.Claim2
