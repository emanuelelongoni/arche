import Arche.Lessons.Category.ProductArrows

set_option autoImplicit false

namespace Arche.Developments.Brackets.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.families.regroup.brackets`, stated in the pauses "Does it matter
who is first?" and "Take X = Y". In Lean `f ≫ g` is first `f`, then `g`. `pairing hP a b` is `⟨a, b⟩`, and
`times hP hQ f g` is `f × g` from the product `hP` to the product `hQ`.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Product)
open Arche.Lessons.Category.ProductArrows (pairing pairing_fst pairing_snd recognise times interchange)

universe v u w

/-- Claim `m3`. First part: `P`, `A`, `B`, `Q` are products of `X` and `Y`, of `X'` and `Y`, of `X` and `Y'`,
and of `X'` and `Y'`. First `f × 1` and then `1 × g` is `f × g`, and so is first `1 × g` and then `f × 1`.
Second part: for a product `P` of `X` and `X` the exchange `w = ⟨q, p⟩` is an isomorphism, `p ∘ w = q` and
`q ∘ w = p`, and no other arrow satisfies both equations. Third part: if a set `X` has two different
elements, then `w` is not the identity, whichever product of `X` and `X` is taken. -/
theorem certificate {C : Type u} [Category.{v} C] :
    (∀ {X X' Y Y' P A B Q : C} {p : P ⟶ X} {q : P ⟶ Y} {a : A ⟶ X'} {a' : A ⟶ Y} {b : B ⟶ X} {b' : B ⟶ Y'}
      {r : Q ⟶ X'} {s : Q ⟶ Y'} (hP : Product p q) (hA : Product a a') (hB : Product b b')
      (hQ : Product r s) (f : X ⟶ X') (g : Y ⟶ Y'),
      times hP hA f (𝟙 Y) ≫ times hA hQ (𝟙 X') g = times hP hQ f g ∧
      times hP hB (𝟙 X) g ≫ times hB hQ f (𝟙 Y') = times hP hQ f g) ∧
    (∀ {X P : C} {p q : P ⟶ X} (hP : Product p q),
      IsIso (pairing hP q p) ∧ pairing hP q p ≫ p = q ∧ pairing hP q p ≫ q = p ∧
      ∀ w : P ⟶ P, w ≫ p = q → w ≫ q = p → w = pairing hP q p) ∧
    ∀ {X P : Type w} {p q : P ⟶ X} (hP : Product p q), (∃ x y : X, x ≠ y) → pairing hP q p ≠ 𝟙 P := by
  refine ⟨fun hP hA hB hQ f g => ⟨?_, ?_⟩, fun {X P p q} hP => ?_, fun {X P p q} hP ⟨x, y, ne⟩ same => ?_⟩
  · rw [(interchange hP).2.1 hA hQ, Category.comp_id, Category.id_comp]
  · rw [(interchange hP).2.1 hB hQ, Category.comp_id, Category.id_comp]
  · have one := pairing_fst hP q p
    have two := pairing_snd hP q p
    -- Twice exchanged, each component is where it was.
    have twice : pairing hP q p ≫ pairing hP q p = 𝟙 P := by
      refine (hP P p q).unique ⟨?_, ?_⟩ ⟨Category.id_comp p, Category.id_comp q⟩
      · rw [Category.assoc, one, two]
      · rw [Category.assoc, two, one]
    exact ⟨⟨_, twice, twice⟩, one, two, fun w h₁ h₂ => recognise hP h₁ h₂⟩
  · -- If `w` is the identity, both projections are equal. But some point has the components `x` and `y`.
    have equal : p = q := by
      have h := pairing_fst hP q p
      rwa [same, Category.id_comp] at h
    obtain ⟨z, ⟨hx, hy⟩, _⟩ := hP PUnit.{w + 1} (↾fun _ => x) (↾fun _ => y)
    rw [equal] at hx
    exact ne (types_congr_hom (hx.symm.trans hy) PUnit.unit)

end Arche.Developments.Brackets.Claim3
