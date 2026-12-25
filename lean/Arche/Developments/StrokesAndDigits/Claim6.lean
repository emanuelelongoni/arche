import Arche.Developments.StrokesAndDigits.Claim4

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.logic.objects.univalence.strokes-and-digits`, the problem "How
many ways?". The small world is the groupoid `World` of `Claim4`; `p ≫ q` is first `p`, then `q`.
-/

namespace Arche.Developments.StrokesAndDigits.Claim6
open CategoryTheory Claim4

/-- For a fixed `q` each `r` is `p ≫ q` for exactly one `p`, namely `r ≫ q⁻¹`. -/
theorem solve {X Y Z : World} (q : Y ⟶ Z) (r : X ⟶ Z) : ∃! p : X ⟶ Y, p ≫ q = r := by
  refine ⟨r ≫ Groupoid.inv q, ?_, fun p hp => ?_⟩
  · change (r ≫ Groupoid.inv q) ≫ q = r
    rw [Category.assoc, Groupoid.inv_comp, Category.comp_id]
  · rw [← hp, Category.assoc, Groupoid.comp_inv, Category.comp_id]

/-- The set `{1, 2, 3}` -/
abbrev S : Set ℕ := {1, 2, 3}

/-- Its elements -/
def one : S := ⟨1, .inl rfl⟩
/-- The second element -/
def two : S := ⟨2, .inr (.inl rfl)⟩
/-- The third element -/
def three : S := ⟨3, .inr (.inr rfl)⟩

/-- The claim `m6`. -/
theorem certificate :
    -- the numbers of bijections
    (Nat.card (thing {1, 2, 3} ⟶ thing {4, 5, 6}) = 6 ∧
      Nat.card (thing {1, 2} ⟶ thing {1, 2, 3}) = 0 ∧ Nat.card (thing ∅ ⟶ thing ∅) = 1) ∧
    -- for a fixed `q` each `r` is `p ≫ q` for exactly one `p`; for the sets of the problem, and for
    -- all sets
    ((∀ q r : thing {1, 2, 3} ⟶ thing {4, 5, 6},
        ∃! p : thing {1, 2, 3} ⟶ thing {1, 2, 3}, p ≫ q = r) ∧
      ∀ (X Y : World) (q r : X ⟶ Y), ∃! p : X ⟶ X, p ≫ q = r) ∧
    -- `p` exchanges 1 and 2, `p'` exchanges 2 and 3; first `p` and then `p'` takes 1 to 3, the other
    -- order takes 1 to 2
    (∃ p p' : S ≃ S, (p one = two ∧ p two = one ∧ p three = three) ∧
      (p' one = one ∧ p' two = three ∧ p' three = two) ∧
      (show S ≃ S from (show thing S ⟶ thing S from p) ≫ (show thing S ⟶ thing S from p')) one
        = three ∧
      (show S ≃ S from (show thing S ⟶ thing S from p') ≫ (show thing S ⟶ thing S from p)) one
        = two ∧
      (show thing S ⟶ thing S from p) ≫ (show thing S ⟶ thing S from p') ≠
        (show thing S ⟶ thing S from p') ≫ (show thing S ⟶ thing S from p)) := by
  have c3 : ({1, 2, 3} : Set ℕ).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨1, 2, 3, by decide, by decide, by decide, rfl⟩
  have c3' : ({4, 5, 6} : Set ℕ).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨4, 5, 6, by decide, by decide, by decide, rfl⟩
  have c2 : ({1, 2} : Set ℕ).ncard = 2 := Set.ncard_pair (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun q r => solve q r, fun _ _ q r => solve q r⟩, ?_⟩
  · obtain ⟨q⟩ := exists_arrow {1, 2, 3} {4, 5, 6} (Set.toFinite _) (Set.toFinite _)
      (c3.trans c3'.symm)
    rw [card_arrows _ _ q (Set.toFinite _), c3]; rfl
  · have := no_arrow {1, 2} {1, 2, 3} (by rw [c2, c3]; decide)
    exact Nat.card_of_isEmpty
  · rw [card_arrows _ _ (Equiv.refl _) Set.finite_empty, Set.ncard_empty]; rfl
  · have h12 : one ≠ two := fun h => absurd (congrArg Subtype.val h) (by decide)
    have h13 : one ≠ three := fun h => absurd (congrArg Subtype.val h) (by decide)
    have h23 : two ≠ three := fun h => absurd (congrArg Subtype.val h) (by decide)
    let p : S ≃ S := Equiv.swap one two
    let p' : S ≃ S := Equiv.swap two three
    have p1 : p one = two := Equiv.swap_apply_left _ _
    have p2 : p two = one := Equiv.swap_apply_right _ _
    have q1 : p' one = one := Equiv.swap_apply_of_ne_of_ne h12 h13
    have q2 : p' two = three := Equiv.swap_apply_left _ _
    have a : p' (p one) = three := by rw [p1, q2]
    have b : p (p' one) = two := by rw [q1, p1]
    refine ⟨p, p', ⟨p1, p2, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm⟩,
      ⟨q1, q2, Equiv.swap_apply_right _ _⟩, a, b, fun h => h23 ?_⟩
    exact b.symm.trans ((congrArg (fun e : S ≃ S => e one) h).symm.trans a)

end Arche.Developments.StrokesAndDigits.Claim6
