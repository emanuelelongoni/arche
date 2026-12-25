import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace Arche.Developments.NoBestClock.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.universal.best-quotient.no-best-clock`, stated in "every other
equation that is to hold for all elements".
-/

/-- A word in the letters `L` and their inverses: `(x, true)` is the letter `x`, and `(x, false)` is its
inverse. -/
abbrev Word (L : Type*) : Type _ := List (L × Bool)

/-- The value of a word in a group, if the letter `x` has the value `a x`: the product of the values. -/
def value {L G : Type*} [Group G] (a : L → G) (w : Word L) : G :=
  (w.map fun p => if p.2 then a p.1 else (a p.1)⁻¹).prod

/-- The equation `w = e` holds in `G` for all values of the letters. -/
def Holds {L : Type*} (w : Word L) (G : Type*) [Group G] : Prop := ∀ a : L → G, value a w = 1

/-- A homomorphism sends the value of a word to the value of the word. -/
theorem map_value {L G H : Type*} [Group G] [Group H] (f : G →* H) (a : L → G) (w : Word L) :
    f (value a w) = value (fun x => f (a x)) w := by
  rw [value, value, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  cases h : p.2 <;> simp [h]

/-- The claim `m2`. -/
theorem certificate {L : Type*} (w : Word L) :
    -- the subgroups
    (∀ (G : Type*) [Group G], Holds w G → ∀ H : Subgroup G, Holds w H) ∧
    -- the products of all families, finite, infinite or empty
    (∀ (J : Type*) (G : J → Type*) [∀ j, Group (G j)], (∀ j, Holds w (G j)) → Holds w (∀ j, G j)) ∧
    -- the two equations of the text are of this kind: `x⁶ = e`, and `xy = yx`, that is `xyx⁻¹y⁻¹ = e`
    ∀ (G : Type*) [Group G],
      (Holds (List.replicate 6 ((), true)) G ↔ ∀ x : G, x ^ 6 = 1) ∧
      (Holds [(false, true), (true, true), (false, false), (true, false)] G ↔
        ∀ x y : G, x * y = y * x) := by
  refine ⟨fun G _ h H a => H.subtype_injective ?_, fun J G _ h a => funext fun j => ?_,
    fun G _ => ⟨⟨fun h x => ?_, fun h a => ?_⟩, fun h x y => ?_, fun h a => ?_⟩⟩
  · rw [map_value, map_one]
    exact h _
  · exact (map_value (Pi.evalMonoidHom G j) a w).trans (h j _)
  · simpa [value, pow_succ, mul_assoc] using h fun _ => x
  · simpa [value, pow_succ, mul_assoc] using h (a ())
  · have e := h fun b => if b then y else x
    simp only [value, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ite_true, mul_one,
      Bool.false_eq_true, ite_false] at e
    rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e
    exact e
  · simp only [value, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ite_true, mul_one,
      Bool.false_eq_true, ite_false]
    rw [← mul_assoc, h (a false)]
    group

end Arche.Developments.NoBestClock.Claim2
