import Mathlib.Order.Setoid.Basic
import Mathlib.SetTheory.Cardinal.NatCard

set_option autoImplicit false

namespace Arche.Developments.ProductByArrows.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.products.comparison.known-by-arrows`, stated in the
section "What does it know of its factors?".

Sets are types, and `Nat.card P = 6` says that `P` has exactly six elements (`Nat.card` is 0 for an
infinite type).
-/

/-- `P` with `p` and `q` is a product of the sets `X` and `Y`: for every `x` and every `y` there is
exactly one element of `P` with `p = x` and `q = y`. -/
def IsProduct {P X Y : Type*} (p : P → X) (q : P → Y) : Prop :=
  ∀ (x : X) (y : Y), ∃! e : P, p e = x ∧ q e = y

/-- Having the same value of `p`, as an equivalence relation on `P`. -/
def sameValue {P X : Type*} (p : P → X) : Setoid P where
  r e f := p e = p f
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

theorem product_of_card {P X Y : Type*} (hP : Nat.card P ≠ 0)
    (h : Nat.card P = Nat.card X * Nat.card Y) :
    ∃ (p : P → X) (q : P → Y), IsProduct p q := by
  have : Finite P := Nat.finite_of_card_ne_zero hP
  have : Finite X := Nat.finite_of_card_ne_zero fun e => hP (by rw [h, e, Nat.zero_mul])
  have : Finite Y := Nat.finite_of_card_ne_zero fun e => hP (by rw [h, e, Nat.mul_zero])
  obtain ⟨f⟩ : Nonempty (P ≃ X × Y) := Finite.card_eq.1 (by rw [h, Nat.card_prod])
  refine ⟨fun e => (f e).1, fun e => (f e).2, fun x y => ⟨f.symm (x, y), by simp, ?_⟩⟩
  rintro e ⟨h1, h2⟩
  exact f.injective (by rw [f.apply_symm_apply]; exact Prod.ext h1 h2)

/-- The claim `m5`. -/
theorem certificate :
    -- a set with six elements is, with suitable maps, a product of any two sets with 2 and 3
    -- elements, and also of any two sets with 1 and 6 elements
    (∀ P : Type*, Nat.card P = 6 →
      (∀ X Y : Type*, Nat.card X = 2 → Nat.card Y = 3 →
        ∃ (p : P → X) (q : P → Y), IsProduct p q) ∧
      (∀ X Y : Type*, Nat.card X = 1 → Nat.card Y = 6 →
        ∃ (p : P → X) (q : P → Y), IsProduct p q)) ∧
    -- let `P` with `p`, `q` be a product of `X` and `Y`
    (∀ (P X Y : Type*) (p : P → X) (q : P → Y), IsProduct p q →
      -- if `Y` is not empty, `p` is onto, and sending a class of elements with the same value of
      -- `p` to this value is a (well defined) bijection from the classes to `X`
      (Nonempty Y → (∀ x, ∃ e, p e = x) ∧
        ∃ f : Quotient (sameValue p) → X,
          (∀ e : P, f (Quotient.mk (sameValue p) e) = p e) ∧ Function.Bijective f) ∧
      -- if `Y` is empty, `P` is empty
      (IsEmpty Y → IsEmpty P)) := by
  refine ⟨fun P hP => ⟨fun X Y hX hY => ?_, fun X Y hX hY => ?_⟩,
    fun P X Y p q h => ⟨fun ⟨y⟩ => ?_, fun hY => ⟨fun e => hY.false (q e)⟩⟩⟩
  · exact product_of_card (by omega) (by rw [hP, hX, hY])
  · exact product_of_card (by omega) (by rw [hP, hX, hY])
  · have onto : ∀ x, ∃ e, p e = x := fun x =>
      let ⟨e, he, _⟩ := h x y
      ⟨e, he.1⟩
    refine ⟨onto, Quotient.lift p fun _ _ hef => hef, fun _ => rfl, ?_, fun x => ?_⟩
    · intro c d
      induction c using Quotient.inductionOn
      induction d using Quotient.inductionOn
      exact fun hcd => Quotient.sound hcd
    · obtain ⟨e, he⟩ := onto x
      exact ⟨Quotient.mk _ e, he⟩

end Arche.Developments.ProductByArrows.Claim5
