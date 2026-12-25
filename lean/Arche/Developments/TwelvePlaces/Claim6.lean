import Arche.Lessons.Category.ProductExamples

set_option autoImplicit false

namespace Arche.Developments.TwelvePlaces.Claim6

/-!
Certificate for the claim `m6` of `dev.cat.product-examples.slice.twelve-places`, stated in the answer to "No
room side by side". `AtMostTwo` is the category of the sets with at most two elements, with all maps: an
object is a set that has a one-to-one map to `{0, 1}`. The proofs count maps, as the text does.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Product Coproduct)
open Arche.Lessons.Category.ConcreteCategories (Arrow)
open Arche.Lessons.Category.ProductExamples (AtMostTwo pair_function)

universe u

/-- A map between two of these sets, as an arrow. -/
def arrow {X Y : AtMostTwo.{u}} (f : X.1 → Y.1) : X ⟶ Y := (⟨f, trivial⟩ : Arrow _ X Y)

/-- The map of an arrow. -/
def map {X Y : AtMostTwo.{u}} (f : X ⟶ Y) : X.1 → Y.1 := Arrow.fn f

theorem arrow_eq {X Y : AtMostTwo.{u}} {f g : X ⟶ Y} (h : map f = map g) : f = g := Arrow.eq (congrFun h)

instance (X : AtMostTwo.{u}) : Finite X.1 := Finite.of_injective _ X.2.choose_spec

theorem card_le (X : AtMostTwo.{u}) : Nat.card X.1 ≤ 2 := by
  simpa using Nat.card_le_card_of_injective _ X.2.choose_spec

/-- The set `{0, 1}`. -/
def zeroOne : AtMostTwo.{u} := ⟨ULift (Fin 2), ULift.down, ULift.down_injective⟩

/-- A set with one element. -/
def point : AtMostTwo.{u} := ⟨PUnit, fun _ => 0, fun _ _ _ => rfl⟩

/-- A product has as many elements as there are pairs: count the maps from a set with one element. -/
theorem product_card {X Y Q : AtMostTwo.{u}} {p : Q ⟶ X} {q : Q ⟶ Y} (h : Product p q) :
    Nat.card Q.1 = Nat.card X.1 * Nat.card Y.1 := by
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective (fun z => (map p z, map q z)) ⟨fun y z e => ?_, ?_⟩)
  · have same := (h point (arrow fun _ => map p z) (arrow fun _ => map q z)).unique
      (y₁ := arrow fun _ => y) (y₂ := arrow fun _ => z)
      ⟨arrow_eq (funext fun _ => congrArg Prod.fst e), arrow_eq (funext fun _ => congrArg Prod.snd e)⟩
      ⟨rfl, rfl⟩
    exact congrFun (congrArg map same) PUnit.unit
  · rintro ⟨x, y⟩
    obtain ⟨m, ⟨one, two⟩, _⟩ := h point (arrow fun _ => x) (arrow fun _ => y)
    exact ⟨map m PUnit.unit, Prod.ext (congrFun (congrArg map one) PUnit.unit)
      (congrFun (congrArg map two) PUnit.unit)⟩

/-- The set of pairs, if it has at most two elements. -/
def pairSet (X Y : AtMostTwo.{u}) (small : ∃ c : X.1 × Y.1 → Fin 2, Function.Injective c) : AtMostTwo.{u} :=
  ⟨X.1 × Y.1, small⟩

/-- If the set of pairs belongs to the category, it is a product. -/
theorem pairs {X Y : AtMostTwo.{u}} (small : ∃ c : X.1 × Y.1 → Fin 2, Function.Injective c) :
    Product (arrow Prod.fst : pairSet X Y small ⟶ X) (arrow Prod.snd : pairSet X Y small ⟶ Y) := by
  intro S a b
  obtain ⟨m, ⟨one, two⟩, only⟩ := pair_function (map a) (map b)
  exact ⟨arrow m, ⟨arrow_eq one, arrow_eq two⟩, fun n hn =>
    arrow_eq (only _ ⟨congrArg map hn.1, congrArg map hn.2⟩)⟩

/-- Two sets with two elements each have no sum: `16` pairs of maps to `{0, 1}` are too many. -/
theorem no_sum {X Y : AtMostTwo.{u}} (hX : Nat.card X.1 = 2) (hY : Nat.card Y.1 = 2) {S : AtMostTwo.{u}}
    (i : X ⟶ S) (j : Y ⟶ S) : ¬ Coproduct i j := by
  intro h
  let B : AtMostTwo.{u} := zeroOne
  have hB : Nat.card B.1 = 2 := by simp [B, zeroOne]
  have onto : Function.Surjective fun f : S.1 → B.1 => (f ∘ map i, f ∘ map j) := by
    rintro ⟨a, b⟩
    obtain ⟨m, ⟨one, two⟩, _⟩ := h B (arrow a) (arrow b)
    exact ⟨map m, Prod.ext (congrArg map one) (congrArg map two)⟩
  have count := Nat.card_le_card_of_surjective _ onto
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, hX, hY, hB] at count
  have few : 2 ^ Nat.card S.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (card_le S)
  omega

/-- Claim `m6`. Any two sets with two elements each, `{0, 1}` with itself in particular, have no sum. Two
objects have a product exactly if they do not both have two elements, and then the set of pairs belongs to
the category and is a product. -/
theorem certificate :
    (¬ ∃ (S : AtMostTwo.{u}) (i j : zeroOne ⟶ S), Coproduct i j) ∧
    (∀ X Y : AtMostTwo.{u}, Nat.card X.1 = 2 → Nat.card Y.1 = 2 →
      ¬ ∃ (S : AtMostTwo.{u}) (i : X ⟶ S) (j : Y ⟶ S), Coproduct i j) ∧
    ∀ X Y : AtMostTwo.{u},
      ((∃ (Q : AtMostTwo.{u}) (p : Q ⟶ X) (q : Q ⟶ Y), Product p q) ↔
        ¬ (Nat.card X.1 = 2 ∧ Nat.card Y.1 = 2)) ∧
      (¬ (Nat.card X.1 = 2 ∧ Nat.card Y.1 = 2) →
        ∃ small : ∃ c : X.1 × Y.1 → Fin 2, Function.Injective c,
          Product (arrow Prod.fst : pairSet X Y small ⟶ X) (arrow Prod.snd : pairSet X Y small ⟶ Y)) := by
  have two : Nat.card (zeroOne : AtMostTwo.{u}).1 = 2 := by simp [zeroOne]
  have room (X Y : AtMostTwo.{u}) (h : ¬ (Nat.card X.1 = 2 ∧ Nat.card Y.1 = 2)) :
      ∃ c : X.1 × Y.1 → Fin 2, Function.Injective c := by
    have hX := card_le X
    have hY := card_le Y
    have small : Nat.card (X.1 × Y.1) ≤ 2 := by
      rw [Nat.card_prod]
      generalize Nat.card X.1 = m at *
      generalize Nat.card Y.1 = n at *
      interval_cases m <;> interval_cases n <;> simp_all
    exact ⟨fun z => Fin.castLE small (Finite.equivFin _ z),
      (Fin.castLE_injective small).comp (Finite.equivFin _).injective⟩
  refine ⟨fun ⟨S, i, j, h⟩ => no_sum two two i j h, fun X Y hX hY ⟨S, i, j, h⟩ => no_sum hX hY i j h,
    fun X Y => ⟨⟨?_, fun h => ⟨_, _, _, pairs (room X Y h)⟩⟩, fun h => ⟨room X Y h, pairs _⟩⟩⟩
  rintro ⟨Q, p, q, h⟩ ⟨hX, hY⟩
  have count := product_card h
  have := card_le Q
  rw [hX, hY] at count
  omega

end Arche.Developments.TwelvePlaces.Claim6
