import Arche.Developments.NoneAndSome.Claim1
import Arche.Developments.NoneAndSome.Claim2

set_option autoImplicit false

namespace Arche.Developments.NoneAndSome.Claim3
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures
open Arche.Lessons.First.W2Laws.Preserved (natAlg two Implication nat_cancels)
open Claim1 (Size add word sizeAlg wordHom word_surjective)
open Claim2 (Existence Choice)

/-!
Certificate for the claim `m3` of `dev.alg.laws.preserved.none-and-some`: an example for each entry "no" of
the table. Each example is given with its numbers, and as an instance of the general kind of statement
of `Claim2`.
-/

/-- The part `{0, 1, 2, …}` of the integers with the keys `+` and `0`. -/
def naturals : Subalg intMonoid where
  set := {z : ℤ | 0 ≤ z}
  closed
    | .mul, _, h => Int.add_nonneg (h (0 : Fin 2)) (h (1 : Fin 2))
    | .one, _, _ => le_refl (0 : ℤ)

/-- The term `x + y`, with `x` given and `y` sought. -/
def sum : Term monoidSig (Unit ⊕ Unit) := .app .mul ![.var (.inl ()), .var (.inr ())]

/-- The term `0`. -/
def zero : Term monoidSig (Unit ⊕ Unit) := .app .one Fin.elim0

/-- The term "the smaller of `x` and `y`". -/
def smaller : Term latticeSig (Fin 2) := .app .meet ![.var 0, .var 1]

/-- The claim `m3`. -/
theorem certificate :
    -- A rule in an image. "`x + z = y + z` gives `x = y`" holds for `0, 1, 2, …`
    ((∀ x y z : ℕ, x + z = y + z → x = y) ∧
      -- and not in the image {none, some}: none + some = some + some
      (add .none .some = add .some .some ∧ Size.none ≠ .some) ∧
      -- `0`, `5` and `2` lie over none, some and some, and `0 + 2` is not `5 + 2`
      (word 0 = .none ∧ word 5 = .some ∧ word 2 = .some ∧ 0 + 2 ≠ 5 + 2 ∧
        word (0 + 2) = word (5 + 2)) ∧
      Function.Surjective wordHom ∧
      Implication natAlg (two 0 2) (two 1 2) (.var 0) (.var 1) ∧
      ¬ Implication sizeAlg (two 0 2) (two 1 2) (.var 0) (.var 1)) ∧
    -- Existence in a part. "To each `x` there is a `y` with `x + y = 0`" holds for the integers
    ((∀ x : ℤ, ∃ y : ℤ, x + y = 0) ∧
      -- and not in the part `0, 1, 2, …`, where only `0` has kept its partner
      (¬ ∀ x : ℕ, ∃ y : ℕ, x + y = 0) ∧ (∀ x : ℕ, (∃ y : ℕ, x + y = 0) ↔ x = 0) ∧
      naturals.set = Set.range ((↑) : ℕ → ℤ) ∧
      Existence intMonoid sum zero ∧ ¬ Existence naturals.alg sum zero) ∧
    -- A choice in a product. "Always `min(x, y) = x` or `min(x, y) = y`" holds in every chain
    ((∀ (L : Type) [LinearOrder L], (∀ x y : L, min x y = x ∨ min x y = y) ∧
        Choice (latticeAlg L) smaller (.var 0) smaller (.var 1)) ∧
      -- and not in the square: the minimum of `(1, 2)` and `(2, 1)` by components is `(1, 1)`
      (((min 1 2, min 2 1) : ℕ × ℕ) = (1, 1) ∧ ((1, 1) : ℕ × ℕ) ≠ (1, 2) ∧
        ((1, 1) : ℕ × ℕ) ≠ (2, 1)) ∧
      ¬ Choice (prod fun _ : Fin 2 => latticeAlg ℕ) smaller (.var 0) smaller (.var 1)) := by
  refine ⟨⟨fun x y z => Nat.add_right_cancel, ⟨rfl, by decide⟩, ⟨rfl, rfl, rfl, by decide, rfl⟩,
    word_surjective, nat_cancels, fun h => ?_⟩, ⟨fun x => ⟨-x, by omega⟩, fun h => ?_, fun x => ?_, ?_,
    fun a => ?_, fun h => ?_⟩, fun L _ => ⟨min_choice, fun a => ?_⟩, by decide, fun h => ?_⟩
  · have e : Size.none = Size.some := h (![.none, .some, .some] : Fin 3 → Size) rfl
    exact absurd e (by decide)
  · obtain ⟨y, hy⟩ := h 1
    omega
  · exact ⟨fun ⟨y, hy⟩ => by omega, fun h => ⟨0, by omega⟩⟩
  · ext z
    exact ⟨fun h => ⟨z.toNat, Int.toNat_of_nonneg h⟩, fun ⟨n, hn⟩ => hn ▸ Int.natCast_nonneg n⟩
  · exact ⟨fun _ => Int.neg (a ()), Int.add_right_neg (a ())⟩
  · obtain ⟨b, hb⟩ := h fun _ => ⟨(1 : ℤ), Int.one_nonneg⟩
    have key : ∀ z : ℤ, 0 ≤ z → 1 + z ≠ 0 := fun z hz => by omega
    exact key (b ()).1 (b ()).2 (congrArg Subtype.val hb)
  · exact min_choice (α := L) (a 0) (a 1)
  · rcases h ![(![1, 2] : Fin 2 → ℕ), (![2, 1] : Fin 2 → ℕ)] with e | e
    · have e1 : min 2 1 = 2 := congrFun e (1 : Fin 2)
      exact absurd e1 (by decide)
    · have e0 : min 1 2 = 2 := congrFun e (0 : Fin 2)
      exact absurd e0 (by decide)

end Arche.Developments.NoneAndSome.Claim3
