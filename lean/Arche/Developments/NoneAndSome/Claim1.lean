import Arche.Lessons.First.W2Laws.Preserved

set_option autoImplicit false

namespace Arche.Developments.NoneAndSome.Claim1
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures (monoidSig)
open Arche.Lessons.First.W2Laws.Preserved (natAlg)

/-!
Certificate for the claim `m1` of `dev.alg.laws.preserved.none-and-some`, stated in the opening.
-/

/-- The shepherd's two words. -/
inductive Size | none | some
  deriving DecidableEq

/-- His addition: none and none is none, every other sum is some. -/
def add : Size → Size → Size
  | .none, .none => .none
  | _, _ => .some

/-- The word for the number `n`. -/
def word (n : ℕ) : Size := if n = 0 then .none else .some

/-- His algebra, with the keys `+` and `0`; `natAlg` is the algebra of the numbers `0, 1, 2, …` with
the same keys. -/
def sizeAlg : Alg.{0, 0} monoidSig where
  carrier := Size
  op | .mul, a => add (a (0 : Fin 2)) (a (1 : Fin 2)) | .one, _ => Size.none

theorem word_add (m n : ℕ) : word (m + n) = add (word m) (word n) := by
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [word, add, hm, hn]

theorem word_surjective : Function.Surjective word
  | .none => ⟨0, rfl⟩
  | .some => ⟨1, rfl⟩

/-- The map from the numbers to the words, as a homomorphism of algebras. -/
def wordHom : Hom natAlg sizeAlg where
  toFun := word
  map_op
    | .mul, _ => word_add _ _
    | .one, _ => rfl

/-- The claim `m1`. -/
theorem certificate :
    -- none + none = none, and all other sums are some
    (add .none .none = .none ∧ ∀ x y, ¬ (x = .none ∧ y = .none) → add x y = .some) ∧
    -- this addition is commutative and associative, with the neutral element none
    ((∀ x y, add x y = add y x) ∧ (∀ x y z, add (add x y) z = add x (add y z)) ∧
      ∀ x, add x .none = x ∧ add .none x = x) ∧
    -- the map that sends `0` to none and all other numbers to some is a homomorphism onto it
    (word 0 = .none ∧ (∀ n, n ≠ 0 → word n = .some) ∧ (∀ m n, word (m + n) = add (word m) (word n)) ∧
      Function.Surjective word ∧ ∃ f : Hom natAlg sizeAlg, f.toFun = word) ∧
    -- in the numbers `x + z = y + z` gives `x = y`
    (∀ x y z : ℕ, x + z = y + z → x = y) ∧
    -- in {none, some} it does not: none + some = some + some
    (add .none .some = add .some .some ∧ Size.none ≠ .some ∧
      ¬ ∀ x y z, add x z = add y z → x = y) := by
  refine ⟨⟨rfl, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨rfl, fun n hn => ite_eq_right hn, word_add, word_surjective,
    wordHom, rfl⟩, fun x y z => Nat.add_right_cancel, rfl, by decide,
    fun h => absurd (h .none .some .some rfl) (by decide)⟩
  · rintro (_ | _) (_ | _) h <;> simp_all [add]
  · rintro (_ | _) (_ | _) <;> rfl
  · rintro (_ | _) (_ | _) (_ | _) <;> rfl
  · rintro (_ | _) <;> exact ⟨rfl, rfl⟩

end Arche.Developments.NoneAndSome.Claim1
