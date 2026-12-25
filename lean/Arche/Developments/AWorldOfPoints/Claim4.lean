import Arche.Lessons.First.W1Types.Inductive

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.logic.objects.constructors.a-world-of-points`, stated in the
section "A list that knows its length". It uses the certificate of `logic.typed.eg-lists`. The page's
`L(n)` is `V A n`, and `add m n` is `m + n`, by recursion on `n`. The type of an equation, `Id a b`, has
values in `Type` and is used only through its recursor `J`.
-/

namespace Arche.Developments.AWorldOfPoints.Claim4
open Arche.Lessons.First.W1Types
open Paths (Id transport)
open Inductive (N V add toList eg_lists)

universe u

/-- The claim `m4`. It does not depend on any axioms. -/
theorem certificate (A : Type u) :
    -- `L(0) = 1` and `L(s n) = A × L(n)`
    (V A .zero = PUnit ∧ ∀ n, V A (.s n) = (A × V A n)) ∧
    -- an element of `L(3)`
    (∀ v : V A (.s (.s (.s .zero))), ∃ a₁ a₂ a₃ : A, v = (a₁, (a₂, (a₃, PUnit.unit)))) ∧
    -- the first element is a function from `L(s n)` to `A`; for ordinary lists there is no function
    -- that gives an element of each type `B` for each list over `B`
    ((∃ first : ∀ n, V A (.s n) → A, ∀ n (a : A) (v : V A n), first n (a, v) = a) ∧
      ((∀ B : Type u, List B → B) → False)) ∧
    -- `m + 0 = m` and `m + s(n) = s(m + n)`
    ((∀ m : N, add m .zero = m) ∧ ∀ m n : N, add m (.s n) = .s (add m n)) ∧
    -- joining: `v` from `L(n)` in front of `u` from `L(m)`, with values in `L(m + n)`
    ∃ join : ∀ m : N, V A m → ∀ n : N, V A n → V A (add m n),
      (∀ m u v, join m u .zero v = u) ∧
      (∀ m u n (a : A) (v : V A n), join m u (.s n) (a, v) = (a, join m u n v)) ∧
      (∀ m u n v, toList _ (join m u n v) = toList n v ++ toList m u) ∧
      -- for the empty `u` the joined list, carried along `p : 0 + n = n`, is `v`
      ∃ p : ∀ n : N, Id (add .zero n) n, Nonempty (∀ (n : N) (v : V A n),
        Id (transport (V A) (p n) (join .zero PUnit.unit n v)) v) :=
  have ⟨h1, h2, ⟨_, h3⟩, ⟨h4, h5, _⟩, h6, h7⟩ := eg_lists A
  ⟨h1, h2, ⟨⟨Inductive.first, fun _ _ _ => rfl⟩, h3⟩, ⟨h4, h5⟩,
    fun _ u => Inductive.join u, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun m u => (h6 m u).2.2, h7⟩

end Arche.Developments.AWorldOfPoints.Claim4
