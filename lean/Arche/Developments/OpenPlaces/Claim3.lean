import Arche.Lessons.First.W2Laws.Reading
import Mathlib.Data.PNat.Basic
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false

namespace Arche.Developments.OpenPlaces.Claim3
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Laws.Reading
universe s x

/-!
Certificate for the claim `m3` of `dev.alg.laws.unique-reading.open-places`, stated at "You need not
evaluate in numbers".

`S` is any set of symbols, all with two places, and `X` is any set of variables. The numbers
`1, 2, 3, …` are Mathlib's `ℕ+`.
-/

/-- The signature with the symbols `S`, each with two places. -/
abbrev binary (S : Type s) : Signature.{s} := ⟨S, fun _ => 2⟩

/-- The algebra on `1, 2, 3, …` in which every symbol means the same operation `f`. -/
def same (S : Type s) (f : ℕ+ → ℕ+ → ℕ+) : Alg.{s, 0} (binary S) :=
  ⟨ℕ+, fun _ a => f (a 0) (a 1)⟩

/-- The value of a term in this algebra, if every variable has the value `1`. -/
def valueAtOne {S : Type s} {X : Type x} (f : ℕ+ → ℕ+ → ℕ+) (t : Term (binary S) X) : ℕ+ :=
  value (A := same S f) (fun _ => (1 : ℕ+)) t

/-- `Branch t n` says that the tree of `t` has a branch from the top to a leaf with `n` vertices. -/
inductive Branch {S : Type s} {X : Type x} : Term (binary S) X → ℕ → Prop
  | leaf (z : X) : Branch (.var z) 1
  | down (c : S) (t : Fin 2 → Term (binary S) X) (i : Fin 2) (n : ℕ) :
      Branch (t i) n → Branch (.app c t) (n + 1)

variable {S : Type s} {X : Type x}

theorem length_app (c : S) (t : Fin 2 → Term (binary S) X) :
    (word (Term.app (σ := binary S) c t)).1.length =
      (word (t 0)).1.length + (word (t 1)).1.length + 1 := by
  change (Sum.inl c :: [(word (t 0)).1, (word (t 1)).1].flatten).length = _
  simp

/-- The claim `m3`. -/
theorem certificate (S : Type s) (X : Type x) (t : Term (binary S) X) :
    -- with `(a, b) ↦ a + b + 1` the value is the length of the word
    (valueAtOne (fun a b => a + b + 1) t : ℕ) = (word t).1.length ∧
    -- with `(a, b) ↦ max(a, b) + 1` it is the height of the tree, the length of a longest branch
    IsGreatest {n | Branch t n} (valueAtOne (fun a b => max a b + 1) t : ℕ) ∧
    -- a variable has the height `1`
    (∀ z : X, ∀ n, Branch (Term.var z : Term (binary S) X) n ↔ n = 1) := by
  refine ⟨?_, ?_, fun z n => ⟨fun h => by cases h; rfl, fun h => h ▸ .leaf z⟩⟩
  · induction t with
    | var z => rfl
    | app c t ih =>
      rw [length_app, ← ih 0, ← ih 1]
      rfl
  · induction t with
    | var z => exact ⟨.leaf z, fun n h => by cases h; exact le_rfl⟩
    | app c t ih =>
      set a : Fin 2 → ℕ+ := fun i => valueAtOne (fun a b => max a b + 1) (t i)
      have e : valueAtOne (fun a b => max a b + 1) (.app (σ := binary S) c t) =
          max (a 0) (a 1) + 1 := rfl
      rw [e, PNat.add_coe, PNat.one_coe]
      constructor
      · rcases max_choice (a 0) (a 1) with h | h <;> rw [h]
        · exact .down c t 0 _ (ih 0).1
        · exact .down c t 1 _ (ih 1).1
      · rintro _ ⟨⟩
        rename_i i n h
        have h1 : n ≤ (a i : ℕ) := (ih i).2 h
        have h2 : a i ≤ max (a 0) (a 1) := by
          revert i
          exact Fin.forall_fin_two.mpr ⟨fun _ _ => le_max_left _ _, fun _ _ => le_max_right _ _⟩
        exact Nat.succ_le_succ (h1.trans h2)

end Arche.Developments.OpenPlaces.Claim3
