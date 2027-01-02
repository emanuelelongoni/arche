import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Order.Fin.Basic

set_option autoImplicit false

namespace Arche.Developments.MinusTimesMinus.Claim5

/-!
Certificate for the claim `m5` of `dev.set.numbers.pairs.minus-times-minus`, stated in the problem
"When one cannot always cancel".

The two numbers are `Fin 2`, and `max x y` is the larger of `x` and `y`.
-/

universe u

/-- The relation of the first part. -/
def Strict (x y : Fin 2 × Fin 2) : Prop := max x.1 y.2 = max y.1 x.2

/-- The more generous relation of the second part. -/
def Generous (x y : Fin 2 × Fin 2) : Prop :=
  ∃ z, max (max x.1 y.2) z = max (max y.1 x.2) z

/-- `1` swallows everything. -/
theorem max_one (x : Fin 2) : max x 1 = 1 := by
  revert x
  decide

/-- With `z = 1` both sides are `1`. -/
theorem generous_all (x y : Fin 2 × Fin 2) : Generous x y :=
  ⟨1, (max_one _).trans (max_one _).symm⟩

/-- Add the negative of `x` on both sides. -/
theorem eq_zero_of_double {A : Type u} [AddCommGroup A] {x : A} (h : x + x = x) : x = 0 :=
  calc x = (x + x) + -x := by rw [add_assoc, add_neg_cancel, add_zero]
    _ = 0 := by rw [h, add_neg_cancel]

/-- The claim `m5`. -/
theorem certificate :
    -- the laws that the operation shares with the addition
    (∀ x y z : Fin 2, max (max x y) z = max x (max y z)) ∧ (∀ x y : Fin 2, max x y = max y x) ∧
    (∀ x : Fin 2, max x 0 = x) ∧
    -- part 1: the relation is not transitive; the proof fails since `1` cannot be cancelled
    (Strict (0, 0) (1, 1) ∧ Strict (1, 1) (1, 0) ∧ ¬ Strict (0, 0) (1, 0)) ∧
    (¬ ∀ x y z, Strict x y → Strict y z → Strict x z) ∧ ¬ Equivalence Strict ∧
    (∀ x y : Fin 2, max x 1 = max y 1) ∧
    -- part 2: an equivalence relation that relates all pairs, so there is one class
    Equivalence Generous ∧ (∀ x y, Generous x y) ∧
    (∀ x, {y | Generous x y} = Set.univ) ∧
    -- part 4: in an abelian group only `0` satisfies `x + x = x`, and every map is `0`
    ∀ (A : Type u) [AddCommGroup A], (∀ x : A, x + x = x → x = 0) ∧
      ∀ f : Fin 2 → A, (∀ x y, f (max x y) = f x + f y) → f 0 = 0 ∧ f 1 = 0 := by
  have h1 : Strict (0, 0) (1, 1) := by unfold Strict; decide
  have h2 : Strict (1, 1) (1, 0) := by unfold Strict; decide
  have h3 : ¬ Strict (0, 0) (1, 0) := by unfold Strict; decide
  refine ⟨max_assoc, max_comm, by decide, ⟨h1, h2, h3⟩, fun h => h3 (h _ _ _ h1 h2),
    fun h => h3 (h.trans h1 h2), fun x y => (max_one x).trans (max_one y).symm,
    ⟨fun _ => generous_all _ _, fun _ => generous_all _ _, fun _ _ => generous_all _ _⟩,
    generous_all, fun x => Set.eq_univ_of_forall (generous_all x), ?_⟩
  exact fun A _ => ⟨fun _ => eq_zero_of_double, fun f hf =>
    ⟨eq_zero_of_double (hf 0 0).symm, eq_zero_of_double (hf 1 1).symm⟩⟩

end Arche.Developments.MinusTimesMinus.Claim5
