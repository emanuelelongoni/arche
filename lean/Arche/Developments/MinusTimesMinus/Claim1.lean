import Arche.Lessons.First.W1Numbers.Integers

set_option autoImplicit false

namespace Arche.Developments.MinusTimesMinus.Claim1

open Arche.Lessons.First.W1Numbers.Integers

/-!
Certificate for the claim `m1` of `dev.set.numbers.pairs.minus-times-minus`, stated in the sections
"A question without an answer" and "Calculating with questions".

`Rel`, `addP`, `mulP` are the relation and the two rules on pairs of natural numbers, `Z` is the set
of classes and `cls m n` the class `[m, n]`, all from the certificate of
`set.numbers.integers-work`. Lean's own `ℤ` occurs only where `Z` is compared with it.
-/

/-- The proof of the page: add `n'`, sort, and cancel `n'` at the end. -/
theorem rel_trans {m n m' n' m'' n'' : ℕ} (h : m + n' = m' + n) (k : m' + n'' = m'' + n') :
    m + n'' = m'' + n := by
  refine Nat.add_right_cancel (m := n') ?_
  calc (m + n'') + n' = (m + n') + n'' := Nat.add_right_comm _ _ _
    _ = (m' + n) + n'' := by rw [h]
    _ = (m' + n'') + n := Nat.add_right_comm _ _ _
    _ = (m'' + n') + n := by rw [k]
    _ = (m'' + n) + n' := Nat.add_right_comm _ _ _

/-- Each class is a diagonal that begins at an edge of the grid, at `(a, 0)` or at `(0, a)`. -/
theorem diagonal (x : Z) : ∃ a : ℕ,
    (x = cls a 0 ∧ {p : ℕ × ℕ | cls p.1 p.2 = x} = Set.range fun k => (a + k, k)) ∨
    (x = cls 0 a ∧ {p : ℕ × ℕ | cls p.1 p.2 = x} = Set.range fun k => (k, a + k)) := by
  obtain ⟨a, rfl | rfl⟩ := normal_form x
  · refine ⟨a, Or.inl ⟨rfl, Set.ext ?_⟩⟩
    rintro ⟨m, n⟩
    simp only [Set.mem_ofPred_eq, cls_eq_iff, Set.mem_range, Prod.mk.injEq]
    exact ⟨fun h => ⟨n, by omega, rfl⟩, by rintro ⟨k, h, rfl⟩; omega⟩
  · refine ⟨a, Or.inr ⟨rfl, Set.ext ?_⟩⟩
    rintro ⟨m, n⟩
    simp only [Set.mem_ofPred_eq, cls_eq_iff, Set.mem_range, Prod.mk.injEq]
    exact ⟨fun h => ⟨m, rfl, by omega⟩, by rintro ⟨k, rfl, h⟩; omega⟩

/-- The class `[m, n]` goes to the integer `m - n` of Lean. -/
def toInt : Z → ℤ := Quotient.lift (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) (by
  rintro ⟨m, n⟩ ⟨m', n'⟩ (h : m + n' = m' + n)
  show (m : ℤ) - n = m' - n'
  omega)

theorem toInt_cls (m n : ℕ) : toInt (cls m n) = (m : ℤ) - n := rfl

theorem toInt_bijective : Function.Bijective toInt := by
  constructor
  · intro x y h
    obtain ⟨m, n, rfl⟩ := exists_cls x
    obtain ⟨p, q, rfl⟩ := exists_cls y
    rw [toInt_cls, toInt_cls] at h
    exact cls_eq_iff.2 (by omega)
  · intro a
    obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
    · exact ⟨cls n 0, by simp [toInt_cls]⟩
    · exact ⟨cls 0 n, by simp [toInt_cls]⟩

theorem toInt_add (x y : Z) : toInt (x + y) = toInt x + toInt y := by
  obtain ⟨m, n, rfl⟩ := exists_cls x
  obtain ⟨p, q, rfl⟩ := exists_cls y
  simp only [add_cls, toInt_cls]
  push_cast
  ring

theorem toInt_mul (x y : Z) : toInt (x * y) = toInt x * toInt y := by
  obtain ⟨m, n, rfl⟩ := exists_cls x
  obtain ⟨p, q, rfl⟩ := exists_cls y
  simp only [mul_cls, toInt_cls]
  push_cast
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- the relation is an equivalence relation, and the integers are its classes
    (∀ x y : ℕ × ℕ, Rel x y ↔ x.1 + y.2 = y.1 + x.2) ∧ Equivalence Rel ∧
    (∀ x : Z, ∃ m n, x = cls m n) ∧
    (∀ m n m' n' : ℕ, cls m n = cls m' n' ↔ m + n' = m' + n) ∧
    -- the classes are the diagonals, and each begins at an edge; every diagonal occurs
    (∀ x : Z, ∃ a : ℕ,
      (x = cls a 0 ∧ {p : ℕ × ℕ | cls p.1 p.2 = x} = Set.range fun k => (a + k, k)) ∨
      (x = cls 0 a ∧ {p : ℕ × ℕ | cls p.1 p.2 = x} = Set.range fun k => (k, a + k))) ∧
    (∀ a : ℕ, {p : ℕ × ℕ | cls p.1 p.2 = cls a 0} = (Set.range fun k => (a + k, k)) ∧
      {p : ℕ × ℕ | cls p.1 p.2 = cls 0 a} = Set.range fun k => (k, a + k)) ∧
    -- the rules for sum and product do not depend on the pairs, and give those of the classes
    (∀ x x' y y' : ℕ × ℕ, Rel x x' → Rel y y' →
      Rel (x.1 + y.1, x.2 + y.2) (x'.1 + y'.1, x'.2 + y'.2) ∧
      Rel (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
        (x'.1 * y'.1 + x'.2 * y'.2, x'.1 * y'.2 + x'.2 * y'.1)) ∧
    (∀ m n p q : ℕ, cls m n + cls p q = cls (m + p) (n + q) ∧
      cls m n * cls p q = cls (m * p + n * q) (m * q + n * p)) ∧
    -- a commutative ring, with `-[m, n] = [n, m]`
    CommRingLaws Z ∧ (0 : Z) = cls 0 0 ∧ (1 : Z) = cls 1 0 ∧
    (∀ m n : ℕ, -cls m n = cls n m ∧ cls m n + cls n m = 0) ∧
    -- isomorphic to the integers of Mathlib, by `[m, n] ↦ m - n`
    (∃ j : Z → ℤ, Function.Bijective j ∧ (∀ m n : ℕ, j (cls m n) = (m : ℤ) - n) ∧
      j 0 = 0 ∧ j 1 = 1 ∧ (∀ x y, j (x + y) = j x + j y) ∧ ∀ x y, j (x * y) = j x * j y) ∧
    -- the natural numbers among the integers
    Function.Injective (fun n : ℕ => cls n 0) ∧
    (∀ k l : ℕ, cls (k + l) 0 = cls k 0 + cls l 0 ∧ cls (k * l) 0 = cls k 0 * cls l 0) ∧
    (∀ x : Z, ∃ n : ℕ, x = cls n 0 ∨ x = cls 0 n) ∧
    -- minus one times minus one, with two choices of the pairs
    (-1 : Z) = cls 0 1 ∧ cls 0 1 * cls 0 1 = cls 1 0 ∧
    cls 2 3 = cls 0 1 ∧ cls 4 5 = cls 0 1 ∧
    cls 2 3 * cls 4 5 = cls 23 22 ∧ cls 23 22 = cls 1 0 := by
  refine ⟨fun _ _ => Iff.rfl, ⟨fun _ => rfl, fun h => h.symm, fun h k => rel_trans h k⟩,
    exists_cls, fun _ _ _ _ => cls_eq_iff, diagonal, fun a => ⟨Set.ext ?_, Set.ext ?_⟩,
    fun _ _ _ _ h k => ⟨addP_congr h k, mulP_congr h k⟩, fun _ _ _ _ => ⟨rfl, rfl⟩,
    ring_laws, rfl, rfl, fun m n => ⟨rfl, add_neg_self (cls m n)⟩,
    ⟨toInt, toInt_bijective, toInt_cls, rfl, rfl, toInt_add, toInt_mul⟩,
    fun _ _ h => cls_eq_iff.1 h, fun k l => ⟨rfl, (mul_nat k l).symm⟩, normal_form,
    rfl, rfl, cls_eq_iff.2 rfl, cls_eq_iff.2 rfl, rfl, cls_eq_iff.2 rfl⟩
  · rintro ⟨m, n⟩
    simp only [Set.mem_ofPred_eq, cls_eq_iff, Set.mem_range, Prod.mk.injEq]
    exact ⟨fun h => ⟨n, by omega, rfl⟩, by rintro ⟨k, h, rfl⟩; omega⟩
  · rintro ⟨m, n⟩
    simp only [Set.mem_ofPred_eq, cls_eq_iff, Set.mem_range, Prod.mk.injEq]
    exact ⟨fun h => ⟨m, rfl, by omega⟩, by rintro ⟨k, rfl, h⟩; omega⟩

end Arche.Developments.MinusTimesMinus.Claim1
