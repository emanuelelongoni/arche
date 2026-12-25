import Arche.Developments.SameStep.Claim1
import Mathlib.Algebra.Order.Ring.Rat

set_option autoImplicit false

namespace Arche.Developments.SameStep.Claim2

open Arche.Lessons.First.W1Numbers.Recursion Arche.Lessons.First.W1Numbers.Laws

/-!
Certificate for the claim `m2` of `dev.set.numbers.laws.same-step`, stated in the section "Bags of
apples".

The numbers are an arbitrary type `N` with the three postulates, with any two operations that have
the defining equations of `set.numbers.arithmetic`. `Le m n` says that `m + k = n` for some `k`, and
`Lt m n` that besides `m ≠ n`. The equalities are proved by the principle of `Claim1`.
-/

universe u

section
variable {N : Type u} [Zero N] [Add N] [Mul N] {s : N → N} (h : Arithmetic N s)
include h

/-- Both sides begin with `0` and stay there. -/
theorem zero_mul' (m : N) : 0 * m = 0 :=
  Claim1.same h.subset_induction (fun p => p.2) (f := fun m => 0 * m) (h := fun _ => 0)
    (h.mul_zero 0) (fun m => by simp only [h.mul_succ, h.add_zero]) (fun _ => rfl) m

/-- Both sides begin with `0`, and each step of `m` adds `s n`. -/
theorem succ_mul' (n m : N) : s n * m = n * m + m :=
  Claim1.same h.subset_induction (fun p => p.2 + s n) (f := fun m => s n * m)
    (h := fun m => n * m + m) (by simp only [h.mul_zero, h.add_zero]) (fun m => h.mul_succ _ m)
    (fun m => by
      simp only [h.mul_succ, h.add_succ]
      rw [h.add_assoc, h.add_comm n m, h.add_assoc]) m

/-- Both sides begin with `0`, and each step of `n` adds `m`. -/
theorem mul_comm' (m n : N) : m * n = n * m :=
  Claim1.same h.subset_induction (fun p => p.2 + m) (f := fun n => m * n) (h := fun n => n * m)
    ((h.mul_zero m).trans (zero_mul' h m).symm) (fun n => h.mul_succ m n)
    (fun n => succ_mul' h n m) n

/-- Both sides begin with `k * m`, and each step of `n` adds `k`. -/
theorem mul_add' (k m n : N) : k * (m + n) = k * m + k * n :=
  Claim1.same h.subset_induction (fun p => p.2 + k) (f := fun n => k * (m + n))
    (h := fun n => k * m + k * n) (by simp only [h.add_zero, h.mul_zero])
    (fun n => by simp only [h.add_succ, h.mul_succ])
    (fun n => by simp only [h.mul_succ, h.add_assoc]) n

/-- Nothing lies strictly between a number and the next. -/
theorem nothing_between (m k : N) : ¬ (Lt m k ∧ Lt k (m + s 0)) := fun ⟨h1, h2, h3⟩ =>
  h3 (h.le_antisymm h2 ((h.lt_iff_succ_le m k).1 h1))

end

/-- The claim `m2`. -/
theorem certificate {N : Type u} [Zero N] (s : N → N) (hN : Postulates (0 : N) s) :
    -- there is exactly one pair of operations with the equations of the sum and the product
    (∃! p : (N → N → N) × (N → N → N),
      ((∀ m, p.1 m 0 = m) ∧ ∀ m n, p.1 m (s n) = s (p.1 m n)) ∧
      ((∀ m, p.2 m 0 = 0) ∧ ∀ m n, p.2 m (s n) = p.1 (p.2 m n) m)) ∧
    -- and for all operations `+` and `*` with these equations:
    (∀ [Add N] [Mul N], (∀ m : N, m + 0 = m) → (∀ m n : N, m + s n = s (m + n)) →
      (∀ m : N, m * 0 = 0) → (∀ m n : N, m * s n = m * n + m) →
      (∀ m : N, 0 * m = 0) ∧ (∀ n m : N, s n * m = n * m + m) ∧ (∀ m n : N, m * n = n * m) ∧
      (∀ k m n : N, k * (m + n) = k * m + k * n) ∧
      (∀ m n k : N, m + k = n + k → m = n) ∧
      (∀ m n : N, Le m n ∨ Le n m) ∧
      (∀ m n : N, Lt m n ↔ Le (m + s 0) n) ∧
      ∀ m : N, ¬ ∃ k, Lt m k ∧ Lt k (m + s 0)) ∧
    -- between two different rational numbers there is always a third
    ∀ p q : ℚ, p < q → ∃ r : ℚ, p < r ∧ r < q := by
  refine ⟨sum_and_product hN, ?_, fun p q => exists_between⟩
  intro _ _ add_zero add_succ mul_zero mul_succ
  have h : Arithmetic N s := ⟨hN, add_zero, add_succ, mul_zero, mul_succ⟩
  exact ⟨zero_mul' h, succ_mul' h, mul_comm' h, mul_add' h, h.add_cancel, h.le_total,
    h.lt_iff_succ_le, fun m ⟨k, hk⟩ => nothing_between h m k hk⟩

end Arche.Developments.SameStep.Claim2
