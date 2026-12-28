import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.ByThree

open Finset

abbrev Word (n : ℕ) := Fin n → Fin 2

/-- Position zero contains the units, so cons adds the last binary digit. -/
def value {n : ℕ} (w : Word n) : ℕ :=
  Nat.ofDigits 2 (List.ofFn fun i => (w i).val)

def count (n r : ℕ) := #{w : Word n | value w % 3 = r}

lemma splitLast (n r : ℕ) :
    count (n+1) r = ∑ w : Word n,
      ((if (2 * value w) % 3 = r then 1 else 0) +
       (if (1 + 2 * value w) % 3 = r then 1 else 0)) := by
  let e : Fin 2 × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Fin 2)
  have he (d : Fin 2) (w : Word n) : value (e (d,w)) = d.val + 2 * value w := by
    simp [value, e, Fin.consEquiv_apply, List.ofFn_succ, Nat.ofDigits_cons]
  change ((#{w : Word (n+1) | value w % 3 = r} : ℕ) : ℕ) = _
  rw [← Nat.cast_id (#{w : Word (n+1) | value w % 3 = r}), ← sum_boole,
    ← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  simp only [he, Fin.val_zero, Fin.val_one, zero_add]

lemma next (n : ℕ) :
    count (n+1) 0 = count n 0 + count n 1 ∧
    count (n+1) 1 = count n 0 + count n 2 ∧
    count (n+1) 2 = count n 1 + count n 2 := by
  have asSum (r : ℕ) : count n r = ∑ w : Word n, if value w % 3 = r then 1 else 0 := by
    simp [count]
  simp only [splitLast, asSum, ← Finset.sum_add_distrib]
  refine ⟨sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩ <;>
    intro w _ <;> split_ifs <;> omega

def x (n : ℕ) := #{w : Word n | 3 ∣ value w}

theorem certificate :
    (∀ n, x (n+3) + 2*x n = 2*x (n+2) + x (n+1)) ∧ x 7 = 43 := by
  have h (n : ℕ) : x n = count n 0 := by simp [x, count, Nat.dvd_iff_mod_eq_zero]
  simp only [h]
  constructor
  · intro n
    have := next n
    have := next (n+1)
    have := next (n+2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  · have init : count 0 0 = 1 ∧ count 0 1 = 0 ∧ count 0 2 = 0 := by
      simp [count, value]
    have := next 0
    have := next 1
    have := next 2
    have := next 3
    have := next 4
    have := next 5
    have := next 6
    simp only [Nat.reduceAdd] at *
    omega

end Arche.Lessons.Astra.ClaimsFiniteMemory1.ByThree
