import Mathlib.Algebra.Group.Fin.Basic
import Arche.Lessons.First.W2Laws.Boolean
import Arche.Lessons.First.W2Closure.PolInv

set_option autoImplicit false

namespace Arche.Developments.ReasonForEveryNo.Claim1
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Laws.Boolean
open Arche.Lessons.First.W2Closure.PolInv

/-!
Certificate for the claim `m1` of `dev.alg.closure.pol-inv.a-reason-for-every-no`, stated in the opening.

`{0,1}` is `Fin 2`, where the sum is the sum modulo `2`. What can be composed from the operations of an
algebra `A` and the projections are its term operations: `termOps A n` is the set of those with `n`
places, `n ≥ 1`. `lat` has the operations minimum and maximum. `Preserves f ρ` says: `f`, applied to the
columns of rows of `ρ`, gives a row of `ρ`.
-/

universe s u

/-- If all given operations preserve a relation, then so does everything that is composed from them. -/
theorem composed_preserve {σ : Signature.{s}} {A : Alg.{s,u} σ} {k : ℕ} {ρ : Set (Fin k → A)}
    (h : ∀ c, Preserves (A.op c) ρ) {n : ℕ} : ∀ f ∈ termOps A n, Preserves f ρ := by
  rintro _ ⟨-, t, rfl⟩ r hr
  induction t with
  | var i => exact hr i
  | app c t ih => exact h c (fun i j => termOp A (t i) fun l => r l j) ih

/-- The algebra on `{0,1}` with one given operation. -/
def only {m : ℕ} (g : Op (Fin 2) m) : Alg (oneSig m) := ⟨Fin 2, fun _ => g⟩

/-- The gate of the second box, `x + y + z` modulo `2`. -/
def g : Op (Fin 2) 3 := fun a => a 0 + a 1 + a 2

/-- What is composed from minimum and maximum and the projections, with `n` places. -/
abbrev minMax (n : ℕ) : Set (Op (Fin 2) n) := termOps lat n

/-- What is composed from `g` and the projections, with `n` places. -/
abbrev fromG (n : ℕ) : Set (Op (Fin 2) n) := termOps (only g) n

/-- The relation `≤`, as the set of the pairs `(0,0)`, `(0,1)`, `(1,1)`. -/
def le : Set (Fin 2 → Fin 2) := {![0, 0], ![0, 1], ![1, 1]}

/-- The rows with four entries whose sum is `0` modulo `2`. -/
def evenSum : Set (Fin 4 → Fin 2) := {r | r 0 + r 1 + r 2 + r 3 = 0}

theorem mem_le (r : Fin 2 → Fin 2) : r ∈ le ↔ r 0 ≤ r 1 := by
  have h : ∀ r : Fin 2 → Fin 2, (r = ![0, 0] ∨ r = ![0, 1] ∨ r = ![1, 1]) ↔ r 0 ≤ r 1 := by decide
  exact h r

/-- Adding three rows with an even sum gives a row with an even sum. -/
theorem g_even : Preserves g evenSum := fun r hr => by
  have h : ∀ a b c : Fin 4 → Fin 2, a 0 + a 1 + a 2 + a 3 = 0 → b 0 + b 1 + b 2 + b 3 = 0 →
      c 0 + c 1 + c 2 + c 3 = 0 → (a 0 + b 0 + c 0) + (a 1 + b 1 + c 1) + (a 2 + b 2 + c 2) +
        (a 3 + b 3 + c 3) = 0 := fun a b c ha hb hc => by
    have e : (a 0 + b 0 + c 0) + (a 1 + b 1 + c 1) + (a 2 + b 2 + c 2) + (a 3 + b 3 + c 3) =
        (a 0 + a 1 + a 2 + a 3) + (b 0 + b 1 + b 2 + b 3) + (c 0 + c 1 + c 2 + c 3) := by abel
    rw [e, ha, hb, hc]
    rfl
  exact h _ _ _ (hr 0) (hr 1) (hr 2)

/-- The minimum of two different places does not preserve "even sum": take the rows `(0,0,1,1)` and
`(0,1,0,1)` for these two places. -/
theorem min_not_even {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬ Preserves (fun x => min (x i) (x j) : Op (Fin 2) n) evenSum := fun h => by
  have := h (fun l => if l = i then ![0, 0, 1, 1] else if l = j then ![0, 1, 0, 1] else fun _ => 0)
    fun l => by
      change _ + _ + _ + _ = _
      split_ifs <;> rfl
  change min _ _ + min _ _ + min _ _ + min _ _ = (0 : Fin 2) at this
  simp only [ite_eq_right hij.symm, ite_true] at this
  exact absurd this (by decide)

/-- The claim `m1`, and the other sentences of the opening. -/
theorem certificate :
    -- (a) minimum, maximum and everything that is composed from them preserve `≤`: turning on a
    -- switch never turns off the lamp; "not" does not, and in no variable is it composed from them
    ((∀ c, Preserves (lat.op c) le) ∧ (∀ n, ∀ f ∈ minMax n, Preserves f le) ∧
      (∀ n, ∀ f ∈ minMax n, ∀ (a : Fin n → Fin 2) (i : Fin n),
        f a = 1 → f (Function.update a i 1) = 1) ∧
      ((![0, 1] : Fin 2 → Fin 2) ∈ le ∧ (fun j => 1 - (![0, 1] : Fin 2 → Fin 2) j) = ![1, 0] ∧
        (![1, 0] : Fin 2 → Fin 2) ∉ le) ∧
      ∀ (n : ℕ) (i : Fin n), (fun x => 1 - x i : Op (Fin 2) n) ∉ minMax n) ∧
    -- (b) `g`, and everything that is composed from it, preserves "even sum"; the minimum of two
    -- does not, and it is not composed from `g`, neither as an operation with two places nor with more
    ((Preserves g evenSum ∧ ∀ n, ∀ f ∈ fromG n, Preserves f evenSum) ∧
      ((![0, 0, 1, 1] : Fin 4 → Fin 2) ∈ evenSum ∧ (![0, 1, 0, 1] : Fin 4 → Fin 2) ∈ evenSum ∧
        (fun j => min ((![0, 0, 1, 1] : Fin 4 → Fin 2) j) ((![0, 1, 0, 1] : Fin 4 → Fin 2) j)) =
          ![0, 0, 0, 1] ∧ (![0, 0, 0, 1] : Fin 4 → Fin 2) ∉ evenSum) ∧
      (fun x => min (x 0) (x 1) : Op (Fin 2) 2) ∉ fromG 2 ∧
      ∀ (n : ℕ) (i j : Fin n), i ≠ j →
        (fun x => min (x i) (x j) : Op (Fin 2) n) ∉ fromG n) ∧
    -- (c) `g` gives `1` exactly if one or all three wires have `1`, and turning on a switch can turn
    -- the lamp off
    ((∀ a : Fin 3 → Fin 2, g a = 1 ↔ (Finset.univ.filter fun i => a i = 1).card = 1 ∨
        (Finset.univ.filter fun i => a i = 1).card = 3) ∧
      ∃ (a : Fin 3 → Fin 2) (i : Fin 3), a i = 0 ∧ g a = 1 ∧ g (Function.update a i 1) = 0) := by
  have hl : ∀ c, Preserves (lat.op c) le := by
    have h1 : ∀ a b : Fin 2 → Fin 2, a 0 ≤ a 1 → b 0 ≤ b 1 →
      min (a 0) (b 0) ≤ min (a 1) (b 1) ∧ max (a 0) (b 0) ≤ max (a 1) (b 1) := by decide
    intro c r hr
    have := h1 _ _ ((mem_le _).1 (hr (0 : Fin 2))) ((mem_le _).1 (hr (1 : Fin 2)))
    cases c
    exacts [(mem_le _).2 this.1, (mem_le _).2 this.2]
  have hL : ∀ n, ∀ f ∈ minMax n, Preserves f le := fun n => composed_preserve hl
  have hg : ∀ n, ∀ f ∈ fromG n, Preserves f evenSum := fun n =>
    composed_preserve (A := only g) fun _ => g_even
  have hm : ∀ (n : ℕ) (i j : Fin n), i ≠ j →
      (fun x => min (x i) (x j) : Op (Fin 2) n) ∉ fromG n :=
    fun n i j hij h => min_not_even hij (hg n _ h)
  refine ⟨⟨hl, hL, fun n f hf a i h => ?_, ?_, fun n i h => ?_⟩,
    ⟨⟨g_even, hg⟩, ⟨rfl, rfl, by decide, 
      fun h => absurd (show (0 + 0 + 0 + 1 : Fin 2) = 0 from h) (by decide)⟩, hm 2 0 1 (by decide), hm⟩,
    by decide, ![1, 0, 0], 1, by decide⟩
  · have up := hL n f hf (fun l => ![a l, Function.update a i 1 l]) fun l => by
      refine (mem_le _).2 ?_
      change a l ≤ Function.update a i 1 l
      rcases eq_or_ne l i with rfl | hj
      · rw [Function.update_self]
        exact (show ∀ b : Fin 2, b ≤ 1 by decide) _
      · rw [Function.update_of_ne hj]
    have up : f a ≤ f (Function.update a i 1) := (mem_le _).1 up
    rw [h] at up
    exact (one_le_iff _).1 up
  · simp only [mem_le]
    decide
  · have := hL n _ h (fun _ => ![0, 1]) fun _ => (mem_le _).2 (by decide)
    exact absurd ((mem_le _).1 this) (show ¬ (1 - 0 : Fin 2) ≤ 1 - 1 by decide)

end Arche.Developments.ReasonForEveryNo.Claim1
