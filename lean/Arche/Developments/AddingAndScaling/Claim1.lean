import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.AddingAndScaling.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.spaces.laws.adding-and-scaling`, stated in the opening
and in the section "Two lists speak for all".

A sequence `a_1, a_2, ...` in `K` is a function `a : ℕ → K`, and `a k` is its term number `k + 1`.
So its first ten terms are `a 0, ..., a 9`, and its seventh term is `a 6`.
-/

variable {K : Type*} [CommRing K]

/-- A sequence is good if each term, from the third on, is the sum of the two before it. -/
def Good (a : ℕ → K) : Prop := ∀ n, a (n + 2) = a (n + 1) + a n

/-- The sequence that starts with `x, y` and goes on by the rule. -/
def startingWith (x y : K) : ℕ → K
  | 0 => x
  | 1 => y
  | n + 2 => startingWith x y (n + 1) + startingWith x y n

/-- The good sequence `1, 0, 1, 1, 2, ...`. -/
def E : ℕ → K := startingWith 1 0

/-- The good sequence `0, 1, 1, 2, 3, ...`. -/
def F : ℕ → K := startingWith 0 1

/-- Sums of good sequences are good. -/
theorem Good.add {a b : ℕ → K} (ha : Good a) (hb : Good b) : Good (a + b) := fun n => by
  simp only [Pi.add_apply, ha n, hb n]
  ring

/-- Multiples of good sequences are good. -/
theorem Good.smul {a : ℕ → K} (r : K) (ha : Good a) : Good (r • a) := fun n => by
  simp only [Pi.smul_apply, smul_eq_mul, ha n]
  ring

/-- The first two terms of a good sequence decide all the others. -/
theorem Good.ext {a b : ℕ → K} (ha : Good a) (hb : Good b) (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    a = b := by
  have h : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, by rw [ha n, hb n, ih.1, ih.2]⟩
  exact funext fun n => (h n).1

/-- `E` is good. -/
theorem good_E : Good (E : ℕ → K) := fun _ => rfl

/-- `F` is good. -/
theorem good_F : Good (F : ℕ → K) := fun _ => rfl

/-- A good sequence `a` is `a_1 E + a_2 F`. -/
theorem Good.eq_combination {a : ℕ → K} (ha : Good a) : a = a 0 • E + a 1 • F :=
  ha.ext ((good_E.smul _).add (good_F.smul _)) (by simp [E, F, startingWith])
    (by simp [E, F, startingWith])

/-- In a good sequence the sum of the first ten terms is 11 times the seventh. -/
theorem Good.sum_ten {a : ℕ → K} (ha : Good a) : ∑ k ∈ Finset.range 10, a k = 11 * a 6 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha 7, ha 6, ha 5, ha 4, ha 3, ha 2,
    ha 1, ha 0]
  ring

/-- The good sequences, as a part of the space of all sequences. -/
def goodSpace (K : Type*) [CommRing K] : Submodule K (ℕ → K) where
  carrier := {a | Good a}
  zero_mem' := fun _ => by simp
  add_mem' := Good.add
  smul_mem' := fun r _ h => Good.smul r h

/-- The claim `m1`, for every commutative ring `K`. -/
theorem certificate (K : Type*) [CommRing K] :
    -- sums and multiples of good sequences are good
    (∀ a b : ℕ → K, Good a → Good b → Good (a + b)) ∧
    (∀ (r : K) (a : ℕ → K), Good a → Good (r • a)) ∧
    -- `E` and `F` are the good sequences that start with 1, 0 and with 0, 1
    (∀ a : ℕ → K, (Good a ∧ a 0 = 1 ∧ a 1 = 0) ↔ a = E) ∧
    (∀ a : ℕ → K, (Good a ∧ a 0 = 0 ∧ a 1 = 1) ↔ a = F) ∧
    -- `xE + yF` is the only good sequence that starts with `x, y`
    (∀ (x y : K) (a : ℕ → K), (Good a ∧ a 0 = x ∧ a 1 = y) ↔ a = x • E + y • F) ∧
    -- the sums of ten terms and the seventh terms of `E` and of `F`
    (∑ k ∈ Finset.range 10, (E k : K) = 55 ∧ (E 6 : K) = 5) ∧
    (∑ k ∈ Finset.range 10, (F k : K) = 88 ∧ (F 6 : K) = 8) ∧
    -- in every good sequence the sum of the first ten terms is 11 times the seventh
    (∀ a : ℕ → K, Good a → ∑ k ∈ Finset.range 10, a k = 11 * a 6) := by
  have key : ∀ (x y : K) (a : ℕ → K), (Good a ∧ a 0 = x ∧ a 1 = y) ↔ a = x • E + y • F := by
    intro x y a
    constructor
    · rintro ⟨h, rfl, rfl⟩
      exact h.eq_combination
    · rintro rfl
      exact ⟨(good_E.smul _).add (good_F.smul _), by simp [E, F, startingWith],
        by simp [E, F, startingWith]⟩
  have hE : (E 6 : K) = 5 := by
    simp only [E, startingWith]
    ring
  have hF : (F 6 : K) = 8 := by
    simp only [F, startingWith]
    ring
  refine ⟨fun a b => Good.add, fun r a => Good.smul r, fun a => ?_, fun a => ?_, key,
    ⟨?_, hE⟩, ⟨?_, hF⟩, fun a => Good.sum_ten⟩
  · simpa using key 1 0 a
  · simpa using key 0 1 a
  · rw [good_E.sum_ten, hE]
    ring
  · rw [good_F.sum_ten, hF]
    ring

end Arche.Developments.AddingAndScaling.Claim1
