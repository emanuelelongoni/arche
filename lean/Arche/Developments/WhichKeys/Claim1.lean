import Mathlib.Algebra.Group.Int.Even
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.WhichKeys.Claim1

/-!
Certificate for the claim `m1` of `dev.alg.structures.homomorphisms.which-keys`, stated in the
opening. "The smallest set with a property" is Mathlib's `IsLeast`: the set has the property and is
contained in every set that has it.
-/

/-- The sets of integers that are closed under the key `+`. -/
def ClosedAdd (S : Set ℤ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S

/-- The sets of integers that are closed under the key `-`, which subtracts. -/
def ClosedSub (S : Set ℤ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S

/-- What can stand on the sheet: sums of some sixes and some tens, at least one in all. -/
def sheet : Set ℤ := {x | ∃ a b : ℕ, 0 < a + b ∧ x = 6 * a + 10 * b}

/-- A set that is closed under `+` contains the positive multiples of its elements. -/
theorem multiples {S : Set ℤ} (h : ClosedAdd S) {x : ℤ} (hx : x ∈ S) (k : ℕ) :
    x * (k + 1 : ℕ) ∈ S := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have := h _ ih _ hx
    rwa [show x * ((k + 1 : ℕ) : ℤ) + x = x * ((k + 1 + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- `sheet` is the smallest set that contains 6 and 10 and is closed under `+`. -/
theorem sheet_least : IsLeast {S : Set ℤ | 6 ∈ S ∧ 10 ∈ S ∧ ClosedAdd S} sheet := by
  refine ⟨⟨⟨1, 0, by simp, by simp⟩, ⟨0, 1, by simp, by simp⟩, ?_⟩, ?_⟩
  · rintro _ ⟨a, b, h, rfl⟩ _ ⟨c, d, -, rfl⟩
    exact ⟨a + c, b + d, by omega, by push_cast; ring⟩
  · rintro S ⟨h6, h10, hS⟩ _ ⟨a, b, h, rfl⟩
    rcases a with _ | a <;> rcases b with _ | b
    · simp at h
    · simpa using multiples hS h10 b
    · simpa using multiples hS h6 a
    · exact hS _ (multiples hS h6 a) _ (multiples hS h10 b)

/-- From 16 on, every even number is 16, 18 or 20 and some sixes. -/
theorem even_large {x : ℤ} (h : Even x) (hx : 16 ≤ x) : x ∈ sheet := by
  obtain ⟨m, rfl⟩ := h
  have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h3 with h | h | h
  · exact ⟨(m / 3).toNat, 0, by omega, by omega⟩
  · exact ⟨((m - 10) / 3).toNat, 2, by omega, by omega⟩
  · exact ⟨((m - 5) / 3).toNat, 1, by omega, by omega⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the smallest set that contains 6 and 10 and is closed under `+`: it has only even elements,
    -- and it misses exactly four even positive integers
    (∃ S, IsLeast {S : Set ℤ | 6 ∈ S ∧ 10 ∈ S ∧ ClosedAdd S} S ∧ (∀ x ∈ S, Even x) ∧
      {x | 0 < x ∧ Even x ∧ x ∉ S} = {2, 4, 8, 14}) ∧
    -- the smallest set that contains 6 and 10 and is closed under `+` and `-`
    IsLeast {S : Set ℤ | 6 ∈ S ∧ 10 ∈ S ∧ ClosedAdd S ∧ ClosedSub S} {x | Even x} ∧
    -- the smallest set that contains 6, 10 and 1 and is closed under `+` and `-`
    IsLeast {S : Set ℤ | 6 ∈ S ∧ 10 ∈ S ∧ 1 ∈ S ∧ ClosedAdd S ∧ ClosedSub S} Set.univ := by
  -- a set that is closed under both keys contains the multiples of its elements
  have all {S : Set ℤ} (ha : ClosedAdd S) (hs : ClosedSub S) {x : ℤ} (hx : x ∈ S) (m : ℤ) :
      x * m ∈ S := by
    have h0 : (0 : ℤ) ∈ S := by simpa using hs x hx x hx
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m <;> rcases k with _ | k
    · simpa using h0
    · exact multiples ha hx k
    · simpa using h0
    · have := hs _ h0 _ (multiples ha hx k)
      rwa [zero_sub, ← mul_neg] at this
  refine ⟨⟨sheet, sheet_least, ?_, ?_⟩, ⟨⟨by decide, by decide, fun x hx y hy => hx.add hy,
    fun x hx y hy => hx.sub hy⟩, ?_⟩, ⟨⟨trivial, trivial, trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ => trivial⟩, ?_⟩⟩
  · rintro _ ⟨a, b, -, rfl⟩
    exact ⟨3 * a + 5 * b, by ring⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, he, hx⟩
      have h16 : x < 16 := lt_of_not_ge fun h => hx (even_large he h)
      have h6 : x ≠ 6 := fun h => hx ⟨1, 0, by simp, by simp [h]⟩
      have h10 : x ≠ 10 := fun h => hx ⟨0, 1, by simp, by simp [h]⟩
      have h12 : x ≠ 12 := fun h => hx ⟨2, 0, by simp, by simp [h]⟩
      obtain ⟨m, rfl⟩ := he
      omega
    · intro h
      refine ⟨by omega, ?_, ?_⟩
      · rcases h with rfl | rfl | rfl | rfl <;> decide
      · rintro ⟨a, b, hab, rfl⟩
        omega
  · rintro S ⟨h6, h10, ha, hs⟩ x ⟨m, rfl⟩
    -- 10 - 6 = 4 and 6 - 4 = 2
    have h2 : (2 : ℤ) ∈ S := by simpa using hs 6 h6 _ (hs 10 h10 6 h6)
    simpa [two_mul] using all ha hs h2 m
  · rintro S ⟨-, -, h1, ha, hs⟩ x -
    simpa using all ha hs h1 x

end Arche.Developments.WhichKeys.Claim1
