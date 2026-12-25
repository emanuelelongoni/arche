import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhichRemaindersOccur

/-!
Certificates for the fixed drills of
`library/drills/dev.ring.crt.pair.which-remainders-occur.yaml`.

For integers `x` and `m > 0`, `x % m` is the remainder of `x` on division by `m`, from `0` to `m - 1`,
also for negative `x`.
-/

/-- Some integer leaves the remainder `r` on division by `m` and `s` on division by `n`. -/
def Occurs (m n r s : ℤ) : Prop := ∃ x : ℤ, x % m = r ∧ x % n = s

/-- For remainders `r` modulo `10` and `s` modulo `15`, the pair occurs if and only if `5` divides
`r - s`. -/
theorem occurs_ten_fifteen {r s : ℤ} (hr : 0 ≤ r) (hr' : r < 10) (hs : 0 ≤ s) (hs' : s < 15) :
    Occurs 10 15 r s ↔ 5 ∣ r - s := by
  constructor
  · rintro ⟨x, h, h'⟩
    omega
  · rintro ⟨k, hk⟩
    -- `r - s = 5k = 15k - 10k`, so `r + 10k = s + 15k`
    exact ⟨r + 10 * k, by omega, by omega⟩

/-- `which-pairs-occur`: for the divisors `10` and `15` the pairs `(3, 8)`, `(7, 12)` and `(0, 10)`
occur, and `(4, 6)` and `(9, 1)` do not. The greatest common divisor is `5`, a pair of remainders
occurs if and only if `5` divides the difference, the five differences are those named, and `23`, `27`
and `10` have the three pairs. For the two wrong options the remainders on division by `5` would have to
be both `4` and `1`. -/
theorem which_pairs_occur :
    (Occurs 10 15 3 8 ∧ Occurs 10 15 7 12 ∧ ¬ Occurs 10 15 4 6 ∧ Occurs 10 15 0 10 ∧
      ¬ Occurs 10 15 9 1) ∧
    Int.gcd 10 15 = 5 ∧
    (∀ r s : ℤ, 0 ≤ r → r < 10 → 0 ≤ s → s < 15 → (Occurs 10 15 r s ↔ 5 ∣ r - s)) ∧
    ((3 : ℤ) - 8 = -5 ∧ (7 : ℤ) - 12 = -5 ∧ (4 : ℤ) - 6 = -2 ∧ (0 : ℤ) - 10 = -10 ∧
      (9 : ℤ) - 1 = 8) ∧
    (((23 : ℤ) % 10 = 3 ∧ (23 : ℤ) % 15 = 8) ∧ ((27 : ℤ) % 10 = 7 ∧ (27 : ℤ) % 15 = 12) ∧
      ((10 : ℤ) % 10 = 0 ∧ (10 : ℤ) % 15 = 10)) ∧
    (∀ x : ℤ, (x % 10 = 4 → x % 5 = 4) ∧ (x % 15 = 6 → x % 5 = 1) ∧
      (x % 10 = 9 → x % 5 = 4) ∧ (x % 15 = 1 → x % 5 = 1)) := by
  refine ⟨⟨⟨23, by norm_num⟩, ⟨27, by norm_num⟩, ?_, ⟨10, by norm_num⟩, ?_⟩, by decide,
    fun r s h₁ h₂ h₃ h₄ => occurs_ten_fifteen h₁ h₂ h₃ h₄, by norm_num, by norm_num,
    fun x => by omega⟩
  · rw [occurs_ten_fifteen] <;> norm_num
  · rw [occurs_ten_fifteen] <;> norm_num

/-- `find-a-common-number`: the smallest integers `x ≥ 0` with the two remainders are `40`, `31` and
`17`. In each row the difference of the remainders is split as in the explanation, this gives the
solutions `-5`, `-11` and `-7`, and all solutions are found from these by adding the multiples of the
least common multiple `45`, `42` and `24`. -/
theorem find_a_common_number :
    (IsLeast {x : ℤ | 0 ≤ x ∧ x % 9 = 4 ∧ x % 15 = 10} 40 ∧
      IsLeast {x : ℤ | 0 ≤ x ∧ x % 14 = 3 ∧ x % 21 = 10} 31 ∧
      IsLeast {x : ℤ | 0 ≤ x ∧ x % 6 = 5 ∧ x % 8 = 1} 17) ∧
    (((4 : ℤ) - 10 = -6 ∧ (-6 : ℤ) = 9 - 15 ∧ (4 : ℤ) - 9 = -5 ∧ (10 : ℤ) - 15 = -5) ∧
      ((3 : ℤ) - 10 = -7 ∧ (-7 : ℤ) = 14 - 21 ∧ (3 : ℤ) - 14 = -11 ∧ (-11 : ℤ) + 42 = 31) ∧
      ((5 : ℤ) - 1 = 4 ∧ (4 : ℤ) = 12 - 8 ∧ (5 : ℤ) - 12 = -7 ∧ (-7 : ℤ) + 24 = 17)) ∧
    (Int.lcm 9 15 = 45 ∧ Int.lcm 14 21 = 42 ∧ Int.lcm 6 8 = 24) ∧
    (∀ x : ℤ, (x % 9 = 4 ∧ x % 15 = 10) ↔ ∃ k : ℤ, x = -5 + 45 * k) ∧
    (∀ x : ℤ, (x % 14 = 3 ∧ x % 21 = 10) ↔ ∃ k : ℤ, x = -11 + 42 * k) ∧
    (∀ x : ℤ, (x % 6 = 5 ∧ x % 8 = 1) ↔ ∃ k : ℤ, x = -7 + 24 * k) := by
  refine ⟨⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩, by norm_num, by decide,
    fun x => ⟨fun h => ⟨(x + 5) / 45, by omega⟩, ?_⟩,
    fun x => ⟨fun h => ⟨(x + 11) / 42, by omega⟩, ?_⟩,
    fun x => ⟨fun h => ⟨(x + 7) / 24, by omega⟩, ?_⟩⟩
  · rintro x ⟨h₀, h₁, h₂⟩
    omega
  · rintro x ⟨h₀, h₁, h₂⟩
    omega
  · rintro x ⟨h₀, h₁, h₂⟩
    omega
  all_goals
    rintro ⟨k, rfl⟩
    omega

/-- If some element is `t` modulo `I` and `0` modulo `J`, then `t` lies in `I + J`, and conversely. -/
theorem occurs_zero_iff {R : Type*} [CommRing R] (I J : Ideal R) (t : R) :
    (∃ x : R, x - t ∈ I ∧ x - 0 ∈ J) ↔ t ∈ I ⊔ J := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x, hI, hJ⟩
    exact ⟨-(x - t), I.neg_mem hI, x - 0, hJ, by ring⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨j, by simpa using I.neg_mem hi, by simpa using hj⟩

/-- `one-pair-decides`: the answer is no. In every commutative ring the hypothesis says exactly that `2`
lies in `I + J`. For `I = J = (2)` in the integers the number `0` is `2` modulo `I` and `0` modulo `J`,
but no integer is `1` modulo `I` and `0` modulo `J`. With `1` in place of `2` the answer would be yes, in
every commutative ring, because then `1` lies in `I + J`. -/
theorem one_pair_decides :
    (¬ ∀ (R : Type) [CommRing R] (I J : Ideal R), (∃ x : R, x - 2 ∈ I ∧ x - 0 ∈ J) →
      ∀ r s : R, ∃ x : R, x - r ∈ I ∧ x - s ∈ J) ∧
    (∀ (R : Type*) [CommRing R] (I J : Ideal R),
      (∃ x : R, x - 2 ∈ I ∧ x - 0 ∈ J) ↔ 2 ∈ I ⊔ J) ∧
    ((0 : ℤ) - 2 ∈ Ideal.span {(2 : ℤ)} ∧ (0 : ℤ) - 0 ∈ Ideal.span {(2 : ℤ)} ∧
      ¬ ∃ x : ℤ, x - 1 ∈ Ideal.span {(2 : ℤ)} ∧ x - 0 ∈ Ideal.span {(2 : ℤ)}) ∧
    (∀ (R : Type*) [CommRing R] (I J : Ideal R), (∃ x : R, x - 1 ∈ I ∧ x - 0 ∈ J) →
      1 ∈ I ⊔ J ∧ ∀ r s : R, ∃ x : R, x - r ∈ I ∧ x - s ∈ J) := by
  have example_two : (0 : ℤ) - 2 ∈ Ideal.span {(2 : ℤ)} ∧ (0 : ℤ) - 0 ∈ Ideal.span {(2 : ℤ)} ∧
      ¬ ∃ x : ℤ, x - 1 ∈ Ideal.span {(2 : ℤ)} ∧ x - 0 ∈ Ideal.span {(2 : ℤ)} := by
    simp only [Ideal.mem_span_singleton]
    refine ⟨by norm_num, by norm_num, ?_⟩
    rintro ⟨x, h, h'⟩
    omega
  refine ⟨fun H => example_two.2.2 (H ℤ _ _ ⟨0, example_two.1, example_two.2.1⟩ 1 0),
    fun R _ I J => occurs_zero_iff I J 2, example_two, fun R _ I J h => ?_⟩
  have one_mem := (occurs_zero_iff I J 1).1 h
  refine ⟨one_mem, fun r s => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 one_mem
  refine ⟨r * b + s * a, ?_, ?_⟩
  · have e : r * b + s * a - r = (s - r) * a := by linear_combination r * hab
    exact e ▸ I.mul_mem_left _ ha
  · have e : r * b + s * a - s = (r - s) * b := by linear_combination s * hab
    exact e ▸ J.mul_mem_left _ hb

/-- `solvable-in-integers`: `15u - 21v = c` has integer solutions for `c = 3`, `6` and `-9`, and none for
`c = 1` and `10`. The left side is always a multiple of `3`, `15 · 3 - 21 · 2 = 3`, and multiplying `u`
and `v` by `k` gives `3k`. So the numbers that come out are exactly the multiples of `3`. -/
theorem solvable_in_integers :
    ((¬ ∃ u v : ℤ, 15 * u - 21 * v = 1) ∧ (∃ u v : ℤ, 15 * u - 21 * v = 3) ∧
      (∃ u v : ℤ, 15 * u - 21 * v = 6) ∧ (¬ ∃ u v : ℤ, 15 * u - 21 * v = 10) ∧
      (∃ u v : ℤ, 15 * u - 21 * v = -9)) ∧
    (∀ u v : ℤ, 3 ∣ 15 * u - 21 * v) ∧
    (15 : ℤ) * 3 - 21 * 2 = 3 ∧
    (∀ k : ℤ, 15 * (3 * k) - 21 * (2 * k) = 3 * k) ∧
    (∀ c : ℤ, (∃ u v : ℤ, 15 * u - 21 * v = c) ↔ 3 ∣ c) ∧
    (¬ (3 : ℤ) ∣ 1 ∧ ¬ (3 : ℤ) ∣ 10) := by
  have left (u v : ℤ) : 3 ∣ 15 * u - 21 * v := by omega
  have multiples (k : ℤ) : 15 * (3 * k) - 21 * (2 * k) = 3 * k := by ring
  have key (c : ℤ) : (∃ u v : ℤ, 15 * u - 21 * v = c) ↔ 3 ∣ c := by
    constructor
    · rintro ⟨u, v, rfl⟩
      exact left u v
    · rintro ⟨k, rfl⟩
      exact ⟨3 * k, 2 * k, multiples k⟩
  refine ⟨?_, left, by norm_num, multiples, key, by norm_num⟩
  simp only [key]
  norm_num

end Arche.Drills.Items.WhichRemaindersOccur
