import Mathlib

/-!
grp.foundations.laws-of-exponents.proof-same-start-same-step

Two maps on the integers with the same start and the same step are equal. The laws of exponents
follow. Mathlib's `zpow_add`, `zpow_neg`, `zpow_mul` and `Commute.mul_zpow` are not used.
-/

namespace Arche.Lessons.Foundations.SameStartSameStep

variable {G : Type*} [Group G]

/-- Step 1. Two maps on ℤ with the same value at 0 and the same step `c` are equal. -/
theorem sameMap (c : G) (f g : ℤ → G) (start : f 0 = g 0)
    (hf : ∀ n, f (n + 1) = f n * c) (hg : ∀ n, g (n + 1) = g n * c) : f = g := by
  funext n
  induction n using Int.induction_on with
  | zero => exact start
  | succ n ih => rw [hf, hg, ih]
  | pred n ih =>
    apply mul_right_cancel (b := c)
    rw [← hf, ← hg, sub_add_cancel]
    exact ih

/-- The definition of the powers in grp.foundations.integer-powers: a⁻ᵏ is the k-th power of the
inverse. Mathlib starts from the inverse of the k-th power. -/
theorem negative (a : G) (k : ℕ) : a ^ (-(k : ℤ)) = a⁻¹ ^ k := by
  cases k with
  | zero => rw [Nat.cast_zero, neg_zero, zpow_zero, pow_zero]
  | succ k => rw [inv_pow]; exact zpow_negSucc a k

/-- Step 2. The only place where negative powers are opened. -/
theorem step (a : G) (n : ℤ) : a ^ (n + 1) = a ^ n * a := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [← Nat.cast_succ, zpow_natCast, zpow_natCast, pow_succ]
  · cases k with
    | zero => rw [Nat.cast_zero, neg_zero, zero_add, zpow_zero, one_mul, zpow_one]
    | succ k =>
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring, negative, negative,
        pow_succ, inv_mul_cancel_right]

/-- Step 3. Law 1. -/
theorem add (a : G) (m n : ℤ) : a ^ m * a ^ n = a ^ (m + n) :=
  congrFun (sameMap a (fun n => a ^ m * a ^ n) (fun n => a ^ (m + n))
    (by simp only [zpow_zero, mul_one, add_zero])
    (fun n => by simp only [step, mul_assoc])
    (fun n => by simp only [← add_assoc, step])) n

/-- Step 4. Law 2. -/
theorem neg (a : G) (n : ℤ) : (a ^ n)⁻¹ = a ^ (-n) :=
  inv_eq_of_mul_eq_one_right (by rw [add, add_neg_cancel, zpow_zero])

/-- Step 5. Law 3. -/
theorem mul (a : G) (m n : ℤ) : (a ^ m) ^ n = a ^ (m * n) :=
  congrFun (sameMap (a ^ m) (fun n => (a ^ m) ^ n) (fun n => a ^ (m * n))
    (by simp only [zpow_zero, mul_zero])
    (step (a ^ m))
    (fun n => by simp only [mul_add, mul_one, add])) n

/-- Step 6, first half. An element that commutes with `b` commutes with its powers. -/
theorem slide {a b : G} (h : a * b = b * a) (n : ℤ) : a * b ^ n = b ^ n * a :=
  congrFun (sameMap b (fun n => a * b ^ n) (fun n => b ^ n * a)
    (by simp only [zpow_zero, mul_one, one_mul])
    (fun n => by simp only [step, mul_assoc])
    (fun n => by simp only [step, mul_assoc, h])) n

/-- Step 6. Law 4. -/
theorem prod {a b : G} (h : a * b = b * a) (n : ℤ) : (a * b) ^ n = a ^ n * b ^ n :=
  congrFun (sameMap (a * b) (fun n => (a * b) ^ n) (fun n => a ^ n * b ^ n)
    (by simp only [zpow_zero, mul_one])
    (step (a * b))
    (fun n => by
      calc a ^ (n + 1) * b ^ (n + 1) = a ^ n * (a * b ^ n) * b := by simp only [step, mul_assoc]
        _ = a ^ n * b ^ n * (a * b) := by rw [slide h]; simp only [mul_assoc])) n

/-- grp.foundations.laws-of-exponents, for every group. The four laws, that two powers of one
element commute, and that law 4 fails for some elements that do not commute. -/
theorem lawsOfExponents :
    (∀ (G : Type*) [Group G] (a b : G),
      (∀ m n : ℤ, a ^ m * a ^ n = a ^ (m + n)) ∧
      (∀ n : ℤ, (a ^ n)⁻¹ = a ^ (-n)) ∧
      (∀ m n : ℤ, (a ^ m) ^ n = a ^ (m * n)) ∧
      (a * b = b * a → ∀ n : ℤ, (a * b) ^ n = a ^ n * b ^ n) ∧
      ∀ m n : ℤ, a ^ m * a ^ n = a ^ n * a ^ m) ∧
    ∃ a b : Equiv.Perm (Fin 3), (a * b) ^ (2 : ℤ) ≠ a ^ (2 : ℤ) * b ^ (2 : ℤ) := by
  refine ⟨fun G _ a b => ⟨add a, neg a, mul a, prod, fun m n => ?_⟩,
    Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  · rw [add, add_comm, ← add]
  · simp only [zpow_ofNat]
    decide

end Arche.Lessons.Foundations.SameStartSameStep
