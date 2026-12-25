import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.OneAndAll.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.spaces.solutions.one-and-all`, stated in
"Maps can be added too".
-/

/-- The shift: it leaves out the first term of a sequence, so `a (n + 1)` stands at the place
`n`. -/
def L (K : Type*) [Field K] : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun a n := a (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map that changes nothing. -/
abbrev one (K : Type*) [Field K] : (ℕ → K) →ₗ[K] (ℕ → K) := LinearMap.id

/-- The shift multiplies a sequence by `r` exactly when the sequence is `c r^n`. -/
theorem shift_eq_smul_iff {K : Type*} [Field K] (r : K) (a : ℕ → K) :
    L K a = r • a ↔ ∃ c, ∀ n, a n = c * r ^ n := by
  constructor
  · intro h
    refine ⟨a 0, fun n => ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      have e : a (n + 1) = r * a n := congrFun h n
      rw [e, ih]
      ring
  · rintro ⟨c, hc⟩
    funext n
    change a (n + 1) = r * a n
    rw [hc, hc]
    ring

/-- A sequence with the rule is `(3 a_0 - a_1) 2^n + (a_1 - 2 a_0) 3^n`. -/
theorem eq_of_rule {K : Type*} [Field K] {a : ℕ → K}
    (h : ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) (n : ℕ) :
    a n = (3 * a 0 - a 1) * 2 ^ n + (a 1 - 2 * a 0) * 3 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => ring
  | one => ring
  | more n ih₀ ih₁ =>
    rw [h, ih₁, ih₀]
    ring

/-- The claim `m5`, for every field `K`, so also for the rational numbers. -/
theorem certificate (K : Type*) [Field K] :
    -- the shift
    (∀ (a : ℕ → K) (n : ℕ), L K a n = a (n + 1)) ∧
    -- `L o L - 5 L + 6 = (L - 2) o (L - 3) = (L - 3) o (L - 2)`
    (L K ∘ₗ L K - (5 : K) • L K + (6 : K) • one K
      = (L K - (2 : K) • one K) ∘ₗ (L K - (3 : K) • one K)) ∧
    (L K ∘ₗ L K - (5 : K) • L K + (6 : K) • one K
      = (L K - (3 : K) • one K) ∘ₗ (L K - (2 : K) • one K)) ∧
    -- its kernel consists of the sequences with the rule
    (∀ a : ℕ → K, (L K ∘ₗ L K - (5 : K) • L K + (6 : K) • one K) a = 0 ↔
      ∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) ∧
    -- these are exactly the `p 2^n + q 3^n`
    (∀ a : ℕ → K, (∀ n, a (n + 2) = 5 * a (n + 1) - 6 * a n) ↔
      ∃ p q : K, ∀ n, a n = p * 2 ^ n + q * 3 ^ n) ∧
    -- and `p` and `q` are determined by the first two terms
    (∀ (a : ℕ → K) (p q : K), (∀ n, a n = p * 2 ^ n + q * 3 ^ n) →
      q = a 1 - 2 * a 0 ∧ p = 3 * a 0 - a 1) ∧
    -- the sequences that the shift multiplies by 3, and by 2
    (∀ a : ℕ → K, L K a = (3 : K) • a ↔ ∃ c, ∀ n, a n = c * 3 ^ n) ∧
    (∀ a : ℕ → K, L K a = (2 : K) • a ↔ ∃ c, ∀ n, a n = c * 2 ^ n) := by
  refine ⟨fun _ _ => rfl, ?_, ?_, fun a => ?_, fun a => ⟨fun h => ⟨_, _, eq_of_rule h⟩, ?_⟩,
    fun a p q h => ?_, shift_eq_smul_iff 3, shift_eq_smul_iff 2⟩
  · refine LinearMap.ext fun a => funext fun n => ?_
    change a (n + 2) - 5 * a (n + 1) + 6 * a n
      = (a (n + 2) - 3 * a (n + 1)) - 2 * (a (n + 1) - 3 * a n)
    ring
  · refine LinearMap.ext fun a => funext fun n => ?_
    change a (n + 2) - 5 * a (n + 1) + 6 * a n
      = (a (n + 2) - 2 * a (n + 1)) - 3 * (a (n + 1) - 2 * a n)
    ring
  · constructor
    · intro h n
      have e : a (n + 2) - 5 * a (n + 1) + 6 * a n = 0 := congrFun h n
      linear_combination e
    · intro h
      funext n
      change a (n + 2) - 5 * a (n + 1) + 6 * a n = 0
      linear_combination h n
  · rintro ⟨p, q, h⟩ n
    rw [h, h, h]
    ring
  · have h0 := h 0
    have h1 := h 1
    simp only [pow_zero, pow_one, mul_one] at h0 h1
    exact ⟨by linear_combination 2 * h0 - h1, by linear_combination h1 - 3 * h0⟩

end Arche.Developments.OneAndAll.Claim5
