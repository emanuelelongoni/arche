import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoIslands.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.spec.pieces.two-islands`, stated at the end of the section
"Would squaring have been enough?". The formula is `e - e² = 3u² + 4u³` for `u = a - a²`. With the sign
minus before `4u³` it is false, already for `a = 2` in the integers, and this is proved too.
-/

/-- One step of the correction. -/
def step {R : Type*} [CommRing R] (a : R) : R := 3 * a ^ 2 - 2 * a ^ 3

theorem mistake {R : Type*} [CommRing R] (a : R) :
    step a - step a ^ 2 = 3 * (a - a ^ 2) ^ 2 + 4 * (a - a ^ 2) ^ 3 := by
  unfold step
  ring

/-- After `k` steps the mistake is a multiple of the power `2 ^ k` of the first one. -/
theorem dvd_iterate {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    (a - a ^ 2) ^ 2 ^ k ∣ step^[k] a - (step^[k] a) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', mistake, pow_succ 2 k, pow_mul]
    refine (pow_dvd_pow_of_dvd ih 2).trans ⟨3 + 4 * (step^[k] a - (step^[k] a) ^ 2), ?_⟩
    ring

/-- The claim `m3`, with the sign corrected. -/
theorem certificate :
    -- the new mistake
    (∀ (R : Type*) [CommRing R] (a : R),
      step a - step a ^ 2 = 3 * (a - a ^ 2) ^ 2 + 4 * (a - a ^ 2) ^ 3) ∧
    -- with a minus sign the formula is false
    (¬ ∀ a : ℤ, step a - step a ^ 2 = 3 * (a - a ^ 2) ^ 2 - 4 * (a - a ^ 2) ^ 3) ∧
    -- the real function
    (step (0 : ℝ) = 0 ∧ step (1 : ℝ) = 1 ∧
      HasDerivAt (step : ℝ → ℝ) 0 0 ∧ HasDerivAt (step : ℝ → ℝ) 0 1) ∧
    -- finitely many steps are enough, and from then on nothing changes
    (∀ (R : Type*) [CommRing R] (a : R), IsNilpotent (a - a ^ 2) →
      ∃ n : ℕ, ∀ k ≥ n, (step^[k] a) ^ 2 = step^[k] a) := by
  have hd : ∀ x : ℝ, HasDerivAt (step : ℝ → ℝ) (6 * x - 6 * x ^ 2) x := fun x => by
    have : HasDerivAt (step : ℝ → ℝ) _ x :=
      ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)
    convert this using 1
    push_cast
    ring
  refine ⟨fun R _ => mistake, fun h => ?_, ⟨by simp [step], by norm_num [step], ?_, ?_⟩,
    fun R _ a ⟨n, hn⟩ => ⟨n, fun k hk => ?_⟩⟩
  · exact absurd (h 2) (by norm_num [step])
  · simpa using hd 0
  · simpa using hd 1
  · have h0 : (a - a ^ 2) ^ 2 ^ k = 0 :=
      pow_eq_zero_of_le (hk.trans Nat.lt_two_pow_self.le) hn
    have := dvd_iterate a k
    rw [h0, zero_dvd_iff] at this
    exact (sub_eq_zero.1 this).symm

end Arche.Developments.TwoIslands.Claim3
