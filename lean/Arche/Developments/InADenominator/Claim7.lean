import Arche.Developments.InADenominator.Claim3
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InADenominator.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.points.fractions.in-a-denominator`, stated in the problem "The digit sum
does not see the point". `Claim3.decimals` is the ring of all `a / 10 ^ k`.
-/

open Localization
open Arche.Lessons.First.W6Points Fractions
open Claim3 (decimals mem_decimals)

theorem coe_ten : ((10 : decimals) : ℚ) = 10 := rfl

/-- Every homomorphism is known from `φ(a/10ᵏ) · 10ᵏ = a`. -/
theorem value {A : Type*} [Ring A] (φ : decimals →+* A) (x : decimals) (a : ℤ) (k : ℕ)
    (h : (x : ℚ) = a / 10 ^ k) : φ x * 10 ^ k = a := by
  have e : x * 10 ^ k = (a : decimals) := Subtype.ext (by
    push_cast
    rw [h, coe_ten, div_mul_cancel₀ _ (by positivity)])
  have := congrArg φ e
  rwa [map_mul, map_pow, map_ofNat, map_intCast] at this

/-- `10` has an inverse in `ℤ/n` exactly if `n` is divisible neither by `2` nor by `5`. -/
theorem ten_unit (n : ℕ) : IsUnit (10 : ZMod n) ↔ ¬ 2 ∣ n ∧ ¬ 5 ∣ n := by
  have : ((10 : ℕ) : ZMod n) = 10 := by norm_num
  rw [← this, ZMod.isUnit_iff_coprime, show 10 = 2 * 5 by norm_num, Nat.coprime_mul_iff_left,
    Nat.prime_two.coprime_iff_not_dvd, Nat.prime_five.coprime_iff_not_dvd]

/-- If `10` has an inverse, there is at most one homomorphism. -/
theorem unique_hom {A : Type*} [Ring A] (h : IsUnit (10 : A)) (φ ψ : decimals →+* A) : φ = ψ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨a, k, hx⟩ := (mem_decimals x).1 x.2
  exact (h.pow k).mul_right_cancel ((value φ x a k hx).trans (value ψ x a k hx).symm)

theorem exists_iff (n : ℕ) : Nonempty (decimals →+* ZMod n) ↔ IsUnit (10 : ZMod n) := by
  constructor
  · rintro ⟨φ⟩
    have mem : (1 / 10 : ℚ) ∈ decimals := (mem_decimals _).2 ⟨1, 1, by norm_num⟩
    have h := value φ ⟨_, mem⟩ 1 1 (by norm_num)
    generalize φ ⟨_, mem⟩ = y at h
    rw [pow_one, Int.cast_one] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · intro h
    obtain ⟨F, -⟩ := (fractions_universal (Submonoid.powers (10 : ℤ)) (Int.castRingHom (ZMod n))).1.1.2 (by
      rintro _ ⟨k, rfl⟩
      simpa using h.pow k)
    obtain ⟨e, -⟩ := Claim3.fractions_equiv (Submonoid.powers 10) Claim3.zero_ten
    exact ⟨F.comp (e.symm.toRingHom : decimals →+* _)⟩

/-- The power `10ᵏ` for an integer `k`, as an element of the ring of the decimals. -/
def tenPow (k : ℤ) : decimals := ⟨10 ^ k, by
  rw [mem_decimals]
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨10 ^ m, 0, by simp⟩
  · exact ⟨1, m, by simp⟩⟩

theorem tenPow_mul (k l : ℤ) : tenPow k * tenPow l = tenPow (k + l) :=
  Subtype.ext (zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0) k l).symm

theorem tenPow_natCast (m : ℕ) : tenPow m = 10 ^ m := Subtype.ext (by simp [tenPow, coe_ten])

/-- If `10` goes to `ε` with `ε² = 1`, then `10ᵏ` goes to `ε` to the distance of `k` from `0`. -/
theorem hom_tenPow {A : Type*} [CommRing A] (h : (10 : A) * 10 = 1) (φ : decimals →+* A) (k : ℤ) :
    φ (tenPow k) = 10 ^ k.natAbs := by
  have pos : ∀ m : ℕ, φ (tenPow m) = 10 ^ m := fun m => by rw [tenPow_natCast, map_pow, map_ofNat]
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [pos, Int.natAbs_natCast]
  · have e : φ (tenPow (-m)) * 10 ^ m = 1 := by
      rw [← pos, ← map_mul, tenPow_mul, neg_add_cancel, ← Nat.cast_zero, pos, pow_zero]
    have e2 : (10 : A) ^ m * 10 ^ m = 1 := by rw [← mul_pow, h, one_pow]
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    linear_combination 10 ^ m * e - φ (tenPow (-m)) * e2

/-- The value of a sum of digits times powers of `10`. -/
theorem hom_sum {A : Type*} [Ring A] (φ : decimals →+* A) (s : Finset ℤ) (d : ℤ → ℤ) :
    φ (∑ k ∈ s, d k * tenPow k) = ∑ k ∈ s, d k * φ (tenPow k) := by
  simp only [map_sum, map_mul, map_intCast]

theorem hom_nine (φ : decimals →+* ZMod 9) (k : ℤ) : φ (tenPow k) = 1 := by
  rw [hom_tenPow (by decide), show (10 : ZMod 9) = 1 by decide, one_pow]

theorem hom_eleven (φ : decimals →+* ZMod 11) (k : ℤ) : φ (tenPow k) = (-1) ^ k.natAbs := by
  rw [hom_tenPow (by decide), show (10 : ZMod 11) = -1 by decide]

/-- The claim `m7`. The sign `(-1)ᵏ` for an integer `k` is `1` for even and `-1` for odd `k`. -/
theorem certificate :
    (decimals : Set ℚ) = {q : ℚ | ∃ (a : ℤ) (k : ℕ), q = a / 10 ^ k} ∧
    (∀ n : ℕ, 1 ≤ n → (Nonempty (decimals →+* ZMod n) ↔ ¬ 2 ∣ n ∧ ¬ 5 ∣ n) ∧
      (¬ 2 ∣ n ∧ ¬ 5 ∣ n → ∃! _φ : decimals →+* ZMod n, True)) ∧
    (∀ k : ℤ, (tenPow k : ℚ) = 10 ^ k) ∧
    -- the digit sum
    (∀ φ : decimals →+* ZMod 9, (∀ k, φ (tenPow k) = 1) ∧
      ∀ (s : Finset ℤ) (d : ℤ → ℤ), φ (∑ k ∈ s, d k * tenPow k) = ∑ k ∈ s, (d k : ZMod 9)) ∧
    -- the sum with alternating signs
    (∀ φ : decimals →+* ZMod 11,
      (∀ k, (Even k → φ (tenPow k) = 1) ∧ (Odd k → φ (tenPow k) = -1)) ∧
      ∀ (s : Finset ℤ) (d : ℤ → ℤ), φ (∑ k ∈ s, d k * tenPow k) =
        ∑ k ∈ s, ((Int.negOnePow k : ℤ) : ZMod 11) * d k) ∧
    -- the product
    (1.2 * 3.45 = (4.14 : ℚ)) ∧
    (∀ (φ : decimals →+* ZMod 11) (x y z w : decimals),
      (x : ℚ) = 1.2 → (y : ℚ) = 3.45 → (z : ℚ) = 4.41 → (w : ℚ) = 4.14 →
      φ x = -1 ∧ φ y = 4 ∧ φ z = 1 ∧ φ w = -4) ∧
    (1 : ZMod 11) ≠ -4 ∧
    (∀ (φ : decimals →+* ZMod 9) (z w : decimals), (z : ℚ) = 4.41 → (w : ℚ) = 4.14 → φ w = φ z) ∧
    ∀ q ∈ ({1.2, 3.45, 4.41, 4.14} : Set ℚ), q ∈ decimals := by
  have sign : ∀ (φ : decimals →+* ZMod 11) (k : ℤ),
      (Even k → φ (tenPow k) = 1) ∧ (Odd k → φ (tenPow k) = -1) := fun φ k => by
    rw [hom_eleven]
    exact ⟨fun h => (Int.natAbs_even.2 h).neg_one_pow, fun h => (Int.natAbs_odd.2 h).neg_one_pow⟩
  refine ⟨Set.ext mem_decimals, fun n _ => ⟨(exists_iff n).trans (ten_unit n), fun h => ?_⟩,
    fun _ => rfl, fun φ => ⟨hom_nine φ, fun s d => ?_⟩, fun φ => ⟨sign φ, fun s d => ?_⟩, by norm_num,
    fun φ x y z w hx hy hz hw => ⟨?_, ?_, ?_, ?_⟩, by decide, fun φ z w hz hw => ?_, ?_⟩
  · have u := (ten_unit n).2 h
    obtain ⟨φ⟩ := (exists_iff n).2 u
    exact ⟨φ, trivial, fun ψ _ => unique_hom u ψ φ⟩
  · rw [hom_sum]
    simp only [hom_nine, mul_one]
  · rw [hom_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    congr 1
    rcases Int.even_or_odd k with h | h
    · rw [(sign φ k).1 h, Int.negOnePow_even k h]; simp
    · rw [(sign φ k).2 h, Int.negOnePow_odd k h]; simp
  · have := value φ x 12 1 (by rw [hx]; norm_num)
    revert this; generalize φ x = t; revert t; decide
  · have := value φ y 345 2 (by rw [hy]; norm_num)
    revert this; generalize φ y = t; revert t; decide
  · have := value φ z 441 2 (by rw [hz]; norm_num)
    revert this; generalize φ z = t; revert t; decide
  · have := value φ w 414 2 (by rw [hw]; norm_num)
    revert this; generalize φ w = t; revert t; decide
  · have h1 := value φ z 441 2 (by rw [hz]; norm_num)
    have h2 := value φ w 414 2 (by rw [hw]; norm_num)
    revert h1 h2; generalize φ z = t; generalize φ w = r; revert t r; decide
  · rintro q (rfl | rfl | rfl | rfl)
    · exact (mem_decimals _).2 ⟨12, 1, by norm_num⟩
    · exact (mem_decimals _).2 ⟨345, 2, by norm_num⟩
    · exact (mem_decimals _).2 ⟨441, 2, by norm_num⟩
    · exact (mem_decimals _).2 ⟨414, 2, by norm_num⟩

end Arche.Developments.InADenominator.Claim7
