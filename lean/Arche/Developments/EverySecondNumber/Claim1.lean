import Arche.Lessons.QuadraticForms.OddPrimes

set_option autoImplicit false

namespace Arche.Developments.EverySecondNumber.Claim1

open Arche.Lessons.QuadraticForms Arche.Lessons.Padic PadicInt

/-!
Certificate for the claim `m1` of `dev.nt.quadratic.formulas.every-second-number`, stated in the
opening and in the section "Three times three".
-/

/-- Modulo every prime there is a solution in which not all three numbers are divisible by `p`. -/
theorem modulo_prime (p : ℕ) (hp : p.Prime) :
    ∃ x y z : ℤ, z ^ 2 ≡ 2 * x ^ 2 + 3 * y ^ 2 [ZMOD p] ∧
      ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, z, ne, e⟩ := OddPrimes.modular (p := p) 2 3
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨x, y, z, (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact e), ?_⟩
  rintro ⟨hx, hy, hz⟩
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx
  have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hy
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hz
  tauto

/-- Modulo 3 the equation says `z ^ 2 = 2 x ^ 2`, and 2 is not a square there. -/
theorem residues : ∀ x y z : ZMod 3, z ^ 2 = 2 * x ^ 2 + 3 * y ^ 2 → x = 0 ∧ z = 0 := by decide

/-- Modulo 9 the three numbers of a solution are divisible by 3. -/
theorem modulo_nine {x y z : ℤ} (h : z ^ 2 ≡ 2 * x ^ 2 + 3 * y ^ 2 [ZMOD 9]) :
    3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z := by
  have h3 := (ZMod.intCast_eq_intCast_iff _ _ 3).mpr (h.of_dvd (by norm_num : (3 : ℤ) ∣ 9))
  push_cast at h3
  obtain ⟨hx, hz⟩ := residues _ _ _ h3
  replace hx : (3 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hx
  replace hz : (3 : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz
  refine ⟨hx, ?_, hz⟩
  obtain ⟨c, hc⟩ := h.dvd
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hz
  exact Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨b ^ 2 - 2 * a ^ 2 + c, by linarith⟩

/-- In the 3-adic numbers there is only the solution zero. -/
theorem three_adic {x y z : ℚ_[3]} (h : z ^ 2 = 2 * x ^ 2 + 3 * y ^ 2) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  by_contra hne
  obtain ⟨x, y, z, un, e⟩ := Shared.primitive (p := 3)
    (show Shared.Solvable (2 : ℚ_[3]) 3 from ⟨x, y, z, by simpa using hne, h⟩)
  have e' : z ^ 2 = 2 * x ^ 2 + 3 * y ^ 2 := by
    apply PadicInt.coe_inj.mp; push_cast; exact e
  obtain ⟨hx, hz⟩ := residues (toZMod x) (toZMod y) (toZMod z)
    (by simpa only [map_add, map_mul, map_pow, map_ofNat] using congrArg toZMod e')
  have hy : toZMod y = 0 := by
    obtain ⟨a, ha⟩ := (Hensel.red x).mp hx
    obtain ⟨b, hb⟩ := (Hensel.red z).mp hz
    have h3 : (3 : ℤ_[3]) ≠ 0 := by norm_num
    have : y ^ 2 = 3 * (b ^ 2 - 2 * a ^ 2) := by
      apply mul_left_cancel₀ h3
      rw [ha, hb] at e'
      push_cast at e'
      linear_combination -e'
    have k : toZMod y ^ 2 = 0 := by
      rw [← map_pow, this, map_mul, map_ofNat, show (OfNat.ofNat 3 : ZMod 3) = 0 from rfl, zero_mul]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp k
  rw [Squares.unitRed, Squares.unitRed, Squares.unitRed] at un
  tauto

/-- The claim `m1`. -/
theorem certificate :
    -- modulo every prime there is a solution, not all three numbers divisible by the prime
    (∀ p : ℕ, p.Prime → ∃ x y z : ℤ, z ^ 2 ≡ 2 * x ^ 2 + 3 * y ^ 2 [ZMOD p] ∧
      ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z)) ∧
    -- modulo 9 all three numbers are divisible by 3
    (∀ x y z : ℤ, z ^ 2 ≡ 2 * x ^ 2 + 3 * y ^ 2 [ZMOD 9] → 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) ∧
    -- only the solution zero in the 3-adic numbers and in the rational numbers
    (∀ x y z : ℚ_[3], z ^ 2 = 2 * x ^ 2 + 3 * y ^ 2 ↔ x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ x y z : ℚ, z ^ 2 = 2 * x ^ 2 + 3 * y ^ 2 ↔ x = 0 ∧ y = 0 ∧ z = 0) := by
  refine ⟨modulo_prime, fun x y z => modulo_nine, fun x y z => ⟨three_adic, ?_⟩,
    fun x y z => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨rfl, rfl, rfl⟩; norm_num
  · have h' : (z : ℚ_[3]) ^ 2 = 2 * (x : ℚ_[3]) ^ 2 + 3 * (y : ℚ_[3]) ^ 2 := by exact_mod_cast h
    exact_mod_cast three_adic h'
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

end Arche.Developments.EverySecondNumber.Claim1
