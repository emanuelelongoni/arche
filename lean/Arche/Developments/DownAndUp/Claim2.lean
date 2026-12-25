import Arche.Lessons.QuadraticForms.Ternary

set_option autoImplicit false

namespace Arche.Developments.DownAndUp.Claim2

open Arche.Lessons.QuadraticForms Arche.Lessons.Padic Shared OddPrimes PadicInt

/-!
Certificate for the claim `m2` of `dev.nt.quadratic.ternary.down-and-up`, stated in the section
"One step down": where the square root `t` comes from.
-/

/-- A solution in the p-adic numbers makes `a` a square modulo `p`, if `p` divides `b` exactly once. -/
theorem square_mod {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hb : (p : ℤ) ∣ b)
    (hb2 : ¬ (p : ℤ) ^ 2 ∣ b) (h : Solvable (a : ℚ_[p]) b) : ∃ s : ℤ, (p : ℤ) ∣ s ^ 2 - a := by
  obtain ⟨c, rfl⟩ := hb
  have pr : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have hc : IsUnit (c : ℤ_[p]) := by
    rw [Squares.unitRed, map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨d, rfl⟩
    exact hb2 ⟨d, by ring⟩
  obtain ⟨x, y, z, un, e⟩ := primitive h
  have e' : z ^ 2 = a * x ^ 2 + (p : ℤ_[p]) * c * y ^ 2 := by
    apply PadicInt.coe_inj.mp; push_cast at e ⊢; exact e
  -- if `p` divided `x`, it would divide `z` and `y` too
  have hx : IsUnit x := by
    by_contra n
    obtain ⟨x', rfl⟩ := notUnit.mp n
    obtain ⟨z', rfl⟩ : (p : ℤ_[p]) ∣ z :=
      pr.dvd_of_dvd_pow (n := 2) ⟨a * p * x' ^ 2 + c * y ^ 2, by rw [e']; ring⟩
    have dy : (p : ℤ_[p]) ∣ y := by
      apply pr.dvd_of_dvd_pow (n := 2)
      refine (hc.dvd_mul_left).mp ⟨z' ^ 2 - a * x' ^ 2, mul_left_cancel₀ pr.ne_zero ?_⟩
      linear_combination -e'
    exact un.elim n (·.elim (notUnit.mpr dy) (notUnit.mpr (dvd_mul_right _ _)))
  have rx := (Squares.unitRed x).mp hx
  have m := congrArg toZMod e'
  simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, CharP.cast_eq_zero, zero_mul,
    add_zero] at m
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (toZMod z / toZMod x)
  refine ⟨t, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast; rw [ht]; field_simp; linear_combination m

/-- The claim `m2`. A solution other than zero is written out in both parts. -/
theorem certificate (a b : ℤ) :
    -- one prime `p` that divides `b` exactly once
    (∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ b → ¬ (p : ℤ) ^ 2 ∣ b →
      (∃ x y z : ℚ_[p], (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2) →
      IsSquare (a : ZMod p)) ∧
    -- all primes that divide a square-free `b`
    (Squarefree b → 1 ≤ |b| →
      (∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ b →
        ∃ x y z : ℚ_[p], (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2) →
      ∃ t b' : ℤ, t ^ 2 - a = b * b' ∧ 2 * |t| ≤ |b|) := by
  constructor
  · intro p _ hb hb2 h
    obtain ⟨s, hs⟩ := square_mod hb hb2 h
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hs
    push_cast at e
    exact ⟨s, by linear_combination -e⟩
  · intro sf h1 h
    have h0 : b ≠ 0 := by rintro rfl; norm_num at h1
    obtain ⟨t, b', ht, e⟩ := Ternary.smallRoot h0
      (Ternary.squareModAll a b.natAbs (Int.squarefree_natAbs.mpr sf) fun p hp hd => by
        have : Fact p.Prime := ⟨hp⟩
        have d : (p : ℤ) ∣ b := Int.natCast_dvd.mpr hd
        refine square_mod d (fun d2 => ?_) (h p d)
        exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (sf _ (by rwa [← sq])))
    exact ⟨t, b', by rw [e]; ring, ht⟩

end Arche.Developments.DownAndUp.Claim2
