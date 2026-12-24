import Mathlib
namespace Arche.Lessons.EllipticCurves.Torsion
/-- nt.elliptic.torsion.proof step 1, the denominator test. -/
theorem integerTest (x : ℚ) :
    (∃ z : ℤ, x = z) ↔ ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p x := by
  constructor
  · rintro ⟨z,rfl⟩ p _
    rw [padicValRat.of_int]
    omega
  intro h
  have hd : x.den = 1 := by
    by_contra n
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd n
    have : Fact p.Prime := ⟨hp⟩
    have nd : ¬ p ∣ x.num.natAbs := fun e =>
      hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd e d : p ∣ 1)
    have nz := (dvd_iff_multiplicity_ne_zero x.den_ne_zero).mp d
    specialize h p hp
    rw [padicValRat,padicValInt,multiplicity_eq_zero_of_not_dvd nd] at h
    omega
  exact ⟨x.num,by simpa [hd] using x.num_div_den.symm⟩

/-- nt.elliptic.torsion.proof step 1, an integral square has integral rational roots. -/
theorem squareTest (y : ℚ) : (∃ z : ℤ, y^2 = z) ↔ ∃ z : ℤ, y=z := by
  rw [integerTest,integerTest]
  constructor <;> intro h p hp <;> have : Fact p.Prime := ⟨hp⟩
  · specialize h p hp
    rw [padicValRat.pow] at h
    norm_num at h
    omega
  · rw [padicValRat.pow]
    exact mul_nonneg (by norm_num) (h p hp)

/-- nt.elliptic.torsion.proof step 2, the polynomial identity. -/
theorem identity (a b x : ℤ) :
    (3*x^2+4*a)*(x^4-2*a*x^2-8*b*x+a^2) -
    (3*x^3-5*a*x-27*b)*(x^3+a*x+b) = 4*a^3+27*b^2 := by ring

/-- nt.elliptic.torsion.proof step 2, the discriminant modulo the square of y. -/
theorem residue {a b x y : ℤ} (e : y^2=x^3+a*x+b) :
    (4*a^3+27*b^2) % y^2 =
    ((3*x^2+4*a)*(x^4-2*a*x^2-8*b*x+a^2)) % y^2 := by
  rw [← identity a b x,← e,Int.sub_mul_emod_self_right]

/-- nt.elliptic.torsion.proof step 3, clearing the slope denominator in
the quadratic coefficient forces the scaled slope to vanish modulo p. -/
theorem scaledSlope {p : ℕ} [Fact p.Prime] {m x y z : ℤ} {s : ℕ} (hs : 0<s)
    (coef : m^2=(p:ℤ)^(2*s)*(x+y+z)) : (p:ℤ) ∣ m := by
  have hd : (p:ℤ) ∣ m^2 := by
    rw [coef]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_of_dvd_pow hd

end Arche.Lessons.EllipticCurves.Torsion
