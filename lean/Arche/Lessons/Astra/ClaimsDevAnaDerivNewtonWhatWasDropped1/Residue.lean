import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Residue

lemma reduce (x : ℚ) (p j : ℕ) (hp : p.Prime)
    (h : (p:ℤ)^j ∣ x.num^2 - 2*(x.den:ℤ)^2) (hd : ¬ p ∣ x.den) :
    (∃ r : ℕ, r < p^j ∧ (r:ℤ)*x.den ≡ x.num [ZMOD (p:ℤ)^j]) ∧
    ∀ r : ℤ, r*x.den ≡ x.num [ZMOD (p:ℤ)^j] → r^2 ≡ 2 [ZMOD (p:ℤ)^j] := by
  have cop : x.den.Coprime (p^j) := hp.coprime_pow_of_not_dvd hd
  let a := Nat.gcdA x.den (p^j)
  have inv : (x.den:ℤ) * a ≡ 1 [ZMOD (p:ℤ)^j] := by
    simpa only [cop.gcd_eq_one,Nat.cast_one,Nat.cast_pow] using Int.gcd_a_modEq x.den (p^j)
  constructor
  · have pos : 0 < (p:ℤ)^j := pow_pos (by exact_mod_cast hp.pos) _
    let t := x.num * a % (p:ℤ)^j
    have tn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
    refine ⟨t.toNat,?_,?_⟩
    · have lt : (t.toNat : ℤ) < (p:ℤ)^j := by rw [tn]; exact Int.emod_lt_of_pos _ pos
      exact_mod_cast lt
    · rw [tn]
      refine ((Int.mod_modEq (x.num * a) ((p:ℤ)^j)).mul_right _).trans ?_
      rw [mul_assoc, mul_comm a]
      simpa only [mul_one] using inv.mul_left x.num
  · intro r hr
    have sq := (hr.pow 2).trans (Int.modEq_iff_dvd.mpr h).symm
    rw [mul_pow] at sq
    have prod := sq.mul_right (a^2)
    rw [mul_assoc,mul_assoc,← mul_pow] at prod
    have l := (inv.pow 2).mul_left (r^2)
    have u := (inv.pow 2).mul_left 2
    simpa only [one_pow,mul_one] using (l.symm.trans prod).trans u

end Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Residue
