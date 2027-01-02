import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsReciprocity1.Star
noncomputable section

def star (p : ℕ) : ℤ := (-1)^(p/2) * p

theorem certificate (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : Odd p) (hq : Odd q)
    (_hne : p ≠ q) :
    (star p = p ∨ star p = -(p : ℤ)) ∧ star p % 4 = 1 ∧
    ((∃ x : ℤ, (q : ℤ) ∣ x^2 - star p) ↔ IsSquare (q : ZMod p)) := by
  have a := Nat.odd_iff.mp hp
  have b := Nat.odd_iff.mp hq
  have sym : legendreSym q (star p) = legendreSym p q := by
    have e : legendreSym q ((-1)^(p/2)) = (legendreSym q (-1))^(p/2) := by
      simp [legendreSym,map_pow]
    rw [star,legendreSym.mul,e,legendreSym.at_neg_one (by omega),ZMod.χ₄_eq_neg_one_pow b,
      ← pow_mul,Nat.mul_comm (q/2),legendreSym.quadratic_reciprocity' (by omega) (by omega),
      ← mul_assoc,← sq,← pow_mul,Nat.mul_comm _ 2,pow_mul]
    norm_num
  have choice : (star p = p ∨ star p = -(p : ℤ)) ∧ star p % 4 = 1 := by
    unfold star
    rcases Nat.even_or_odd (p/2) with h|h
    · rw [h.neg_one_pow,one_mul]
      rw [Nat.even_iff] at h
      exact ⟨.inl rfl,by omega⟩
    · rw [h.neg_one_pow,neg_one_mul]
      rw [Nat.odd_iff] at h
      exact ⟨.inr rfl,by omega⟩
  refine ⟨choice.1,choice.2,?_⟩
  have iff : IsSquare (star p : ZMod q) ↔ IsSquare (q : ZMod p) :=
    not_iff_not.mp (by rw [← legendreSym.eq_neg_one_iff,← legendreSym.eq_neg_one_iff',sym])
  rw [← iff]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,sub_eq_zero]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,by rw [← sq,h]⟩
  · rintro ⟨x,h⟩
    exact ⟨x.val,by simp [sq,h]⟩

end
end Arche.Lessons.Astra.ClaimsReciprocity1.Star
