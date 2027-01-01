import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingPointsFractionsInADenominator1.Arithmetic

lemma arithmetic (n m : ℕ) (s : ℤ) (hn : 1 ≤ n)
    (h : IsGreatest {d : ℕ | d ∣ n ∧ Nat.Coprime d s.natAbs} m) :
    (∃ k : ℕ, n ∣ m*s.natAbs^k) ∧ (∀ p : ℕ, p.Prime → p ∣ n → (p ∣ m ↔ ¬ (p:ℤ) ∣ s)) := by
  obtain ⟨r,hr⟩ := h.1.1
  have pos : 0 < m*r := by omega
  have hm : 0 < m := Nat.pos_of_ne_zero fun e => pos.ne' (by simp [e])
  have rp : 0 < r := Nat.pos_of_ne_zero fun e => pos.ne' (by simp [e])
  have divides (p : ℕ) (hp : p.Prime) (hd : p ∣ r) : p ∣ s.natAbs := by
    by_contra he
    have le : m*p ≤ m := h.2 ⟨hr.symm ▸ Nat.mul_dvd_mul_left m hd,
      h.1.2.mul_left (hp.coprime_iff_not_dvd.mpr he)⟩
    exact (lt_of_eq_of_lt (mul_one m).symm (Nat.mul_lt_mul_of_pos_left hp.one_lt hm)).not_ge le
  constructor
  · by_cases hs : s.natAbs = 0
    · exact ⟨1,by simp [hs]⟩
    refine ⟨r,?_⟩
    rw [hr]
    apply Nat.mul_dvd_mul_left
    apply (Nat.dvd_pow_self_iff rp.ne' hs).mpr
    intro p hp
    obtain ⟨prime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨prime,divides p prime hd,hs⟩
  · intro p hp hd
    rw [Int.natCast_dvd]
    constructor
    · exact fun hpm => hp.coprime_iff_not_dvd.mp (h.1.2.of_dvd_left hpm)
    · intro he
      rw [hr] at hd
      exact (hp.dvd_mul.mp hd).resolve_right (fun d => he (divides p hp d))

end Arche.Lessons.Astra.ClaimsDevRingPointsFractionsInADenominator1.Arithmetic
