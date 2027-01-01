import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Initial

private lemma reduced (y : ℚ) (a b : ℕ) (hb : 0 < b) (c : a.Coprime b)
    (e : y = a / b) : y.num = a ∧ (y.den : ℤ) = b := by
  have h : (0:ℤ) < b := by exact_mod_cast hb
  have cop : Nat.Coprime (a:ℤ).natAbs (b:ℤ).natAbs := by simpa
  rw [e]
  simpa using And.intro (Rat.num_div_eq_of_coprime h cop) (Rat.den_div_eq_of_coprime h cop)

lemma first (s : ℕ) (hs : 1 ≤ s) :
    let y : ℚ := ((s:ℚ)+2/s)/2
    Odd y.num ∧ y.num^2 - 2*(y.den:ℤ)^2 =
      (if Even s then ((s:ℤ)^2 - 2)/2 else (s:ℤ)^2 - 2)^2 := by
  dsimp only
  by_cases h : Even s
  · rw [ite_eq_left h]
    obtain ⟨k,hk⟩ := h
    rw [← two_mul] at hk
    subst s
    have hp : 0 < k := by omega
    have cop : (1 + 2*k*k).Coprime (2*k) := by
      rw [Nat.coprime_add_mul_left_left]
      simp
    obtain ⟨hn,hd⟩ := reduced (((↑(2*k:ℕ):ℚ)+2/↑(2*k:ℕ))/2) (1+2*k*k) (2*k) hs cop
      (by push_cast; field_simp; ring)
    rw [hn,hd]
    push_cast
    have half : ((2*(k:ℤ))^2 - 2)/2 = 2*k^2-1 := by
      rw [show (2*(k:ℤ))^2 - 2 = 2*(2*k^2-1) by ring]
      omega
    rw [half]
    exact ⟨⟨(k:ℤ)^2,by ring⟩,by ring⟩
  · rw [ite_eq_right h]
    have ho := Nat.not_even_iff_odd.mp h
    have odd : Odd (2 + s*s) := (by decide : Even (2:ℕ)).add_odd (ho.mul ho)
    have cop : (2 + s*s).Coprime (2*s) := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_add_mul_left_left]
      exact ⟨odd.coprime_two_right,ho.coprime_two_left⟩
    obtain ⟨hn,hd⟩ := reduced (((s:ℚ)+2/s)/2) (2+s*s) (2*s) (by omega) cop
      (by push_cast; field_simp; ring)
    rw [hn,hd]
    constructor
    · exact_mod_cast odd
    · push_cast; ring

end Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Initial
