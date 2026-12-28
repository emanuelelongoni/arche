import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtPadicHenselWhatWillLast1.Shift

/-- Among x and x+d, one passes the stronger test if x passes the weaker one.
The two quotients of c minus the square by 2d differ by the odd number x+d/2. -/
lemma pair (c x d : ℤ) (hc : c ≡ 1 [ZMOD 8]) (hd : 4 ∣ d) (hp : 0 < d) :
    (if x^2 ≡ c [ZMOD 4*d] then (1:ℕ) else 0) +
      (if (x+d)^2 ≡ c [ZMOD 4*d] then 1 else 0) =
    if x^2 ≡ c [ZMOD 2*d] then 1 else 0 := by
  obtain ⟨l, hl⟩ := hd
  have shift : (x+d)^2 - x^2 = 2*d*(x+2*l) := by rw [hl]; ring
  have cancel (t : ℤ) : 4*d ∣ 2*d*t ↔ 2 ∣ t := by
    rw [show 4*d = 2*d*2 by ring, mul_dvd_mul_iff_left (by positivity : 2*d ≠ 0)]
  simp only [Int.modEq_iff_dvd] at hc ⊢
  by_cases h : 2*d ∣ c - x^2
  · rw [ite_eq_left h]
    obtain ⟨q, hq⟩ := h
    have odd : ¬ 2 ∣ x := by
      rintro ⟨y, hy⟩
      have even : 2 ∣ c := ⟨d*q+2*y^2, by rw [hy] at hq; linear_combination hq⟩
      omega
    have hq' : c - (x+d)^2 = 2*d*(q-x-2*l) := by linear_combination hq - shift
    simp only [hq, hq', cancel]
    split_ifs <;> omega
  · have weak : 2*d ∣ 4*d := ⟨2, by ring⟩
    have a : ¬ 4*d ∣ c - x^2 := fun ha => h (weak.trans ha)
    have b : ¬ 4*d ∣ c - (x+d)^2 := by
      intro hb
      apply h
      rw [show c - x^2 = c - (x+d)^2 + ((x+d)^2 - x^2) by ring]
      exact dvd_add (weak.trans hb) ⟨_, shift⟩
    simp [a, b, h]

end Arche.Lessons.Astra.ClaimsDevNtPadicHenselWhatWillLast1.Shift
