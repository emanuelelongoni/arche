import Arche.Lessons.Places.Selmer

/-! The four possible cubes and the corresponding points in "Degree three". -/
namespace Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany1.Cubic

open PadicInt Arche.Lessons.Places.Selmer Arche.Lessons.Padic

variable {p : ℕ} [Fact p.Prime]

/-- Lift the three possible cosets of 5 when 3 does not represent the identity coset. -/
private theorem alternatives (h : p % 3 = 1) :
    (∃ c : ℚ_[p], c ^ 3 = 3) ∨ (∃ c : ℚ_[p], c ^ 3 = 5) ∨
    (∃ c : ℚ_[p], c ^ 3 = 5 / 3) ∨ (∃ c : ℚ_[p], c ^ 3 = 15) := by
  have ne3 : p ≠ 3 := by rintro rfl; simp at h
  have ne5 : p ≠ 5 := by rintro rfl; simp at h
  have u3 : IsUnit (3 : ℤ_[p]) := by
    exact_mod_cast unitOf (p := p) 3 (fun q hq d => by
      rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp d]; exact ne3)
  have u5 : IsUnit (5 : ℤ_[p]) := by
    exact_mod_cast unitOf (p := p) 5 (fun q hq d => by
      rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp d]; exact ne5)
  have r3 : (3 : ZMod p) ≠ 0 := by simpa only [map_ofNat] using (Squares.unitRed _).mp u3
  have r5 : (5 : ZMod p) ≠ 0 := by simpa only [map_ofNat] using (Squares.unitRed _).mp u5
  by_cases h3 : ∃ c : ZMod p, c ^ 3 = 3
  · obtain ⟨c, hc⟩ := (cube ne3 u3).mpr (by rwa [map_ofNat])
    exact .inl ⟨c, by exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hc⟩
  right
  rcases classes h r3 r5 h3 with h5 | ⟨d, hd⟩ | ⟨d, hd⟩
  · obtain ⟨c, hc⟩ := (cube ne3 u5).mpr (by rwa [map_ofNat])
    exact .inl ⟨c, by exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hc⟩
  · obtain ⟨c, -, hc⟩ := quotient u3 u5 fun u hu e => (cube ne3 hu).mpr (by
      refine ⟨d, hd.trans ?_⟩
      have red := congrArg toZMod e
      rw [map_mul, map_ofNat, map_ofNat] at red
      rw [← red]; field_simp)
    refine .inr (.inl ⟨c, ?_⟩)
    rw [eq_div_iff (by norm_num : (3 : ℚ_[p]) ≠ 0), mul_comm]
    exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hc
  · have u15 : IsUnit (15 : ℤ_[p]) := by
      rw [show (15 : ℤ_[p]) = 3 * 5 by norm_num]
      exact u3.mul u5
    obtain ⟨c, hc⟩ := (cube ne3 u15).mpr ⟨3 * d, by
      rw [mul_pow, hd, map_ofNat]; field_simp; norm_num⟩
    exact .inr (.inr ⟨c, by exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hc⟩)

/-- One of the four values is a cube, and every cube root gives the stated point. -/
theorem certificate (h : p % 3 = 1) :
    ((∃ c : ℚ_[p], c ^ 3 = 3) ∨ (∃ c : ℚ_[p], c ^ 3 = 5) ∨
     (∃ c : ℚ_[p], c ^ 3 = 5 / 3) ∨ (∃ c : ℚ_[p], c ^ 3 = 15)) ∧
    ∀ c : ℚ_[p],
      (c ^ 3 = 3 → 3 * c ^ 3 + 4 * (-1) ^ 3 + 5 * (-1) ^ 3 = 0) ∧
      (c ^ 3 = 5 → 3 * (-c) ^ 3 + 4 * c ^ 3 + 5 * (-1) ^ 3 = 0) ∧
      (c ^ 3 = 5 / 3 → 3 * c ^ 3 + 4 * 0 ^ 3 + 5 * (-1) ^ 3 = 0) ∧
      (c ^ 3 = 15 → 3 * (3 * c) ^ 3 + 4 * 5 ^ 3 + 5 * (-7) ^ 3 = 0) := by
  refine ⟨alternatives h, fun c => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro hc; linear_combination 3 * hc
  · intro hc; linear_combination hc
  · intro hc; rw [hc]; norm_num
  · intro hc; linear_combination 81 * hc

end Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany1.Cubic
