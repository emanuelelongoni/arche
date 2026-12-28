import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven2.Two

private theorem no_root (p : ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (hr : ¬(p % 8 = 1 ∨ p % 8 = 7)) : ¬ ∃ b : ℤ, (p : ℤ) ∣ b^2 - 2 := by
  let : Fact p.Prime := ⟨hp⟩
  rintro ⟨b, hb⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_ofNat,
    Int.cast_pow, sub_eq_zero, pow_two] at hb
  exact hr ((ZMod.exists_sq_eq_two_iff ho).mp ⟨b, hb.symm⟩)

theorem two_is_a_square :
    (¬ ∃ b : ℤ, 11 ∣ b^2 - 2) ∧
    (¬ ∃ b : ℤ, 13 ∣ b^2 - 2) ∧
    (∃ b : ℤ, 17 ∣ b^2 - 2) ∧
    (¬ ∃ b : ℤ, 19 ∣ b^2 - 2) ∧
    (∃ b : ℤ, 23 ∣ b^2 - 2) ∧
    (∃ b : ℤ, 41 ∣ b^2 - 2) ∧
    (17 : ℤ) ∣ 6^2 - 2 ∧ (23 : ℤ) ∣ 5^2 - 2 ∧ (41 : ℤ) ∣ 17^2 - 2 :=
  ⟨no_root 11 (by decide) (by decide) (by decide),
   no_root 13 (by decide) (by decide) (by decide), ⟨6, by decide⟩,
   no_root 19 (by decide) (by decide) (by decide), ⟨5, by decide⟩, ⟨17, by decide⟩,
   by decide, by decide, by decide⟩

theorem sign_of_a_power :
    (2 : ℤ)^14 ≡ -1 [ZMOD 29] ∧ (2 : ℤ)^15 ≡ 1 [ZMOD 31] ∧
    (2 : ℤ)^21 ≡ -1 [ZMOD 43] := by decide

end Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven2.Two
