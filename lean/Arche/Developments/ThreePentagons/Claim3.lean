import Arche.Lessons.Reflections.Platonic

set_option autoImplicit false

namespace Arche.Developments.ThreePentagons.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.motions.solids.three-pentagons`, stated in the section
"Without any angle". The numbers are integers, and the equations between fractions are in `ℚ`. The five
pairs and the formula for `E` are taken from the certificate of `grp.reflections.platonic`.
-/

open Arche.Lessons.Reflections in
/-- The claim `m3`. -/
theorem certificate :
    -- `p, q ≥ 3`: the equation of the edges, the inequality of the corners, the five pairs, and `E`
    (∀ p q V E F : ℤ, 3 ≤ p → 3 ≤ q → 1 ≤ V → 1 ≤ E → 1 ≤ F →
      p * F = 2 * E → 2 * E = q * V → V - E + F = 2 →
      1 / (p : ℚ) + 1 / (q : ℚ) = 1 / 2 + 1 / (E : ℚ) ∧
      1 / (p : ℚ) + 1 / (q : ℚ) > 1 / 2 ∧
      ((p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) ∨ (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3)) ∧
      0 < 2 * p + 2 * q - p * q ∧
      (E : ℚ) = 2 * p * q / (2 * p + 2 * q - p * q)) ∧
    -- `p = 2`: every number `q ≥ 2` of sections of the orange satisfies all equations
    (∀ q : ℤ, 2 ≤ q → ∃ V E F : ℤ, V = 2 ∧ E = q ∧ F = q ∧ 1 ≤ V ∧ 1 ≤ E ∧ 1 ≤ F ∧
      2 * F = 2 * E ∧ 2 * E = q * V ∧ V - E + F = 2) := by
  refine ⟨fun p q V E F hp hq hV hE hF a b c => ?_, fun q hq =>
    ⟨2, q, q, rfl, rfl, rfl, by norm_num, by omega, by omega, rfl, by ring, by ring⟩⟩
  obtain ⟨more, e, v, f⟩ := Platonic.counts p q hp hq V E F hV hE hF a b.symm c
  have P : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have Q : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have H : (E : ℚ) ≠ 0 := by exact_mod_cast (show E ≠ 0 by omega)
  have pairs := (Platonic.five p q hp hq).1 more
  refine ⟨?_, more, pairs, ?_, e⟩
  · have c' : (V : ℚ) - E + F = 2 := by exact_mod_cast c
    rw [v, f] at c'
    field_simp at c' ⊢
    linarith
  · rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

end Arche.Developments.ThreePentagons.Claim3
