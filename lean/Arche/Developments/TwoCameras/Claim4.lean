import Arche.Lessons.Derivatives.Sign

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.TwoCameras.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.deriv.mean-value.two-cameras`, stated in
the section "Calculating with errors" (the function that comes back).
-/

/-- The function `h² sin(π/h)`, with the value 0 at 0. -/
noncomputable def g (h : ℝ) : ℝ := if h = 0 then 0 else h ^ 2 * Real.sin (Real.pi / h)

/-- It is the function `returning` of the certificate of `ana.deriv.false-no-return.witness`. -/
theorem g_eq : g = Arche.Lessons.Derivatives.Sign.returning := by
  funext h
  by_cases h0 : h = 0 <;> simp [g, Arche.Lessons.Derivatives.Sign.returning, h0]

/-- The claim `m4`. -/
theorem certificate :
    -- the value at 0, and between the two parabolas
    g 0 = 0 ∧ (∀ h, -h ^ 2 ≤ g h ∧ g h ≤ h ^ 2) ∧
    -- the slope at 0
    HasDerivAt g 0 0 ∧
    -- the zeros `1/n`
    (∀ n : ℕ, 1 ≤ n → g (1 / n) = 0) ∧
    -- not constant on any interval around 0
    (∀ a b : ℝ, a < 0 → 0 < b → ¬ ∃ c, ∀ h ∈ Ioo a b, g h = c) ∧
    -- so the claim of `ana.deriv.false-no-return` is false for `g` at 0
    ¬ ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → g (0 + h) ≠ g 0 := by
  obtain ⟨zero, slope, ret, -, near⟩ := Arche.Lessons.Derivatives.Sign.returns
  rw [← g_eq] at zero slope ret near
  refine ⟨zero, fun h => ?_, slope, fun n hn => ret n hn, ?_, ?_⟩
  · by_cases h0 : h = 0
    · simp [g, h0]
    · have l := Real.neg_one_le_sin (Real.pi / h)
      have u := Real.sin_le_one (Real.pi / h)
      simp only [g, h0, ite_false]
      constructor <;> nlinarith [sq_nonneg h]
  · rintro a b ha hb ⟨c, hc⟩
    obtain ⟨-, h, hh, gt⟩ := near b hb
    rw [hc h ⟨ha.trans hh.1, hh.2⟩, hc 0 ⟨ha, hb⟩] at gt
    exact lt_irrefl _ gt
  · rintro ⟨δ, hδ, H⟩
    obtain ⟨⟨h, hh, e⟩, -⟩ := near δ hδ
    exact H h hh.1.ne' (by rw [abs_of_pos hh.1]; exact hh.2) (by rw [zero_add, e])

end Arche.Developments.TwoCameras.Claim4
