import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap2.Moves

open Real

noncomputable def drive (h : ℝ) (p : ℝ × ℝ × ℝ) :=
  (p.1 + h * cos p.2.2, p.2.1 + h * sin p.2.2, p.2.2)
noncomputable def turn (h : ℝ) (p : ℝ × ℝ × ℝ) := (p.1,p.2.1,p.2.2 + h)

theorem large_moves :
    let a := drive 2 (0,0,0)
    let b := turn (π/2) a
    let c := drive (-2) b
    a = (2,0,0) ∧ b = (2,0,π/2) ∧ c = (2,-2,π/2) ∧ turn (-(π/2)) c = (2,-2,0) := by
  simp [drive, turn]

theorem how_many_rounds (C D : ℝ) (hC : C/10 = 0.04) (hD : D/10^2 = 0.0025) :
    (∀ n : ℕ, 0 < n → (C/n = 0.001 ↔ n = 400) ∧ (D/n^2 = 0.0001 ↔ n = 50)) ∧
    IsLeast {n : ℕ | 0 < n ∧ C/n ≤ 0.001} 400 ∧
    IsLeast {n : ℕ | 0 < n ∧ D/n^2 ≤ 0.0001} 50 := by
  have hc : C = 0.4 := by linarith
  have hd : D = 0.25 := by linarith
  subst C D
  refine ⟨?_,⟨by norm_num,?_⟩,⟨by norm_num,?_⟩⟩
  · intro n hn
    rw [div_eq_iff (by positivity : (n:ℝ) ≠ 0), div_eq_iff (by positivity : (n:ℝ)^2 ≠ 0)]
    constructor
    · constructor
      · intro h
        exact_mod_cast (show (n:ℝ) = 400 by linarith)
      · rintro rfl; norm_num
    · constructor
      · intro h
        have hn' : 0 ≤ (n:ℝ) := by positivity
        exact_mod_cast (show (n:ℝ) = 50 by nlinarith)
      · rintro rfl; norm_num
  · rintro n ⟨hn,h⟩
    rw [div_le_iff₀ (by positivity)] at h
    exact_mod_cast (show (400:ℝ) ≤ n by linarith)
  · rintro n ⟨hn,h⟩
    rw [div_le_iff₀ (by positivity)] at h
    have hn' : 0 ≤ (n:ℝ) := by positivity
    exact_mod_cast (show (50:ℝ) ≤ n by nlinarith)

end Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap2.Moves
