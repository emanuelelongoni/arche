import Mathlib

namespace Arche.Lessons.EllipticCurves.FalsePoint

open MvPolynomial

noncomputable def G : MvPolynomial (Fin 3) ℚ :=
  X 0 ^ 3 + C 2 * X 1 ^ 3 + C 4 * X 2 ^ 3

private abbrev Separate (a b : ℚ) :=
  a ≠ 0 → b ≠ 0 → padicValRat 2 a ≠ padicValRat 2 b

private lemma cancel {a b : ℚ} (h : Separate a b) (e : a + b = 0) :
    a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · exact ⟨ha, by simpa [ha] using e⟩
  have hb : b = -a := by linarith
  subst b
  exact False.elim (h ha (neg_ne_zero.mpr ha) (padicValRat.neg _).symm)

private lemma three {a b c : ℚ} (ab : Separate a b) (ac : Separate a c)
    (bc : Separate b c) (e : a+b+c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have sep : Separate (a+b) c := by
    intro hs hc
    by_cases ha : a = 0
    · simpa [ha] using bc (by simpa [ha] using hs) hc
    by_cases hb : b = 0
    · simpa [hb] using ac ha hc
    rw [padicValRat.add_eq_min hs ha hb (ab ha hb)]
    rcases min_choice (padicValRat 2 a) (padicValRat 2 b) with h | h
    · rw [h]; exact ac ha hc
    · rw [h]; exact bc hb hc
  obtain ⟨hs,hc⟩ := cancel sep e
  exact ⟨(cancel ab hs).1, (cancel ab hs).2, hc⟩

private lemma noPoint (x y z : ℚ) (e : x^3 + 2*y^3 + 4*z^3 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have two : padicValRat 2 2 = 1 := by
    simpa using padicValRat.self (p := 2) (by decide)
  have four : padicValRat 2 4 = 2 := by
    rw [show (4 : ℚ) = 2^2 by norm_num, padicValRat.pow, two]; norm_num
  have vy (h : 2*y^3 ≠ 0) : padicValRat 2 (2*y^3) = 1 + 3*padicValRat 2 y := by
    rw [padicValRat.mul (by norm_num) (right_ne_zero_of_mul h), two, padicValRat.pow]
    norm_num
  have vz (h : 4*z^3 ≠ 0) : padicValRat 2 (4*z^3) = 2 + 3*padicValRat 2 z := by
    rw [padicValRat.mul (by norm_num) (right_ne_zero_of_mul h), four, padicValRat.pow]
    norm_num
  have ab : Separate (x^3) (2*y^3) := by
    intro _ h; rw [vy h, padicValRat.pow]; norm_num; omega
  have ac : Separate (x^3) (4*z^3) := by
    intro _ h; rw [vz h, padicValRat.pow]; norm_num; omega
  have bc : Separate (2*y^3) (4*z^3) := by
    intro h k; rw [vy h, vz k]; omega
  simpa using three ab ac bc e

/-- nt.elliptic.false-point.witness. A smooth diagonal cubic without a rational point. -/
theorem witness : G.IsHomogeneous 3 ∧
    (∀ v : Fin 3 → ℂ, (∀ i, aeval v (pderiv i G) = 0) → v = 0) ∧
    (∀ v : Fin 3 → ℚ, eval v G = 0 → v = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((isHomogeneous_X_pow _ _).add
      ((isHomogeneous_X_pow _ _).C_mul _)).add ((isHomogeneous_X_pow _ _).C_mul _)
  · intro v h
    funext i
    specialize h i
    fin_cases i <;> norm_num [G, pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply] at h ⊢ <;>
      exact h
  · intro v h
    obtain ⟨a,b,c⟩ := noPoint (v 0) (v 1) (v 2) (by simpa [G] using h)
    funext i
    fin_cases i <;> assumption

end Arche.Lessons.EllipticCurves.FalsePoint
