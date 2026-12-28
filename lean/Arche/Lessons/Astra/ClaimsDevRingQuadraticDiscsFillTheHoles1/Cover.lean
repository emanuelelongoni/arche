import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Cover

private noncomputable def pt (x y : ℝ) : ℂ := x + y * (Real.sqrt 3 : ℂ) * Complex.I

private lemma sq_dist (x y a b : ℝ) :
    dist (pt x y) (pt a b) ^ 2 = (x-a)^2 + 3 * (y-b)^2 := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pt]
  linear_combination (y-b)^2 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

private lemma lower (a b : ℤ) : (1:ℝ)/4 ≤ ((a:ℝ) + 1/2 - b)^2 := by
  rcases le_or_gt b a with h|h
  · have e : (b:ℝ) ≤ a := by exact_mod_cast h
    nlinarith [sq_nonneg ((a:ℝ)-b)]
  · have e : (a:ℝ)+1 ≤ b := by exact_mod_cast Int.add_one_le_of_lt h
    nlinarith [sq_nonneg ((a:ℝ)+1-b)]

private lemma upper (x : ℝ) : (x - round x)^2 ≤ 1/4 ∧
    ((x - round x)^2 = 1/4 → ∃ a : ℤ, x = a + 1/2) := by
  obtain ⟨l,u⟩ := abs_le.mp (abs_sub_round x)
  constructor
  · nlinarith
  intro eq
  rcases le_total (round x : ℝ) x with h|h
  · exact ⟨round x,by nlinarith⟩
  · refine ⟨round x - 1,?_⟩
    push_cast
    nlinarith

private lemma grid (x y : ℝ) :
    (∃ a b : ℤ, dist (pt x y) (pt a b) < 1) ↔
    ¬ ∃ a b : ℤ, pt x y = pt (a+1/2) (b+1/2) := by
  constructor
  · rintro ⟨a,b,h⟩ ⟨i,j,e⟩
    rw [e] at h
    have h' := pow_lt_pow_left₀ h dist_nonneg (show 2 ≠ 0 by decide)
    rw [sq_dist] at h'
    linarith [lower i a, lower j b]
  intro no
  refine ⟨round x,round y,?_⟩
  by_contra! h
  have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2
  rw [sq_dist] at h'
  obtain ⟨a,ea⟩ := (upper x).2 (by linarith [(upper x).1,(upper y).1])
  obtain ⟨b,eb⟩ := (upper y).2 (by linarith [(upper x).1,(upper y).1])
  exact no ⟨a,b,by rw [ea,eb]⟩

theorem cover : ∀ z : ℂ,
    (∃ a b : ℤ, dist z (a + b * (Real.sqrt 3 : ℂ) * Complex.I) < 1) ↔
    ¬ ∃ a b : ℤ, z = a + 1/2 + (b + 1/2) * (Real.sqrt 3 : ℂ) * Complex.I := by
  intro z
  have eq : pt z.re (z.im / Real.sqrt 3) = z := by
    apply Complex.ext <;> simp [pt]
  have h := grid z.re (z.im / Real.sqrt 3)
  rw [eq] at h
  simpa [pt] using h

end Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Cover
