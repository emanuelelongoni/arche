import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Areas
abbrev Plane := ℝ × ℝ
noncomputable def cross (x y : Plane) := x.1*y.2 - x.2*y.1
noncomputable def area (x y : Plane) := |cross x y| / 2

/-- An arbitrary radial kick at either end, with one common drift time.
A single kick takes the second coefficient zero. Leapfrog uses both. -/
theorem equal_areas (q p : ℕ → Plane) (h : ℝ)
    (steps : ∀ n, ∃ r s : ℝ,
      q (n+1) = q n + h • (p n + r • q n) ∧
      p (n+1) = p n + r • q n + s • q (n+1)) :
    (∀ n, cross (q n) (p n) = cross (q 0) (p 0)) ∧
    (∀ n, area (q n) (q (n+1)) = |h * cross (q 0) (p 0)| / 2) ∧
    ∀ n m, area (q n) (q (n+1)) = area (q m) (q (m+1)) := by
  have c (n : ℕ) : cross (q n) (p n) = cross (q 0) (p 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨r,s,hq,hp⟩ := steps n
      rw [← ih,hp,hq]
      simp [cross]
      ring
  have a (n : ℕ) : area (q n) (q (n+1)) = |h * cross (q 0) (p 0)| / 2 := by
    obtain ⟨r,s,hq,_⟩ := steps n
    rw [area,hq,← c n]
    congr 2
    simp [cross]
    ring
  exact ⟨c,a,fun n m => (a n).trans (a m).symm⟩
end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Areas

