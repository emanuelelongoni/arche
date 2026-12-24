import Arche.Lessons.Rings.NineteenFractions

namespace Arche.Minus19
open QuadraticAlgebra

theorem halve {u v : ℤ} (h : u%2 = v%2) : ∃ t : R, 2*t = Z u v := by
  refine ⟨⟨(u-v)/2,v⟩,?_⟩
  ext <;> simp [Z,β] <;> omega

theorem oddNorm {u v : ℤ} (h : u%2 ≠ v%2) : (u^2+19*v^2) % 2 = 1 := by
  have e : ∀ t : ℤ, t^2 % 2 = t % 2 := by
    intro t
    rw [sq,Int.mul_emod]
    rcases (show t%2=0 ∨ t%2=1 by omega) with z|z <;> rw [z] <;> decide
  have := e u
  have := e v
  omega

theorem square3 (u : ℤ) : u^2 % 3 = 0 ∧ u%3 = 0 ∨ u^2 % 3 = 1 := by
  rw [sq,Int.mul_emod]
  rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega) with z|z|z <;> rw [z] <;> decide

theorem oddSquare (u : ℤ) (h : u%2 = 1) : u^2 % 8 = 1 := by
  rw [sq,Int.mul_emod]
  rcases (show u%8=1 ∨ u%8=3 ∨ u%8=5 ∨ u%8=7 by omega) with z|z|z|z <;> rw [z] <;> decide

theorem notBoth {u v w i j l : ℤ} (bez : i*u + j*v + l*w = 1) (m : ℤ)
    (hm : 1 < m) (hw : m ∣ w) (hu : m ∣ u) (hv : m ∣ v) : False := by
  have h : m ∣ 1 := bez ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hu i)
    (dvd_mul_of_dvd_right hv j)) (dvd_mul_of_dvd_right hw l)
  have := Int.emod_eq_zero_of_dvd h
  rw [Int.emod_eq_of_lt (by decide) hm] at this
  contradiction

theorem choose {a b : R} {u v w i j l : ℤ} (hw : 2 ≤ w) (lt : w < 5)
    (bez : i*u + j*v + l*w = 1) (e : (w:R)*b = a*Z u v) (nd : ¬ a ∣ b) :
    ∃ k : ℤ, ∃ y : R, 0 < k ∧ (k:R)*y = Z u (-v) ∧ (u^2+19*v^2) % (k*w) ≠ 0 := by
  rcases (show w=2 ∨ w=3 ∨ w=4 by omega) with rfl|rfl|rfl
  · have h : u%2 ≠ v%2 := by
      intro he
      obtain ⟨t,ht⟩ := halve he
      apply nd
      refine ⟨t,?_⟩
      apply mul_left_cancel₀ arithmetic.2.2.1.ne_zero
      norm_num at e
      rw [e,← ht]
      ring
    exact ⟨1,Z u (-v),by decide,by simp,by rw [one_mul,oddNorm h]; decide⟩
  · refine ⟨1,Z u (-v),by decide,by simp,?_⟩
    rw [one_mul]
    rcases square3 u with h|h <;> rcases square3 v with t|t
    · exact (notBoth bez 3 (by decide) (dvd_refl _) (by omega) (by omega)).elim
    all_goals omega
  · by_cases h : u%2 = v%2
    · have h1 : u%2 = 1 := by
        by_contra he
        exact notBoth bez 2 (by decide) (by decide) (by omega) (by omega)
      obtain ⟨t,ht⟩ := halve (show u%2 = (-v)%2 by omega)
      refine ⟨2,t,by decide,by simpa using ht,?_⟩
      have := oddSquare u h1
      have := oddSquare v (by omega)
      omega
    · have := oddNorm h
      exact ⟨1,Z u (-v),by decide,by simp,by omega⟩

end Arche.Minus19
