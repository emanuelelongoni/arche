import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Developments.TwoSquares.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.det.sign.two-squares`, stated in the problem
"A triangle on squared paper".
-/

/-- The signed area `ad - bc` of the vectors `(a, b)` and `(c, d)` of the real plane. -/
def D (v w : EuclideanSpace ℝ (Fin 2)) : ℝ := v 0 * w 1 - v 1 * w 0

/-- All coordinates of the point are integers. -/
def IsWhole {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) : Prop := ∀ i, ∃ m : ℤ, P i = m

/-- For points with integer coordinates the signed area is an integer. -/
theorem whole_area {P Q R : EuclideanSpace ℝ (Fin 2)} (hP : IsWhole P) (hQ : IsWhole Q)
    (hR : IsWhole R) : ∃ m : ℤ, D (Q - P) (R - P) = m := by
  obtain ⟨p0, h1⟩ := hP 0
  obtain ⟨p1, h2⟩ := hP 1
  obtain ⟨q0, h3⟩ := hQ 0
  obtain ⟨q1, h4⟩ := hQ 1
  obtain ⟨r0, h5⟩ := hR 0
  obtain ⟨r1, h6⟩ := hR 1
  refine ⟨(q0 - p0) * (r1 - p1) - (q1 - p1) * (r0 - p0), ?_⟩
  simp only [D, PiLp.sub_apply, h1, h2, h3, h4, h5, h6]
  push_cast
  ring

/-- The square of a distance in the plane. -/
theorem dist_sq (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- The claim `m4`. Distances are the usual ones. -/
theorem certificate :
    -- the area of a triangle from the areas that the origin forms with its sides
    (∀ P Q R : EuclideanSpace ℝ (Fin 2), D (Q - P) (R - P) = D P Q + D Q R + D R P) ∧
    -- integer coordinates give an integer
    (∀ P Q R : EuclideanSpace ℝ (Fin 2), IsWhole P → IsWhole Q → IsWhole R →
      ∃ m : ℤ, D (Q - P) (R - P) = m) ∧
    -- no triangle with three equal sides in the plane
    (¬ ∃ P Q R : EuclideanSpace ℝ (Fin 2), IsWhole P ∧ IsWhole Q ∧ IsWhole R ∧
      P ≠ Q ∧ Q ≠ R ∧ R ≠ P ∧ dist P Q = dist Q R ∧ dist Q R = dist R P) ∧
    -- but there is one in space
    (dist (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] = √2 ∧
      dist (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 1] = √2 ∧
      dist (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0] = √2) := by
  refine ⟨fun P Q R => ?_, fun P Q R => whole_area, ?_, ?_⟩
  · simp only [D, PiLp.sub_apply]
    ring
  · rintro ⟨P, Q, R, hP, hQ, hR, hPQ, -, -, h1, h2⟩
    obtain ⟨m, hm⟩ := whole_area hP hQ hR
    have hs : ∃ n : ℤ, dist P Q ^ 2 = n := by
      obtain ⟨p0, h1⟩ := hP 0
      obtain ⟨p1, h2⟩ := hP 1
      obtain ⟨q0, h3⟩ := hQ 0
      obtain ⟨q1, h4⟩ := hQ 1
      refine ⟨(p0 - q0) ^ 2 + (p1 - q1) ^ 2, ?_⟩
      rw [dist_sq, h1, h2, h3, h4]
      push_cast
      ring
    obtain ⟨n, hn⟩ := hs
    have hpos : 0 < dist P Q ^ 2 := pow_pos (dist_pos.2 hPQ) 2
    have e1 : dist P Q ^ 2 = dist Q R ^ 2 := by rw [h1]
    have e2 : dist P Q ^ 2 = dist R P ^ 2 := by rw [h1, h2]
    have key : (2 * D (Q - P) (R - P)) ^ 2 = 3 * (dist P Q ^ 2) ^ 2 := by
      have a1 := dist_sq P Q
      have a2 := dist_sq Q R
      have a3 := dist_sq R P
      rw [← e1] at a2
      rw [← e2] at a3
      generalize dist P Q ^ 2 = s at *
      simp only [D, PiLp.sub_apply]
      have hdot : 2 * ((Q 0 - P 0) * (R 0 - P 0) + (Q 1 - P 1) * (R 1 - P 1)) = s := by
        linear_combination a2 - a1 - a3
      have hprod : ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) * ((R 0 - P 0) ^ 2 + (R 1 - P 1) ^ 2)
          = s * s := by
        congr 1
        · linear_combination -a1
        · linear_combination -a3
      linear_combination 4 * hprod -
        (2 * ((Q 0 - P 0) * (R 0 - P 0) + (Q 1 - P 1) * (R 1 - P 1)) + s) * hdot
    rw [hm, hn] at key
    rw [hn] at hpos
    have h3 : Irrational (√3) := by
      simpa using Nat.Prime.irrational_sqrt (p := 3) Nat.prime_three
    refine h3 ⟨|2 * m / n|, ?_⟩
    push_cast
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    rw [div_pow, key]
    field_simp
  · refine ⟨?_, ?_, ?_⟩ <;>
    · rw [EuclideanSpace.dist_eq]
      congr 1
      simp [Fin.sum_univ_three, Real.dist_eq]
      norm_num

end Arche.Developments.TwoSquares.Claim4
