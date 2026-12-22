import Mathlib

namespace Arche.TransferExamples
open Polynomial

private theorem two : ¬ IsUnit (C (2 : ℤ)) := by
  rw [isUnit_C, Int.isUnit_iff]
  decide

private theorem proper {R : Type*} [CommRing R] [IsDomain R]
    {p q r : R[X]} (e : p = q * r) (h : ¬ IsUnit q) (k : ¬ IsUnit r) :
    ¬ IsUnit p ∧ ¬ Irreducible p := by
  constructor
  · rw [e]
    exact fun u => h (isUnit_of_mul_isUnit_left u)
  · exact fun i => (i.isUnit_or_isUnit e).elim h k

theorem line :
    (C 2 * X + C 4 : ℤ[X]) = C 2 * (X + C 2) ∧
    ¬ IsUnit (C (2 : ℤ)) ∧ ¬ IsUnit (X + C 2 : ℤ[X]) ∧
    ¬ IsUnit (C 2 * X + C 4 : ℤ[X]) ∧ ¬ Irreducible (C 2 * X + C 4 : ℤ[X]) ∧
    IsUnit (C (2 : ℚ)) ∧ Irreducible (C 2 * X + C 4 : ℚ[X]) := by
  have e : (C 2 * X + C 4 : ℤ[X]) = C 2 * (X + C 2) := by
    rw [mul_add, ← map_mul]
    norm_num
  have h : ¬ IsUnit (X + C 2 : ℤ[X]) :=
    not_isUnit_of_natDegree_pos _ (by rw [natDegree_X_add_C]; decide)
  obtain ⟨u,i⟩ := proper e two h
  refine ⟨e, two, h, u, i, ?_, irreducible_of_degree_eq_one ?_⟩
  · rw [isUnit_C, isUnit_iff_ne_zero]
    norm_num
  · compute_degree!

theorem quadratic :
    (C 4 * X^2 + C 2 : ℤ[X]) = C 2 * (C 2 * X^2 + 1) ∧
    ¬ IsUnit (C (2 : ℤ)) ∧ ¬ IsUnit (C 2 * X^2 + 1 : ℤ[X]) ∧
    ¬ IsUnit (C 4 * X^2 + C 2 : ℤ[X]) ∧ ¬ Irreducible (C 4 * X^2 + C 2 : ℤ[X]) ∧
    IsUnit (C (2 : ℚ)) ∧ (∀ t : ℚ, 0 < 4*t^2+2) ∧
    Irreducible (C 4 * X^2 + C 2 : ℚ[X]) := by
  have e : (C 4 * X^2 + C 2 : ℤ[X]) = C 2 * (C 2 * X^2 + 1) := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul]
    norm_num
  have hd : (C 2 * X^2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have h := not_isUnit_of_natDegree_pos _ (show 0 < (C 2 * X^2 + 1 : ℤ[X]).natDegree by omega)
  obtain ⟨u,i⟩ := proper e two h
  have pos : ∀ t : ℚ, 0 < 4*t^2+2 := by intro t; positivity
  refine ⟨e, two, h, u, i, ?_, pos, ?_⟩
  · rw [isUnit_C, isUnit_iff_ne_zero]
    norm_num
  · have d : (C 4 * X^2 + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    have n : (C 4 * X^2 + C 2 : ℚ[X]) ≠ 0 := by intro z; simp [z] at d
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three d.ge (by omega),
        roots_eq_zero_iff_not_isRoot n]
    intro t
    simpa [IsRoot] using (pos t).ne'

theorem printed :
    (C 4 * X^2 + C 2 * X : ℤ[X]) ≠ C 2 * (C 2 * X^2 + 1) ∧
    (C 4 * X^2 + C 2 * X : ℚ[X]) = (C 2 * X) * (C 2 * X + 1) ∧
    ¬ IsUnit (C 2 * X : ℚ[X]) ∧ ¬ IsUnit (C 2 * X + 1 : ℚ[X]) ∧
    ¬ IsUnit (C 4 * X^2 + C 2 * X : ℚ[X]) ∧ ¬ Irreducible (C 4 * X^2 + C 2 * X : ℚ[X]) := by
  have e : (C 4 * X^2 + C 2 * X : ℚ[X]) = (C 2 * X) * (C 2 * X + 1) := by
    rw [mul_add, mul_one, mul_mul_mul_comm, ← map_mul, sq X]
    norm_num
  have d : (C 2 * X : ℚ[X]).natDegree = 1 := by compute_degree!
  have f : (C 2 * X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have h := not_isUnit_of_natDegree_pos (C 2 * X : ℚ[X]) (by omega)
  have k := not_isUnit_of_natDegree_pos (C 2 * X + 1 : ℚ[X]) (by omega)
  refine ⟨?_, e, h, k, proper e h k⟩
  intro eq
  have := congrArg (eval (0 : ℤ)) eq
  norm_num at this

theorem cubic :
    ((1 : ℤ)^3 - 3*1 - 1 = -3) ∧ ((-1 : ℤ)^3 - 3*(-1) - 1 = 1) ∧
    (∀ n : ℤ, n^3 - 3*n - 1 ≠ 0) ∧ Irreducible (X^3 - C 3 * X - 1 : ℤ[X]) ∧
    (∀ t : ℚ, t^3 - 3*t - 1 ≠ 0) ∧ Irreducible (X^3 - C 3 * X - 1 : ℚ[X]) := by
  have noZ : ∀ n : ℤ, n^3 - 3*n - 1 ≠ 0 := by
    intro n h
    have e : n * (n^2 - 3) = 1 := by linear_combination h
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ e) with rfl|rfl <;> norm_num at h
  let p : ℤ[X] := X^3 - C 3 * X - 1
  have m : p.Monic := by unfold p; monicity!
  have noQ : ∀ t : ℚ, t^3 - 3*t - 1 ≠ 0 := by
    intro t h
    have hr : aeval t p = 0 := by
      simp only [p, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_one]
      norm_num
      exact h
    obtain ⟨n, rfl, _⟩ := exists_integer_of_is_root_of_monic m hr
    apply noZ n
    have hh : (n : ℚ)^3 - 3*n - 1 = 0 := by simpa using h
    exact_mod_cast hh
  refine ⟨by norm_num, by norm_num, noZ, ?_, noQ, ?_⟩
  · change Irreducible p
    have d : p.natDegree = 3 := by unfold p; compute_degree!
    rw [m.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) d.le,
        roots_eq_zero_iff_not_isRoot m.ne_zero]
    intro t
    simpa [p, IsRoot] using noZ t
  · have d : (X^3 - C 3 * X - 1 : ℚ[X]).natDegree = 3 := by compute_degree!
    have n : (X^3 - C 3 * X - 1 : ℚ[X]) ≠ 0 := by intro z; simp [z] at d
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) d.le,
        roots_eq_zero_iff_not_isRoot n]
    intro t
    simpa [IsRoot] using noQ t

end Arche.TransferExamples
