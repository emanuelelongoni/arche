import Mathlib
namespace Arche.Reciprocal
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] {f : R[X]}

omit [IsDomain R] in
theorem keep (hc : f.coeff 0 ≠ 0) : f.reverse.natDegree = f.natDegree := by
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (.inr hc),tsub_zero]

omit [IsDomain R] in
theorem twice (hc : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  change reflect f.reverse.natDegree (reflect f.natDegree f) = f
  rw [keep hc,reflect_reflect]

omit [IsDomain R] in
theorem start (hf : f ≠ 0) : f.reverse.coeff 0 ≠ 0 := by
  rw [coeff_zero_reverse]
  exact leadingCoeff_ne_zero.mpr hf

theorem laws (f g : R[X]) :
    (f*g).reverse = f.reverse*g.reverse ∧
    (f ≠ 0 → f.reverse.coeff 0 ≠ 0 ∧
      (f.reverse.natDegree = f.natDegree ↔ f.coeff 0 ≠ 0) ∧
      (f.reverse.reverse = f ↔ f.coeff 0 ≠ 0)) := by
  refine ⟨?_,fun ne => ⟨start ne,⟨?_,keep⟩,⟨?_,twice⟩⟩⟩
  · by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    unfold reverse
    rw [natDegree_mul hf hg, reflect_mul _ _ le_rfl le_rfl]
  · intro h
    have := natDegree_eq_reverse_natDegree_add_natTrailingDegree f
    exact (natTrailingDegree_eq_zero.mp (show f.natTrailingDegree = 0 by omega)).resolve_left ne
  · intro h
    have nz := start (f := f.reverse) (mt reverse_eq_zero.mp ne)
    rwa [h] at nz

theorem fixedUnit (u : IsUnit f) : f.reverse = f := by
  obtain ⟨c,_,rfl⟩ := Polynomial.isUnit_iff.mp u
  exact reverse_C c

theorem unitRev (u : IsUnit f) : IsUnit f.reverse := by
  rwa [fixedUnit u]

theorem reverseIrr (hc : f.coeff 0 ≠ 0) (irr : Irreducible f) : Irreducible f.reverse := by
  constructor
  · intro h
    have := unitRev h
    rw [twice hc] at this
    exact irr.not_isUnit this
  intro g h e
  have n := start irr.ne_zero
  rw [e,mul_coeff_zero] at n
  obtain ⟨g0,h0⟩ := mul_ne_zero_iff.mp n
  have eq : f = g.reverse*h.reverse := by
    calc f = f.reverse.reverse := (twice hc).symm
         _ = _ := by rw [e,(laws g h).1]
  rcases irr.isUnit_or_isUnit eq with u|u
  · left; simpa only [twice g0] using unitRev u
  · right; simpa only [twice h0] using unitRev u

theorem irreducibility (hc : f.coeff 0 ≠ 0) : Irreducible f ↔ Irreducible f.reverse := by
  refine ⟨reverseIrr hc, fun h => ?_⟩
  have n : f ≠ 0 := fun e => hc (by simp [e])
  simpa only [twice hc] using reverseIrr (start n) h

variable {K : Type*} [Field K]

theorem root (g : K[X]) {a : K} (ha : a ≠ 0) :
    eval a⁻¹ g.reverse * a^g.natDegree = eval a g ∧
    (IsRoot g a ↔ IsRoot g.reverse a⁻¹) := by
  let _ := invertibleOfNonzero ha
  have e : eval a⁻¹ g.reverse * a^g.natDegree = eval a g := by
    simpa [invOf_eq_inv] using eval₂_reverse_mul_pow (RingHom.id K) a g
  refine ⟨e,?_⟩
  rw [IsRoot,IsRoot,← e,mul_eq_zero]
  simp [ha]

theorem loss : (X : ℚ[X]).reverse = 1 ∧
    (X : ℚ[X]).reverse.reverse = 1 ∧ (X : ℚ[X]).reverse.reverse ≠ X := by
  have one : (1 : ℚ[X]).reverse = 1 := by simpa using reverse_C (1:ℚ)
  have ex : (X : ℚ[X]).reverse = 1 := by
    simpa [one] using (reverse_mul_X (1 : ℚ[X]))
  rw [ex,one]
  exact ⟨rfl,rfl,fun h => by have := congrArg natDegree h; simp at this⟩

/-- The constant term cannot simply be dropped from the hypothesis. -/
theorem reversalExercise (p : K[X]) (h : p.coeff 0 ≠ 0) :
    (Irreducible p ↔ Irreducible p.reverse) ∧
    Irreducible (X : ℚ[X]) ∧ (X : ℚ[X]).reverse = 1 :=
  ⟨irreducibility h, irreducible_of_degree_eq_one (by simp), loss.1⟩

end Arche.Reciprocal
