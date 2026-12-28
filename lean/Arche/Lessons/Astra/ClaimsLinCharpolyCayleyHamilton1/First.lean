import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton1.First

open Polynomial Matrix

/-- On division by the first relation the remainder kills the same vector.
Independence forces both coefficients of this linear remainder to vanish. -/
theorem certificate (A : Matrix (Fin 5) (Fin 5) ℚ) (v : Fin 5 → ℚ)
    (hi : LinearIndependent ℚ ![v, A *ᵥ v])
    (hv : (A ^ 2) *ᵥ v = v + A *ᵥ v) :
    X ^ 2 - X - 1 ∣ A.charpoly := by
  let p : ℚ[X] := X ^ 2 - X - 1
  have hd : p.natDegree = 2 := by
    unfold p
    compute_degree!
  have hp : (aeval A p) *ᵥ v = 0 := by
    simp only [p, map_sub, map_pow, aeval_X, map_one, sub_mulVec, one_mulVec, hv]
    abel
  have hr := natDegree_mod_lt A.charpoly (q := p) (by omega)
  obtain ⟨a, b, hrem⟩ := exists_eq_X_add_C_of_natDegree_le_one
    (show (A.charpoly % p).natDegree ≤ 1 by omega)
  have div := EuclideanDomain.mod_add_div A.charpoly p
  rw [hrem, mul_comm p] at div
  have hz := congrArg (fun q : ℚ[X] => (aeval A q) *ᵥ v) div
  simp only [map_add, map_mul, aeval_X, aeval_C, Matrix.aeval_self_charpoly,
    Matrix.add_mulVec, ← mulVec_mulVec, hp, mulVec_zero, zero_mulVec, add_zero,
    Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec] at hz
  have h := Fintype.linearIndependent_iff.mp hi ![b, a] (by
    simpa [Fin.sum_univ_two, add_comm] using hz)
  have hb : b = 0 := h 0
  have ha : a = 0 := h 1
  refine ⟨A.charpoly / p, ?_⟩
  change A.charpoly = p * (A.charpoly / p)
  rw [mul_comm p]
  simpa [ha, hb] using div.symm

end Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton1.First
