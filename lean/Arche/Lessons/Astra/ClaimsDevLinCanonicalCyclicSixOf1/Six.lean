import Arche.Lessons.Next.LinCanonical.FieldOfTwo

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Six
open Polynomial Matrix
open Arche.Lessons.Next.LinCanonical.FieldOfTwo

/-- A nilpotent of index three has rank two: the square has rank one,
and its range must be strictly smaller than the original range. -/
private lemma rankTwo (N : M) (h : N ^ 3 = 0) (k : N ^ 2 ≠ 0) : N.rank = 2 := by
  have prod : N * N ^ 2 = 0 := by rw [← pow_succ', h]
  have one := ((nilpotent_rank (N ^ 2)).mp ⟨by
    rw [sq (N ^ 2), sq N, mul_assoc, ← sq N, prod, mul_zero], k⟩).2
  have bound := rank_add_rank_le_card_of_mul_eq_zero prod
  rw [Fintype.card_fin] at bound
  have more : 1 < N.rank := by
    by_contra! le
    have sub : LinearMap.range (N ^ 2).mulVecLin ≤ LinearMap.range N.mulVecLin := by
      rw [sq, mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    have eq := Submodule.eq_of_le_of_finrank_le sub (by
      rw [finrank_range_mulVecLin, finrank_range_mulVecLin, one]
      exact le)
    have bot : LinearMap.range (N ^ 2).mulVecLin = ⊥ := by
      calc
        _ = (LinearMap.range N.mulVecLin).map N.mulVecLin := by
          rw [sq, mulVecLin_mul, LinearMap.range_comp]
        _ = ⊥ := by rw [← eq, ← LinearMap.range_comp, ← mulVecLin_mul, prod]; simp
    rw [← finrank_range_mulVecLin, bot, finrank_bot] at one
    contradiction
  omega

private lemma fourth {A : M} (h : A ∈ cls [f₄]) : (A - 1).rank = 2 := by
  obtain ⟨_, d, e⟩ := single_polys h
  have neg : (-1 : F[X]) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, two_zero])
  have val : aeval A s = A - 1 := by rw [s, ← neg, ← sub_eq_add_neg, map_sub, aeval_X, map_one]
  apply rankTwo
  · have eq := minpoly.aeval F A
    rwa [e, f₄_eq, map_pow, val] at eq
  · intro z
    have dv : minpoly F A ∣ s ^ 2 := minpoly.dvd F A (by rw [map_pow, val, z])
    have le := natDegree_le_of_dvd dv (s_monic.pow 2).ne_zero
    rw [e, d, s_monic.natDegree_pow, s_deg] at le
    omega

/-- The unique lists label exactly the conjugacy classes. The last three
lists have the same characteristic polynomial but distinct ranks of A - I. -/
theorem sixClasses :
    {A : M | IsUnit A}.ncard = 168 ∧
    (∀ A : M, ∃! l, A ∈ cls l) ∧
    (∀ (A : M) l, A ∈ cls l → ∀ B : M,
      (∃ P : GL (Fin 3) F, B = P⁻¹.val * A * P.val) ↔ B ∈ cls l) ∧
    {l | ∃ A : M, IsUnit A ∧ A ∈ cls l} =
      {[f₁], [f₂], [f₃], [s ^ 3], [s, s ^ 2], [s, s, s]} ∧
    {l | ∃ A : M, IsUnit A ∧ A ∈ cls l}.ncard = 6 ∧
    ∀ A : M, (A ∈ cls [s ^ 3] → (A - 1).rank = 2) ∧
      (A ∈ cls [s, s ^ 2] → (A - 1).rank = 1) ∧
      (A ∈ cls [s, s, s] → (A - 1).rank = 0) := by
  obtain ⟨⟨_,_,count⟩, ⟨uniq, conj, _⟩, ⟨_,_,adm,lists,num⟩, _, _, ⟨two,_⟩, three, _⟩ :=
    fieldOfTwo
  have eq : {l | ∃ A : M, IsUnit A ∧ A ∈ cls l} = {l | Admissible l} := Set.ext adm
  rw [eq, ← f₄_eq]
  refine ⟨count, uniq, conj, lists, num, fun A => ⟨fourth, ?_, ?_⟩⟩
  · rw [two]
    rintro ⟨N, rfl, _, rk⟩
    simpa using rk
  · rw [three]
    rintro (rfl : A = 1)
    simp

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Six
