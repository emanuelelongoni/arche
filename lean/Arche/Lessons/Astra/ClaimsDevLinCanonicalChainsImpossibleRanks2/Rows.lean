import Arche.Lessons.Next.LinCanonical.Square


namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks2.Rows

open Module LinearMap Arche.Lessons.Operator.Chains
open Arche.Lessons.Next.LinCanonical.Square

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The basis consists of the iterates up to, but excluding, the first zero. -/
def chainBasis {I : Type*} (N : End K V) (m : I → ℕ) : Prop :=
  ∃ (v : I → V) (b : Basis (Idx m) K V),
    (∀ i, (N ^ m i) (v i) = 0) ∧ ∀ i j, b ⟨i,j⟩ = (N ^ j.val) (v i)

theorem ranks_from_rows (N : End K V) (h : chainBasis N ![4,2,2]) :
    finrank K (LinearMap.range N) = 5 ∧ rk N 2 = 2 ∧ rk N 3 = 1 := by
  obtain ⟨v,b,hv,hb⟩ := h
  have t := tailRank N ![4,2,2] v hv b hb
  exact ⟨by rw [← pow_one N]; simpa [Fin.sum_univ_succ] using t 1, by simpa [rk, Fin.sum_univ_succ] using t 2,
    by simpa [rk, Fin.sum_univ_succ] using t 3⟩

theorem kernel_of_square (N : End K V) (h : chainBasis N ![4,2,1]) :
    finrank K (ker (N ^ 2)) = 5 := by
  obtain ⟨v,b,hv,hb⟩ := h
  let := Module.Finite.of_basis b
  have t := tailRank N ![4,2,1] v hv b hb
  have d : finrank K V = 7 := by
    have e := t 0
    rw [pow_zero, Module.End.one_eq_id, range_id, finrank_top] at e
    simpa [Fin.sum_univ_succ] using e
  have r : finrank K (LinearMap.range (N ^ 2)) = 2 := by simpa [Fin.sum_univ_succ] using t 2
  have e := (N ^ 2).finrank_range_add_finrank_ker
  omega

theorem find_the_lengths {I : Type*} [Fintype I] (N : End K V) (m : I → ℕ)
    (h : chainBasis N m) (d : finrank K V = 9)
    (r : finrank K (LinearMap.range N) = 5) (s : rk N 2 = 2) (z : N ^ 3 = 0) :
    (∑ i, if 1 = m i then 1 else 0) = 1 ∧
    (∑ i, if 2 = m i then 1 else 0) = 1 ∧
    (∑ i, if 3 = m i then 1 else 0) = 2 := by
  obtain ⟨v,b,hv,hb⟩ := h
  have t (k : ℕ) : (∑ i, if k+1 = m i then 1 else 0) =
      rk N k + rk N (k+1+1) - 2 * rk N (k+1) := (lengths N m v hv b hb k).2
  have a : rk N 1 = 5 := by rw [rk,pow_one,r]
  have c : rk N 3 = 0 := by rw [rk,z,range_zero,finrank_bot]
  have f : rk N 4 = 0 := by rw [rk, pow_succ N 3,z,zero_mul,range_zero,finrank_bot]
  exact ⟨by simpa [rk_zero,d,a,s] using t 0, by simpa [a,c,s] using t 1,
    by simpa [s,f,c] using t 2⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks2.Rows
