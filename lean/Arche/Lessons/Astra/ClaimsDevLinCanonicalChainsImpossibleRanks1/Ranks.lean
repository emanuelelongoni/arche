import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Ranks

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

noncomputable def r (N : Module.End K V) (k : ℕ) := finrank K (range (N ^ k))

theorem certificate (N : Module.End K V) :
    (∀ k, r N k - r N (k+1) = finrank K (range (N ^ k) ⊓ ker N : Submodule K V)) ∧
    Antitone (fun k => r N k - r N (k+1)) ∧
    (finrank K V = 7 → finrank K (range N) = 5 →
      3 ≤ finrank K (range (N^2)) ∧ finrank K (range (N^2)) ≠ 2) := by
  have loss (k : ℕ) : r N k - r N (k+1) =
      finrank K (range (N ^ k) ⊓ ker N : Submodule K V) := by
    have h : r N (k+1) + finrank K (range (N ^ k) ⊓ ker N : Submodule K V) = r N k := by
      unfold r
      rw [pow_succ', Module.End.mul_eq_comp, range_comp, ← Nat.cast_inj (R := Cardinal),
        Nat.cast_add, finrank_eq_rank, finrank_eq_rank, finrank_eq_rank]
      exact N.rank_map_add_rank_inf_ker _
    omega
  have decreases : Antitone (fun k => r N k - r N (k+1)) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [loss, loss]
    apply Submodule.finrank_mono
    refine inf_le_inf ?_ le_rfl
    rw [pow_succ, Module.End.mul_eq_comp]
    exact range_comp_le_range _ _
  refine ⟨loss, decreases, fun dim rk => ?_⟩
  have h := decreases (show 0 ≤ 1 from Nat.zero_le _)
  change r N 1 - r N 2 ≤ r N 0 - r N 1 at h
  unfold r at h
  rw [pow_zero, pow_one, show range (1 : Module.End K V) = ⊤ from range_id, finrank_top, dim, rk] at h
  omega

end Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Ranks
