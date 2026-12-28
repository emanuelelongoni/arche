import Mathlib

namespace Arche.Lessons.Astra.ClaimsCatBidualDual1.Dimension

open Module

/-- The sum defining the functional uses just the support of the argument. -/
theorem prescribed (a : ℕ → ℝ) :
    ∃ f : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ, (∀ n, f (Finsupp.single n 1) = a n) ∧
      ∀ x, f x = ∑ n ∈ x.support, x n * a n := by
  refine ⟨Finsupp.linearCombination ℝ a,fun n => ?_,fun x => ?_⟩
  · rw [Finsupp.linearCombination_single,one_smul]
  · rw [Finsupp.linearCombination_apply,Finsupp.sum]
    rfl

theorem any_values :
    ∃ f : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ, (∀ n : ℕ, f (Finsupp.single n 1) = 2^n) ∧
      ∀ x, f x = ∑ n ∈ x.support, x n * 2^n :=
  prescribed (fun n => 2^n)

theorem one_missing_direction {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (hn : 2 ≤ n) (dim : finrank K V = n)
    (f : Fin (n-1) → (V →ₗ[K] K)) :
    finrank K (Submodule.span K (Set.range f)) ≤ n-1 ∧
    (∃ g : V →ₗ[K] K, g ∉ Submodule.span K (Set.range f)) ∧
    (∃ v : V, v ≠ 0 ∧ ∀ i, f i v = 0) ∧
    ¬ (∀ v : V, v ≠ 0 → ∃ i, f i v ≠ 0) ∧
    ∃ v w : V, v ≠ w ∧ ∀ i, f i v = f i w := by
  have bound : finrank K (Submodule.span K (Set.range f)) ≤ n-1 := by
    exact (finrank_range_le_card (R := K) f).trans_eq (Fintype.card_fin _)
  refine ⟨bound,?_,?_⟩
  · by_contra! all
    have eq : Submodule.span K (Set.range f) = ⊤ := eq_top_iff.mpr fun g _ => all g
    rw [eq,finrank_top,finrank_linearMap,finrank_self,mul_one,dim] at bound
    omega
  · let F := LinearMap.pi f
    have lower : finrank K (Fin (n-1) → K) < finrank K V := by
      rw [finrank_pi,Fintype.card_fin,dim]
      omega
    obtain ⟨v,hv,ne⟩ := (Submodule.ne_bot_iff _).mp
      (LinearMap.ker_ne_bot_of_finrank_lt (f := F) lower)
    have zero (i) : f i v = 0 := congrFun (LinearMap.mem_ker.mp hv) i
    refine ⟨⟨v,ne,zero⟩,?_,⟨v,0,ne,fun i => (zero i).trans (map_zero _).symm⟩⟩
    intro h
    obtain ⟨i,hi⟩ := h v ne
    exact hi (zero i)

end Arche.Lessons.Astra.ClaimsCatBidualDual1.Dimension
