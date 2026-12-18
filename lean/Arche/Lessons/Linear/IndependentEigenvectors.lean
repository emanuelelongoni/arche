import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Linear.IndependentEigenvectors

open Finset

/-- Dependence in lin.turn.independent.proof. Only coefficients on I count. -/
def Dependent (K : Type*) {V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : ι → V) (I : Finset ι) : Prop :=
  ∃ c : ι → K, (∃ i ∈ I, c i ≠ 0) ∧ ∑ i ∈ I, c i • v i = 0

/-- lin.turn.independent, by the smallest dependent set of lin.turn.independent.proof. -/
theorem eigenvectors_independent {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) {m : ℕ} (lam : Fin m → K) (v : Fin m → V)
    (distinct : ∀ i j, i ≠ j → lam i ≠ lam j)
    (eigen : ∀ i, v i ≠ 0 ∧ T (v i) = lam i • v i) : LinearIndependent K v := by
  classical
  by_contra failure
  have full : Dependent K v univ := by
    rw [Fintype.linearIndependent_iff] at failure
    push Not at failure
    obtain ⟨c, rel, i, hi⟩ := failure
    exact ⟨c, ⟨i, mem_univ _, hi⟩, rel⟩
  -- choose: minimize the size of a dependent set and fix a witnessing relation.
  have choose : ∃ I : Finset (Fin m), Dependent K v I ∧
      ∀ J : Finset (Fin m), J.card < I.card → ¬ Dependent K v J := by
    have sizes : ∃ n : ℕ, ∃ I : Finset (Fin m), I.card = n ∧ Dependent K v I :=
      ⟨_, univ, rfl, full⟩
    obtain ⟨I, size, dep⟩ := Nat.find_spec sizes
    refine ⟨I, dep, ?_⟩
    intro J lt depJ
    rw [size] at lt
    exact Nat.find_min sizes lt ⟨J, rfl, depJ⟩
  obtain ⟨I, ⟨c, ⟨a, ha, ca⟩, rel⟩, minimal⟩ := choose
  -- nonzero: dropping a zero term would preserve the nontrivial relation.
  have nonzero : ∀ i ∈ I, c i ≠ 0 := by
    intro i hi zero
    apply minimal (I.erase i) (card_erase_lt_of_mem hi)
    have ne : a ≠ i := fun eq => ca (eq.symm ▸ zero)
    refine ⟨c, ⟨a, mem_erase.mpr ⟨ne, ha⟩, ca⟩, ?_⟩
    rw [← sum_erase_add _ _ hi, zero, zero_smul, add_zero] at rel
    exact rel
  -- two: a singleton relation would force its sole eigenvector to vanish.
  have two : (∀ r ∈ I, ∃ j ∈ I, j ≠ r) ∧ 2 ≤ I.card := by
    have other : ∀ r ∈ I, ∃ j ∈ I, j ≠ r := by
      intro r hr
      by_contra none
      push Not at none
      have single : I = {r} := by
        ext i
        rw [mem_singleton]
        exact ⟨none i, fun eq => eq.symm ▸ hr⟩
      have cr : c r ≠ 0 := none a ha ▸ ca
      rw [single, sum_singleton] at rel
      have vanishes := congrArg (fun x : V => (c r)⁻¹ • x) rel
      exact (eigen r).1 (by simpa only [inv_smul_smul₀ cr, smul_zero] using vanishes)
    obtain ⟨j, hj, ne⟩ := other a ha
    exact ⟨other, one_lt_card.mpr ⟨j, hj, a, ha, ne⟩⟩
  -- cancel: subtract the scaled relation from its image and erase the zero term.
  have cancel : ∀ r ∈ I, ∑ i ∈ I.erase r, (c i * (lam i - lam r)) • v i = 0 := by
    intro r hr
    have mapped : ∑ i ∈ I, (c i * lam i) • v i = 0 := by
      simpa only [map_sum, map_smul, fun i => (eigen i).2, mul_smul, map_zero]
        using congrArg T rel
    have scaled : ∑ i ∈ I, (c i * lam r) • v i = 0 := by
      simp_rw [mul_comm _ (lam r), mul_smul, ← Finset.smul_sum, rel, smul_zero]
    have diff : ∑ i ∈ I, (c i * (lam i - lam r)) • v i = 0 := by
      simp_rw [mul_sub, sub_smul, sum_sub_distrib, mapped, scaled, sub_zero]
    rw [← sum_erase_add _ _ hr, sub_self, mul_zero, zero_smul, add_zero] at diff
    exact diff
  -- conclude: minimality forces every remaining coefficient to vanish, including j's.
  have conclude : False := by
    let r := a
    have hr : r ∈ I := ha
    have smaller := minimal (I.erase r) (card_erase_lt_of_mem hr)
    have vanish : ∀ i ∈ I.erase r, c i * (lam i - lam r) = 0 := by
      intro i hi
      by_contra nz
      exact smaller ⟨fun k => c k * (lam k - lam r), ⟨i, hi, nz⟩, cancel r hr⟩
    obtain ⟨j, hj, ne⟩ := two.1 r hr
    exact mul_ne_zero (nonzero j hj) (sub_ne_zero.mpr (distinct j r ne))
      (vanish j (mem_erase.mpr ⟨ne, hj⟩))
  exact conclude

end Arche.Lessons.Linear.IndependentEigenvectors
