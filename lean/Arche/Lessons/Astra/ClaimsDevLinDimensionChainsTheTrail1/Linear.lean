import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Linear

open Function

/-- All the terms after the first nonzero coefficient lie in the next image.
The relation would put the first term there too, contradicting cancellation. -/
theorem m3 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (hf : Injective f) :
    (∀ y ∉ Set.range f, LinearIndependent K (fun n : ℕ => f^[n] y)) ∧
    (FiniteDimensional K V → Surjective f) := by
  classical
  have trail (y : V) (hy : y ∉ Set.range f) :
      LinearIndependent K (fun n : ℕ => f^[n] y) := by
    apply linearIndependent_iff'.mpr
    intro s c rel i hi
    by_contra hci
    let t := s.filter (fun j => c j ≠ 0)
    have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
    let k := t.min' ht
    obtain ⟨hk, hck⟩ := Finset.mem_filter.mp (show k ∈ t from t.min'_mem ht)
    let W := LinearMap.range (f ^ (k + 1))
    have tail : ∑ j ∈ s.erase k, c j • f^[j] y ∈ W := by
      apply Submodule.sum_mem
      intro j hj
      obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
      by_cases hc : c j = 0
      · rw [hc, zero_smul]
        exact W.zero_mem
      have hkj : k ≤ j := t.min'_le j (Finset.mem_filter.mpr ⟨hjs, hc⟩)
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (lt_of_le_of_ne hkj hne.symm))
      apply W.smul_mem
      refine ⟨f^[m] y, ?_⟩
      rw [hm, pow_apply_eq_iterate, iterate_add_apply _ k.succ m]
    rw [← Finset.add_sum_erase _ _ hk] at rel
    have mem : f^[k] y ∈ W := by
      apply (W.smul_mem_iff hck).mp
      rw [eq_neg_of_add_eq_zero_left rel]
      exact W.neg_mem tail
    obtain ⟨z, hz⟩ := mem
    rw [pow_apply_eq_iterate, iterate_succ_apply] at hz
    exact hy ⟨z, hf.iterate k hz⟩
  refine ⟨trail, fun hfd y => ?_⟩
  by_contra hy
  exact Infinite.not_finite (α := ℕ) (trail y hy).finite

/-- The ascending chain condition for subgroups is the Noetherian condition
over the integers. Apply its surjective endomorphism theorem to the coefficient map. -/
theorem m9 (n : ℕ) :
    (∀ v : Fin n → Fin n → ℤ, (∀ x, ∃ c : Fin n → ℤ, ∑ i, c i • v i = x) →
      ∀ x, ∃! c : Fin n → ℤ, ∑ i, c i • v i = x) ∧
    (∀ H : ℕ → AddSubgroup (Fin n → ℤ), ¬ StrictMono H) := by
  constructor
  · intro v h x
    let f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
      { toFun := fun c => ∑ i, c i • v i
        map_add' := by intro c d; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := by intro a c; simp [Finset.smul_sum, mul_smul] }
    have inj := IsNoetherian.injective_of_surjective_endomorphism f h
    obtain ⟨c, hc⟩ := h x
    exact ⟨c, hc, fun d hd => inj (hd.trans hc.symm)⟩
  · intro H h
    exact not_strictMono_of_wellFoundedGT (AddSubgroup.toIntSubmodule ∘ H)
      (AddSubgroup.toIntSubmodule.strictMono.comp h)

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Linear
