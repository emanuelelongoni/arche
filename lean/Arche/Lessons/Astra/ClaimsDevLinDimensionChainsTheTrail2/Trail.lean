import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Trail

open Polynomial

theorem trail {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (hf : Function.Injective f) (y : V) (hy : y ∉ LinearMap.range f) :
    (∀ n : ℕ, (f ^ n) y ∈ LinearMap.range (f ^ n) ∧
      (f ^ n) y ∉ LinearMap.range (f ^ (n + 1))) ∧
    Function.Injective (fun n : ℕ => (f ^ n) y) ∧
    LinearIndependent K (fun n : ℕ => (f ^ n) y) ∧
    ¬FiniteDimensional K V := by
  classical
  have miss (n : ℕ) : (f ^ n) y ∉ LinearMap.range (f ^ (n + 1)) := by
    rintro ⟨z, hz⟩
    rw [pow_succ, mul_apply_eq_comp] at hz
    apply hy
    refine ⟨z, ?_⟩
    apply hf.iterate n
    simpa only [pow_apply_eq_iterate] using hz
  have ind : LinearIndependent K (fun n : ℕ => (f ^ n) y) := by
    rw [linearIndependent_iff']
    intro s c e i hi
    by_contra hc
    let t := s.filter fun j => c j ≠ 0
    have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hc⟩⟩
    let k := t.min' ht
    obtain ⟨hks, hk⟩ := Finset.mem_filter.mp (show k ∈ t from t.min'_mem ht)
    let U := LinearMap.range (f ^ (k + 1))
    have tail : ∑ j ∈ s.erase k, c j • (f ^ j) y ∈ U := by
      apply U.sum_mem
      intro j hj
      obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
      by_cases h : c j = 0
      · rw [h, zero_smul]
        exact U.zero_mem
      have hle : k ≤ j := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hjs, h⟩ : j ∈ t)
      apply U.smul_mem
      refine ⟨(f ^ (j - (k + 1))) y, ?_⟩
      rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [← Finset.add_sum_erase _ _ hks] at e
    apply miss k
    apply (U.smul_mem_iff hk).mp
    rw [eq_neg_of_add_eq_zero_left e]
    exact U.neg_mem tail
  exact ⟨fun n => ⟨⟨y, rfl⟩, miss n⟩, ind.injective, ind, fun _ => Module.Finite.not_linearIndependent_of_infinite _ ind⟩

theorem counterexample (K : Type*) [Field K] :
    ∃ f : Module.End K K[X], (∀ p, f p = X * p) ∧ Function.Injective f ∧
      (1 : K[X]) ∉ LinearMap.range f ∧ (∀ n : ℕ, (f ^ n) 1 = X ^ n) ∧
      LinearIndependent K (fun n : ℕ => (X : K[X]) ^ n) := by
  let f : Module.End K K[X] := LinearMap.mul K K[X] X
  have hf : Function.Injective f := fun _ _ eq => mul_left_cancel₀ X_ne_zero eq
  have miss : (1 : K[X]) ∉ LinearMap.range f := by
    rintro ⟨p, hp⟩
    change X * p = 1 at hp
    simpa using congrArg constantCoeff hp
  have eq (n : ℕ) : (f ^ n) 1 = X ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      rfl
  refine ⟨f, fun p => rfl, hf, miss, eq, ?_⟩
  simpa only [eq] using (trail f hf 1 miss).2.2.1

theorem which_line {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (hf : Function.Injective f) (y : V) (hy : y ∉ LinearMap.range f) :
    (∀ n : ℕ, (f ^ n) y ∈ LinearMap.range (f ^ n) ∧
      (f ^ n) y ∉ LinearMap.range (f ^ (n + 1))) ∧
    Function.Injective (fun n : ℕ => (f ^ n) y) ∧
    LinearIndependent K (fun n : ℕ => (f ^ n) y) ∧
    ¬FiniteDimensional K V ∧
    (∀ L : Type, ∀ [Field L],
    ∃ f : Module.End L L[X], (∀ p, f p = X * p) ∧ Function.Injective f ∧
      (1 : L[X]) ∉ LinearMap.range f ∧ (∀ n : ℕ, (f ^ n) 1 = X ^ n) ∧
      LinearIndependent L (fun n : ℕ => (X : L[X]) ^ n)) := by
  obtain ⟨reach, inj, ind, inf⟩ := trail f hf y hy
  exact ⟨reach, inj, ind, inf, fun L _ => counterexample L⟩

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Trail
