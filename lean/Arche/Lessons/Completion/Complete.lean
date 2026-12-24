import Arche.Lessons.Completion.Adic

/-! The completion with respect to a finitely generated ideal is complete. -/

namespace Arche.Lessons.Completion.Complete

open Adic

variable {R : Type*} [CommRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

/-- An element of `JN`, where `b₁,…,bₛ` generate `J`, is `∑ bⱼzⱼ` with `zⱼ ∈ N`. -/
theorem sort_by_generators {s : ℕ} (b : Fin s → R) (N : Submodule R M) {x : M}
    (hx : x ∈ Ideal.span (Set.range b) • N) :
    ∃ z : Fin s → M, (∀ j, z j ∈ N) ∧ x = ∑ j, b j • z j := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr n hn
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hr
    refine ⟨fun j => c j • n, fun j => N.smul_mem _ hn, ?_⟩
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
  · rintro x y ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨fun j => z j + w j, fun j => add_mem (hz j) (hw j), by
      simp [smul_add, Finset.sum_add_distrib]⟩

/-- An element whose `n`-th member is zero has a representing sequence that begins with `n + 1`
zeros. -/
theorem zeros {n : ℕ} {x : AdicCompletion I M} (hx : x.val n = 0) :
    ∃ y, ∃ hy : Represents I y, x = elt y hy ∧ y n = 0 := by
  obtain ⟨y, hy, rfl⟩ := exists_elt x
  have hyn : y n ∈ (I ^ n • ⊤ : Submodule R M) := (Submodule.Quotient.mk_eq_zero _).1 hx
  have hy' : Represents I fun m => if m ≤ n then 0 else y m := by
    intro m
    rcases lt_trichotomy m n with h | rfl | h
    · simp [h.le, Nat.succ_le_of_lt h]
    · simpa using add_mem (hy m) hyn
    · simpa [h.not_ge, (h.trans m.lt_succ_self).not_ge] using hy m
  refine ⟨_, hy', elt_eq_iff.2 fun m => ?_, by simp⟩
  by_cases h : m ≤ n
  · have := sub_mem (pow_anti h hyn) (hy.far h)
    simpa [h] using this
  · simp [h]

/-- Step 1. The kernel of the map to the `n`-th member is `Iⁿ` times the completion. -/
theorem kernel (hI : I.FG) (n : ℕ) (x : AdicCompletion I M) :
    x.val n = 0 ↔ x ∈ (I ^ n • ⊤ : Submodule R (AdicCompletion I M)) := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl, hyn⟩ := zeros hx
    obtain ⟨s, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (hI.pow (n := n))
    -- Sort every difference by the generators of `Iⁿ`.
    have hz : ∀ k, ∃ z : Fin s → M, (∀ j, z j ∈ (I ^ k • ⊤ : Submodule R M)) ∧
        y (n + k + 1) - y (n + k) = ∑ j, b j • z j := by
      intro k
      refine sort_by_generators b _ ?_
      have h := hy (n + k)
      rw [pow_add, Submodule.mul_smul] at h
      rwa [show Ideal.span (Set.range b) = I ^ n from hb]
    choose z hz hsum using hz
    -- For each generator the partial sums represent an element `wⱼ`.
    have hw : ∀ j, Represents I fun m => ∑ k ∈ Finset.range m, z k j := by
      intro j m
      dsimp only
      rw [Finset.sum_range_succ, add_sub_cancel_left]
      exact hz m j
    have key : elt y hy = ∑ j, b j • elt _ (hw j) := by
      refine AdicCompletion.ext fun m => ?_
      have h1 : ∑ j, b j • ∑ k ∈ Finset.range m, z k j = y (n + m) := by
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        simp_rw [← hsum]
        refine (Finset.sum_range_sub (fun k => y (n + k)) m).trans ?_
        rw [add_zero, hyn, sub_zero]
      have h2 : (∑ j, b j • elt _ (hw j)).val m =
          Submodule.Quotient.mk (∑ j, b j • ∑ k ∈ Finset.range m, z k j) := by
        rw [AdicCompletion.val_sum_apply, ← Submodule.mkQ_apply, map_sum]
        rfl
      rw [h2, h1, elt_val, eq_comm, Submodule.Quotient.eq]
      exact hy.far (Nat.le_add_left m n)
    rw [key]
    refine sum_mem fun j _ => Submodule.smul_mem_smul ?_ trivial
    rw [← show Ideal.span (Set.range b) = I ^ n from hb]
    exact Ideal.subset_span ⟨j, rfl⟩
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr w _
      obtain ⟨y, hy, rfl⟩ := exists_elt w
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hr trivial)
    · intro x y hx hy
      rw [AdicCompletion.val_add_apply, hx, hy, add_zero]

/-- The map to the `n`-th member is surjective: the elements of `M` reach every class. -/
theorem onto (n : ℕ) (c : M ⧸ (I ^ n • ⊤ : Submodule R M)) :
    ∃ x : AdicCompletion I M, x.val n = c := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨AdicCompletion.of I M m, rfl⟩

/-- Step 2. The completion is complete. -/
theorem complete (hI : I.FG) : IsAdicComplete I (AdicCompletion I M) := by
  rw [complete_iff]
  constructor
  · exact fun x hx => AdicCompletion.ext fun n => (kernel hI n x).2 (hx n)
  · intro u hu
    -- The diagonal `xₙ = πₙ(uₙ)` is a compatible system.
    have hc : ∀ {m n : ℕ} (h : m ≤ n), (u n).val m = (u m).val m := by
      intro m n h
      have := (kernel hI m _).2 (Represents.far (I := I) hu h)
      rwa [AdicCompletion.val_sub_apply, sub_eq_zero] at this
    let x : AdicCompletion I M :=
      ⟨fun n => (u n).val n, fun {m n} h => ((u n).property h).trans (hc h)⟩
    refine ⟨x, fun n => ?_⟩
    rw [← kernel hI, AdicCompletion.val_sub_apply]
    exact sub_self ((u n).val n)

/-- ring.completion.complete.proof. For a finitely generated ideal and any module: (a) the map
`πₙ` to the `n`-th member is surjective with the kernel `Iⁿ M̂`, and it gives an isomorphism
`M̂/IⁿM̂ ≃ M/IⁿM`; (b) the completion is complete. -/
theorem certificate (R : Type*) [CommRing R] (I : Ideal R) (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module R M] :
    (∀ n, Function.Surjective (AdicCompletion.eval I M n) ∧
      LinearMap.ker (AdicCompletion.eval I M n) = I ^ n • ⊤ ∧
      ∃ e : (AdicCompletion I M ⧸ (I ^ n • ⊤ : Submodule R (AdicCompletion I M))) ≃ₗ[R]
        M ⧸ (I ^ n • ⊤ : Submodule R M), ∀ x, e (Submodule.Quotient.mk x) = x.val n) ∧
    IsAdicComplete I (AdicCompletion I M) := by
  refine ⟨fun n => ?_, complete hI⟩
  have hs : Function.Surjective (AdicCompletion.eval I M n) := onto n
  have hk : LinearMap.ker (AdicCompletion.eval I M n) = I ^ n • ⊤ :=
    Submodule.ext fun x => kernel hI n x
  exact ⟨hs, hk, (Submodule.quotEquivOfEq _ _ hk.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ hs), fun _ => rfl⟩

end Arche.Lessons.Completion.Complete
