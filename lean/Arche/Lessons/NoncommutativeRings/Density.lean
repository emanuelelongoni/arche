import Mathlib

namespace Arche.Lessons.NoncommutativeRings.Density

open Module LinearMap Submodule
noncomputable section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsSimpleModule R M]

/-- ring.noncomm.density.proof. Induct on a bound for the size of the index set. -/
theorem interpolate {ι : Type*} [Fintype ι] (x : ι → M)
    (hx : LinearIndependent (Module.End R M) x) (y : ι → M) :
    ∃ r : R, ∀ i, r • x i = y i := by
  classical
  suffices aux : ∀ n : ℕ, ∀ (s : Finset ι), s.card ≤ n →
      ∀ z : s → M, ∃ r : R, ∀ i : s, r • x i = z i by
    obtain ⟨r,h⟩ := aux _ Finset.univ le_rfl (fun i => y i)
    exact ⟨r,fun i => h ⟨i,Finset.mem_univ _⟩⟩
  intro n
  induction n with
  | zero =>
    intro s hs z
    have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    exact ⟨0,fun i => False.elim (by simpa [e] using i.property)⟩
  | succ n ih =>
    intro s hs z
    have isolate (i : s) : ∃ r : R, r • x i = z i ∧ ∀ j : s, j ≠ i → r • x j = 0 := by
      let t := s.erase i.val
      let F : R →ₗ[R] (t → M) := LinearMap.pi fun j => toSpanSingleton R M (x j)
      let g := toSpanSingleton R M (x i)
      have onto : Function.Surjective F := by
        have ht : t.card ≤ n := by unfold t; rw [Finset.card_erase_of_mem i.property]; omega
        intro w
        obtain ⟨r,h⟩ := ih t ht w
        exact ⟨r,funext h⟩
      have hn : ¬ ker F ≤ ker g := by
        intro le
        let θ := F.liftOfSurjective onto ⟨g,le⟩
        have hθ : θ (F 1) = x i := by
          unfold θ
          rw [LinearMap.equivOfSurjective_apply]
          exact one_smul R _
        let u := LinearMap.single R (fun _ : t => M)
        have decomp : F 1 = ∑ j : t, u j (x j) := by
          funext j
          change (1 : R) • x j = _
          simp [u, Finset.sum_apply, Pi.single_apply]
        rw [decomp,map_sum] at hθ
        apply hx.notMem_span_image (s := (t : Set ι)) (x := i.val) (by simp [t])
        rw [← hθ]
        apply Submodule.sum_mem
        intro j _
        exact Submodule.smul_mem _ (θ.comp (u j) : Module.End R M)
          (subset_span (Set.mem_image_of_mem x j.property))
      have full : (ker F).map g = ⊤ := by
        apply (eq_bot_or_eq_top _).resolve_left
        intro e
        apply hn
        intro r hr
        have hm : g r ∈ (ker F).map g := ⟨r,hr,rfl⟩
        rw [e] at hm
        exact mem_ker.mpr hm
      obtain ⟨r,hr,he⟩ := (show z i ∈ (ker F).map g by rw [full]; trivial)
      refine ⟨r,he,fun j hj => ?_⟩
      exact congrFun (mem_ker.mp hr) (⟨j,Finset.mem_erase.mpr
        ⟨fun e => hj (Subtype.ext e),j.property⟩⟩ : t)
    choose r hr hz using isolate
    refine ⟨∑ i, r i,fun j => ?_⟩
    rw [Finset.sum_smul,Finset.sum_eq_single j,hr]
    · exact fun i _ hij => hz i j (Ne.symm hij)
    · simp

end
end Arche.Lessons.NoncommutativeRings.Density
