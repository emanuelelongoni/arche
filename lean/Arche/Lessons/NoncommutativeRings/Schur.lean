import Mathlib

namespace Arche.Lessons.NoncommutativeRings.Schur

open Module LinearMap Submodule
noncomputable section

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [IsSimpleModule R M] [IsSimpleModule R N]

/-- ring.noncomm.schur.proof (a), including the linear inverse. -/
theorem iso (f : M →ₗ[R] N) : f = 0 ∨ ∃ e : M ≃ₗ[R] N, e.toLinearMap = f := by
  by_cases h : f = 0
  · exact .inl h
  have hk := (eq_bot_or_eq_top (ker f)).resolve_right (mt ker_eq_top.mp h)
  have hr := (eq_bot_or_eq_top (LinearMap.range f)).resolve_left (mt range_eq_bot.mp h)
  exact .inr ⟨LinearEquiv.ofBijective f ⟨ker_eq_bot.mp hk, range_eq_top.mp hr⟩, rfl⟩

/-- ring.noncomm.schur.proof (a), division property. -/
theorem division (f : Module.End R M) (h : f ≠ 0) : IsUnit f := by
  obtain ⟨e, rfl⟩ := (iso f).resolve_left h
  exact ⟨⟨_, e.symm.toLinearMap, by ext; simp, by ext; simp⟩, rfl⟩

/-- ring.noncomm.schur.proof (b). -/
theorem scalar (K : Type*) [Field K] [IsAlgClosed K] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [FiniteDimensional K M] (f : Module.End R M) :
    ∃ c : K, ∀ x, f x = c • x := by
  have := IsSimpleModule.nontrivial R M
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (f.restrictScalars K)
  obtain ⟨x,hx,hne⟩ := hc.exists_hasEigenvector
  let g : Module.End R M := f - c • LinearMap.id
  have hz : g x = 0 := sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hx)
  have hg : g = 0 := by
    refine (iso g).resolve_right ?_
    rintro ⟨e,he⟩
    exact hne (e.injective (by change e.toLinearMap x = e.toLinearMap 0; rw [he,hz,map_zero]))
  exact ⟨c, fun y => sub_eq_zero.mp (show g y = 0 by rw [hg]; rfl)⟩

/-- ring.noncomm.schur.proof, both parts with independent module data. -/
theorem schur (f : M →ₗ[R] N) (u : Module.End R M)
    (K A V : Type*) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [IsSimpleModule A V] [FiniteDimensional K V] (v : Module.End A V) :
    (f = 0 ∨ ∃ e : M ≃ₗ[R] N, e.toLinearMap = f) ∧
    (u ≠ 0 → IsUnit u) ∧ (∃ c : K, ∀ x, v x = c • x) :=
  ⟨iso f, division u, scalar K v⟩

end
end Arche.Lessons.NoncommutativeRings.Schur
