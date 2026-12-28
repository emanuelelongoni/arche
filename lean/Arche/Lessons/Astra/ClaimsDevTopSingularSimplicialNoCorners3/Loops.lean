import Arche.Lessons.Singular.Chains

namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Loops

open Arche.Lessons.Singular.Chains Arche.Lessons.Singular.Pairs

variable {X : Type} [TopologicalSpace X]

lemma cycle (u : C(Δ 2,X)) (hu : u (corner 0) = u (corner 1)) :
    Finsupp.single u (1 : ℤ) ∈ Z (all (Sing ℤ X)) (within ℤ ∅) 2 := by
  have he : u.comp (face (0 : Fin 2)) = u.comp (face (1 : Fin 2)) := by
    apply ContinuousMap.ext
    intro t
    have ht : t = corner 0 := by
      apply Subtype.ext
      funext i
      fin_cases i
      simpa [corner, Fin.sum_univ_one] using t.2.2
    rw [ht, ContinuousMap.comp_apply, ContinuousMap.comp_apply, face, face, aff_corner, aff_corner]
    exact hu.symm
  refine ⟨trivial, ?_⟩
  change bd ℤ X 1 (Finsupp.single u 1) ∈ (within ℤ (∅ : Set X)).S 1
  simp [bd_single, Fin.sum_univ_two, he]
  exact Submodule.zero_mem _

noncomputable def cl (u : C(Δ 2,X)) (hu : u (corner 0) = u (corner 1)) :
    HAbs ℤ X 1 := cls (cycle u hu)

theorem border (u v : C(Δ 2,X)) (hu : u (corner 0) = u (corner 1))
    (hv : v (corner 0) = v (corner 1)) :
    cl u hu = cl v hv ↔ ∃ z, bd ℤ X 2 z = Finsupp.single u 1 - Finsupp.single v 1 := by
  erw [cl, cl, cls_eq, mem_B]
  constructor
  · rintro ⟨z, _, q, hq, eq⟩
    have hzero : q = 0 := by
      change (q : C(Δ 2,X) →₀ ℤ) ∈ Finsupp.supported ℤ ℤ {σ | ∀ t, σ t ∈ (∅ : Set X)} at hq
      apply Finsupp.ext
      intro σ
      by_contra h
      exact (Finsupp.mem_supported ℤ _).mp hq (Finsupp.mem_support_iff.mpr h) (corner 0)
    rw [hzero, add_zero] at eq
    exact ⟨z, eq⟩
  · rintro ⟨z, eq⟩
    exact ⟨z, trivial, 0, Submodule.zero_mem _, (add_zero _).trans eq⟩

lemma natural {Y : Type} [TopologicalSpace Y] (f : C(X,Y)) (u : C(Δ 2,X))
    (hu : u (corner 0) = u (corner 1)) :
    mapAbs ℤ f 1 (cl u hu) = cl (f.comp u) (congrArg f hu) := by
  unfold mapAbs mapRel cl
  erw [map_cls, cls_eq]
  change psh ℤ f 2 (Finsupp.single u 1) - Finsupp.single (f.comp u) 1 ∈ _
  erw [psh_single, sub_self]
  exact Submodule.zero_mem _

end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Loops
