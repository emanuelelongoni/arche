import Mathlib

namespace Arche.Lessons.CommutativeRings.ArtinTate

open Algebra
variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  [FiniteType A C] [Module.Finite B C]

lemma coefficients : ∃ D : Subalgebra A B, FiniteType A D ∧ Module.Finite D C := by
  classical
  obtain ⟨x,hx⟩ := (inferInstance : FiniteType A C).out
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := B) (M := C)
  let y : Option (Fin n) → C := fun i => i.elim 1 v
  have hy : Submodule.span B (Set.range y) = ⊤ := by
    apply top_unique
    rw [← hv]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨some i,rfl⟩)
  have expand (u : C) : ∃ c : Option (Fin n) → B, ∑ i, c i • y i = u :=
    (Submodule.mem_span_range_iff_exists_fun B).mp (by rw [hy]; trivial)
  choose c hc using expand
  let S := (x : Set C) ∪ Set.range (fun ij : Option (Fin n) × Option (Fin n) =>
    y ij.1 * y ij.2)
  have hs : S.Finite := x.finite_toSet.union (Set.finite_range _)
  let T := Set.image2 c S Set.univ
  let D := adjoin A T
  have hd : FiniteType A D := FiniteType.adjoin_of_finite (hs.image2 c (Set.finite_univ))
  let W := Submodule.span D (Set.range y)
  have hw (u : C) (hu : u ∈ S) : u ∈ W := by
    apply (Submodule.mem_span_range_iff_exists_fun D).mpr
    exact ⟨fun i => ⟨c u i, subset_adjoin ⟨u,hu,i,trivial,rfl⟩⟩,hc u⟩
  have one : (1 : C) ∈ W := Submodule.subset_span ⟨none,rfl⟩
  have mul (u v : C) (hu : u ∈ W) (hv : v ∈ W) : u * v ∈ W := by
    refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ W)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact hw _ (.inr ⟨(i,j),rfl⟩)
    · simp
    · simp
    · intro a b d _ _ _ ha hb
      rw [add_mul]; exact W.add_mem ha hb
    · intro a b d _ _ _ ha hb
      rw [mul_add]; exact W.add_mem ha hb
    · intro r a b _ _ h
      rw [smul_mul_assoc]; exact W.smul_mem r h
    · intro r a b _ _ h
      rw [mul_smul_comm]; exact W.smul_mem r h
  have top : W = ⊤ := by
    apply top_unique
    intro u _
    have hu : u ∈ adjoin A (x : Set C) := by rw [hx]; trivial
    refine adjoin_induction (p := fun z _ => z ∈ W)
      (fun z hz => hw z (.inl hz)) ?_ (fun _ _ _ _ => W.add_mem)
      (fun a b _ _ => mul a b) hu
    intro r
    simpa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply A D C] using
      W.smul_mem (algebraMap A D r) one
  exact ⟨D,hd,⟨⟨Finset.univ.image y, by simpa [W] using top⟩⟩⟩

/-- ring.comm.artin-tate.proof -/
theorem descent [IsNoetherianRing A] (hinj : Function.Injective (algebraMap B C)) :
    FiniteType A B := by
  obtain ⟨D,hd,hc⟩ := coefficients A B C
  have : IsNoetherianRing D := FiniteType.isNoetherianRing A D
  have : Module.Finite D B :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom D B C).toLinearMap hinj
  exact hd.trans (inferInstance : FiniteType D B)

end Arche.Lessons.CommutativeRings.ArtinTate
