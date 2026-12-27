import Arche.Lessons.Simplicial.Components

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim1.Components
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Components

variable {V : Type} [Finite V] [LinearOrder V] (K : Complex V)

/-- The class of the singleton chain on a vertex, in ordinary H₀. -/
noncomputable def corner (a : Vertex K) : H ℤ K false 1 :=
  Submodule.Quotient.mk (⟨vtx ℤ a.val, by
    refine ⟨?_, by simp [diff]⟩
    simpa [word] using gen ℤ (K := K) (l := [a.val]) (by simpa using a.property)⟩ :
    Z ℤ K false 1)

lemma component (a : Vertex K) :
    componentBasis ℤ K (part (edge K) a) =
      (edges ℤ (edge K)).mkQ (Finsupp.single a 1) := by
  apply (classEquiv ℤ (edge K)).injective
  rw [componentBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  change _ = total ℤ (edge K) (Finsupp.single a 1)
  simp [total]

lemma vertex (a : Vertex K) :
    homologyBasis ℤ K (part (edge K) a) = corner K a := by
  unfold homologyBasis
  dsimp only
  rw [Module.Basis.map_apply, component]
  let z : Z ℤ K false 1 := ⟨coords ℤ K (Finsupp.single a 1), by
    refine ⟨?_, by simp [diff]⟩
    rw [← coordRange]
    exact ⟨_, rfl⟩⟩
  change Submodule.Quotient.mk z = corner K a
  unfold corner
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp [z, coords]

/-- Any choice of one vertex per edge-connected component gives the
same basis of the free abelian group H₀, including for the empty complex. -/
theorem pieces :
    Module.Free ℤ (H ℤ K false 1) ∧
    (∃ pick : Parts (edge K) → Vertex K, ∀ i, part (edge K) (pick i) = i) ∧
    ∀ pick : Parts (edge K) → Vertex K, (∀ i, part (edge K) (pick i) = i) →
      ∀ i, homologyBasis ℤ K i = corner K (pick i) := by
  refine ⟨Module.Free.of_basis (homologyBasis ℤ K), ⟨Quotient.out, Quotient.out_eq⟩, ?_⟩
  intro pick hp i
  exact (congrArg (homologyBasis ℤ K) (hp i).symm).trans (vertex K (pick i))

end Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim1.Components
