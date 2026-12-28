import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Prism
-- The generators are ordered vertex triples. Edges may take values in
-- any additive group, in particular the free abelian group of singular chains.
noncomputable def boundary {X G : Type*} [AddCommGroup G] (e : X → X → G) :
    FreeAddCommGroup (X × X × X) →+ G :=
  FreeAddCommGroup.lift fun ⟨a,b,c⟩ => e b c - e a c + e a b

theorem certificate {X G : Type*} [AddCommGroup G] (e : X → X → G) (v₀ v₁ w₀ w₁ : X) :
    boundary e (FreeAddCommGroup.of (v₀,w₀,w₁) - FreeAddCommGroup.of (v₀,v₁,w₁)) =
    e w₀ w₁ - e v₀ v₁ - (e v₁ w₁ - e v₀ w₀) := by
  simp [boundary]
  abel
end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Prism
