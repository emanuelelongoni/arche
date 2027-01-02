import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Groups
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Resize
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Bridge
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Base
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Point
import Mathlib
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.ComplexGroups
open Set Arche.Lessons.RiemannSurfaces.Shared
open scoped Manifold ContDiff

def Extension (G : Type*) [Group G] : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc ℂ) L),
    FiniteDimensional (RatFunc ℂ) L ∧ IsGalois (RatFunc ℂ) L ∧ Nonempty (Gal(L / RatFunc ℂ) ≃* G)

theorem fromCover {G : Type*} [Group G] [Finite G] {k : ℕ} (h : Groups.FromPlane G k) :
    Extension G := by
  obtain ⟨_,_,_,_,_,_,X,t,c,m,t2,con,cp,f,_,_,_,_,hf,ht,fd,_,gal,iso⟩ := h
  exact ⟨Shared.M X,inferInstance,(Shared.pull _ (Arche.Lessons.RiemannSurfaces.Functions.mero_toC hf)
    ht).toAlgebra,fd,gal,iso⟩

theorem allGroups (sep : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [ConnectedSpace X] [CompactSpace X], Riemann.Separation X)
    (G : Type*) [Group G] [Finite G] :
    Extension G ∧ ∀ (k : ℕ) (a : Fin k → G), Subgroup.closure (range a) = ⊤ →
      Extension G ∧ Groups.FromPlane G k := by
  obtain ⟨a,ha⟩ := Regular.finiteGenerators G
  refine ⟨fromCover (Groups.realize sep a ha), fun k v h => ?_⟩
  have cover := Groups.realize sep v h
  cases k with
  | zero =>
    obtain ⟨_,_,gal,_,iso⟩ := Regular.zero v h
    exact ⟨⟨RatFunc ℂ,inferInstance,inferInstance,inferInstance,gal,iso⟩,cover⟩
  | succ k => exact ⟨fromCover cover,cover⟩

theorem certificate (G : Type*) [Group G] [Finite G] :
    Extension G ∧ ∀ (k : ℕ) (a : Fin k → G), Subgroup.closure (range a) = ⊤ →
      Extension G ∧ Groups.FromPlane G k :=
  allGroups Point.quoted G
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.ComplexGroups
