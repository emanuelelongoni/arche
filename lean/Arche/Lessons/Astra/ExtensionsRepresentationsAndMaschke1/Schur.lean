import Mathlib
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.KernelImage

namespace Arche.Lessons.Astra.ExtensionsRepresentationsAndMaschke1.Schur

open Arche.Lessons.GroupProofs.ExtensionsCharacters2.KernelImage

variable {F G V W : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

def Irred (ρ : Representation F G V) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule F V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤

theorem kernelAndImage {ρ : Representation F G V} {σ : Representation F G W}
    (hρ : Irred ρ) (hσ : Irred σ) (T : V →ₗ[F] W)
    (h : ∀ g, T ∘ₗ ρ g = σ g ∘ₗ T) :
    T = 0 ∨ (Function.Bijective T ∧ ∃ S : W →ₗ[F] V, S ∘ₗ T = LinearMap.id ∧
      T ∘ₗ S = LinearMap.id ∧ ∀ g, S ∘ₗ σ g = ρ g ∘ₗ S) := by
  by_cases z : T = 0
  · exact .inl z
  have k := (hρ.2 _ (ker_invariant h)).resolve_right (fun e => z (LinearMap.ker_eq_top.mp e))
  have r := (hσ.2 _ (range_invariant h)).resolve_left (fun e => z (LinearMap.range_eq_bot.mp e))
  have bij : Function.Bijective T :=
    ⟨LinearMap.ker_eq_bot.mp k,LinearMap.range_eq_top.mp r⟩
  exact .inr ⟨bij,((kernel_and_image ρ σ).1 T h).2.2 bij⟩

theorem subtractEigenvalue [IsAlgClosed F] [FiniteDimensional F V]
    {ρ : Representation F G V} (hρ : Irred ρ) (T : V →ₗ[F] V)
    (h : ∀ g, T ∘ₗ ρ g = ρ g ∘ₗ T) :
    ∃ c : F, T = c • LinearMap.id := by
  have := hρ.1
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  refine ⟨c,sub_eq_zero.mp ?_⟩
  rcases kernelAndImage hρ hρ _ (sub_scalar h c) with z|⟨bij,_⟩
  · exact z
  · have e : (T - c • LinearMap.id : V →ₗ[F] V) v = 0 := by
      change T v - c • v = 0
      exact sub_eq_zero.mpr hv.apply_eq_smul
    exact (hv.2 (bij.1 (e.trans (map_zero _).symm))).elim

end Arche.Lessons.Astra.ExtensionsRepresentationsAndMaschke1.Schur
