import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Riemann
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Deck
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Realize
import Mathlib
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Groups
noncomputable section
open Set Arche.Lessons.RiemannSurfaces MonodromyRestrict
open Arche.Lessons.RiemannSurfaces.Shared Functions
open scoped Topology Manifold ContDiff
variable (G : Type*) [Group G] [Finite G]

/-- The extension is the meromorphic field of the indicated compactification.
The base parameter acts by the indicated branched map. -/
def FromPlane (k : ℕ) :=
  ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard = k ∧
  ∃ (S : Set (OnePoint ℂ)), S = insert OnePoint.infty (OnePoint.some '' Z) ∧
  (∃ e : ↥(Zᶜ) ≃ₜ ↥(Sᶜ), ∀ z, (e z).1 = OnePoint.some z.1) ∧
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) ω X)
    (_ : T2Space X) (_ : ConnectedSpace X) (_ : CompactSpace X) (f : X → OnePoint ℂ),
    let p := Sᶜ.restrictPreimage f
    IsCoveringMap p ∧ ConnectedSpace ↥(f ⁻¹' Sᶜ) ∧
    PuncturesUnique.Filled p Subtype.val f ∧ Nonempty (deck p ≃* G) ∧
    ∃ (hf : Holo f) (ht : Filter.Tendsto (toC ∘ f) Filter.cofinite Filter.cofinite),
      letI := (Shared.pull (toC ∘ f) (mero_toC hf) ht).toAlgebra
      FiniteDimensional (RatFunc ℂ) (Shared.M X) ∧ Module.finrank (RatFunc ℂ) (Shared.M X) = Nat.card G ∧
      IsGalois (RatFunc ℂ) (Shared.M X) ∧ Nonempty (Gal(Shared.M X / RatFunc ℂ) ≃* G)

variable {G}
theorem realize (sep : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [ConnectedSpace X] [CompactSpace X], Riemann.Separation X)
    {k : ℕ} (a : Fin k → G) (ha : Subgroup.closure (range a) = ⊤) : FromPlane G k := by
  obtain ⟨s,_,eq,b,γ,hγ,X,t,c,m,t2,con,cp,f,hf,desc⟩ := Realize.surface a ha
  let z := fun i : Fin k => (i.val : ℂ)
  have inj : Function.Injective z := fun i j h => Fin.ext (by simpa [z] using h)
  have hS := finite_range s
  have := path_connected hS hf
  have hp := cov hS hf
  obtain ⟨⟨e⟩,tr⟩ := Deck.certificate a ha (Finite.equivFin G) hγ hf desc
  have fin := fun y => (fin_card hS hf y).1
  have card := fun y => (fin_card hS hf y).2
  have fill := filled hS hf
  refine ⟨range z,finite_range z,by rw [ncard_range_of_injective inj,Nat.card_fin],
    range s,eq,Realize.plane eq,X,t,c,m,t2,con,cp,f,hp,inferInstance,fill,⟨e⟩,hf.holo,Extend.cof fill fin,?_⟩
  obtain ⟨_,_,_,fd,r,gal⟩ := Riemann.consequence hS hp fill fin card (sep X)
  obtain ⟨⟨x⟩,_⟩ := Nat.card_pos_iff.mp (lt_of_lt_of_eq Nat.card_pos (card b).symm)
  obtain ⟨hgal,⟨iso⟩⟩ := gal b x (tr x)
  exact ⟨fd,r,hgal,⟨iso.trans e⟩⟩
end
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Groups
