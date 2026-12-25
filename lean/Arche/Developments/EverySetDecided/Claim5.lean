import Arche.Developments.EverySetDecided.Claim1

set_option autoImplicit false

namespace Arche.Developments.EverySetDecided.Claim5

/-!
Certificate for the claim `m5` of `dev.top.filters.compact-tests.every-set-decided`, stated in "The
limit as an operation".

The notions for filters are explained in `Claim1`. For an ultrafilter `𝓤` on a compact Hausdorff
space and `hU : IsUltra 𝓤`, `lim hU` is the one point to which `𝓤` converges.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Lessons.First.W4Topology.Ultrafilters (IsUltra)
open Arche.Lessons.First.W4Topology.AtAPoint (ContAt)
open Arche.Lessons.First.W4Topology.UltrafilterLimits

/-- The claim `m5`. -/
theorem certificate :
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
      [CompactSpace Y] [T2Space Y],
      -- the operation
      (∀ (𝓤 : Set (Set X)) (hU : IsUltra 𝓤) (x : X), lim hU = x ↔ reaches 𝓤 x) ∧
      -- the closure
      (∀ (A : Set X) (x : X),
        x ∈ closure A ↔ ∃ (𝓤 : Set (Set X)) (hU : IsUltra 𝓤), A ∈ 𝓤 ∧ x = lim hU) ∧
      -- continuity
      ∀ f : X → Y,
        Continuous f ↔ ∀ (𝓤 : Set (Set X)) (hU : IsUltra 𝓤), f (lim hU) = lim (hU.image f)) ∧
    -- an ultrafilter that contains a filter converges wherever the filter does
    (∀ (X : Type*) [TopologicalSpace X] (𝓕 𝓤 : Set (Set X)) (x : X), 𝓕 ⊆ 𝓤 → reaches 𝓕 x →
      reaches 𝓤 x) ∧
    -- in all spaces: where `f` is not continuous, some ultrafilter converges to the point and its
    -- image does not converge to the value
    ∀ (X Y : Type*) [TX : TopologicalSpace X] [TY : TopologicalSpace Y] (f : X → Y) (x : X),
      ¬ ContAt TX TY f x → ∃ 𝓤, IsUltra 𝓤 ∧ reaches 𝓤 x ∧ ¬ reaches (image f 𝓤) (f x) :=
  ⟨fun _ _ _ _ _ _ _ _ => ⟨fun _ hU => lim_eq_iff hU, mem_closure_iff_lim, continuous_iff_lim⟩,
    fun _ _ _ _ _ h hx => reaches_mono h hx, fun _ _ _ _ _ _ => exists_ultra_of_not_contAt⟩

end Arche.Developments.EverySetDecided.Claim5
