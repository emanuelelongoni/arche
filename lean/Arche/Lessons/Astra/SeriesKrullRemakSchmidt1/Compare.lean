import Mathlib
import Arche.Lessons.GroupSeries.RemakCentralAutomorphisms
import Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
namespace Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Compare
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.RemakDecompositionTools
open Arche.Lessons.GroupSeries.RemakCentralAutomorphisms Arche.Lessons.GroupSeries.CompositionSeriesChainConditions
open Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
variable {G : Type*} [Group G]

def Classification (G : Type*) [Group G] : Prop :=
  HasRemak G ∧ ∀ {r s : ℕ} (H : Fin r → Subgroup G) (K : Fin s → Subgroup G),
    IsRemak H → IsRemak K → r = s ∧
      ∃ σ : Fin r ≃ Fin s, ∀ i, Nonempty (H i ≃* K (σ i))

lemma compare [Nontrivial G] (a : MaxOn G Subgroup.Normal) (b : MinOn G Subgroup.Normal) :
    Classification G := by
  refine ⟨(extremalCertificate G).1 (.inl a),?_⟩
  intro r s H K h k
  obtain ⟨e,_,p⟩ := exchange a b h k
  refine ⟨by simpa using Fintype.card_congr e,e,fun i => ?_⟩
  let f := pr (K ∘ e) i
  have d : Set.BijOn f (H i) (K (e i)) := p i
  let g : H i →* K (e i) := (f.comp (H i).subtype).codRestrict _ fun x => d.mapsTo x.property
  refine ⟨MulEquiv.ofBijective g ⟨fun x y he => Subtype.ext (d.injOn x.property y.property
    (congrArg Subtype.val he)),?_⟩⟩
  intro y
  obtain ⟨x,hx,eq⟩ := d.surjOn y.property
  exact ⟨⟨x,hx⟩,Subtype.ext eq⟩

theorem certificate (G : Type*) [Group G] [Nontrivial G] :
    (MaxOn G Subgroup.Normal → MinOn G Subgroup.Normal → Classification G) ∧
    (Finite G → Classification G) ∧ ((∃ S : Series G, S.IsChief) → Classification G) := by
  refine ⟨compare,fun _ => ?_,fun h => ?_⟩
  · exact (conditions_of_finite Subgroup.Normal).elim compare
  · exact ((composition_and_chief_series G).2.1.1.mp h).elim compare


end Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Compare
