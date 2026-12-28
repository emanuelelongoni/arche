import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Cyclic
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Atlas
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.FiniteOrbit
open Atlas Topology Set
noncomputable section
abbrev L := ↥(Y 2)
abbrev T := Cyclic.Surface 2
def blow (z : L) : T := ⟨proj 2 z.val,equation z.property⟩

structure Orbit (G B Q : Type) [TopologicalSpace B] [TopologicalSpace Q] where
  ρ : L → B
  σ : T → Q
  a : G → L ≃ₜ L
  b : G → T ≃ₜ T
  top : IsQuotientMap ρ
  target : IsQuotientMap σ
  orbit : ∀ x y, ρ x = ρ y ↔ ∃ g, a g x = y
  orbits : ∀ x y, σ x = σ y ↔ ∃ g, b g x = y
  commute : ∀ g x, blow (a g x) = b g (blow x)
  zero_fixed : ∀ g, b g ⟨0,by simp⟩ = ⟨0,by simp⟩

namespace Orbit
variable {G B Q : Type} [TopologicalSpace B] [TopologicalSpace Q] (O : Orbit G B Q)

def q (y : B) : Q := O.σ (blow (O.top.surjective y).choose)
def o := O.σ ⟨0,by simp⟩

lemma eq (x : L) : O.q (O.ρ x) = O.σ (blow x) := by
  obtain ⟨g,h⟩ := (O.orbit _ _).mp (O.top.surjective (O.ρ x)).choose_spec
  exact (O.orbits _ _).mpr ⟨g,(O.commute g _).symm.trans (congrArg blow h)⟩

lemma zero (x : L) : O.q (O.ρ x) = O.o ↔ (blow x).val = 0 := by
  rw [eq,o]
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (O.orbits _ _).mp h.symm
    rw [O.zero_fixed] at hg
    exact congrArg Subtype.val hg.symm
  · intro h
    exact congrArg O.σ (Subtype.ext h)

lemma openMap : IsOpenMap O.ρ := by
  intro U hU
  rw [← O.top.isOpen_preimage]
  have e : O.ρ ⁻¹' (O.ρ '' U) = ⋃ g, O.a g '' U := by
    ext x
    simp only [mem_preimage,mem_image,mem_iUnion,O.orbit]
    aesop
  rw [e]
  exact isOpen_iUnion fun g => (O.a g).isOpenMap _ hU

lemma onto : Function.Surjective O.q := by
  intro u
  obtain ⟨x,rfl⟩ := O.target.surjective u
  obtain ⟨z,hz,he⟩ : ∃ z ∈ Y 2, proj 2 z = x.val := by
    by_cases h : x.val = 0
    · refine ⟨patch 0 (0,0),⟨0,by decide,_,rfl⟩,?_⟩
      rw [h,formula (by decide : 0 < 2)]
      simp
    obtain ⟨z,⟨hz,he⟩,_⟩ := fibre (by decide : 2 ≤ 2) _ x.property h
    exact ⟨z,hz,he⟩
  exact ⟨O.ρ ⟨z,hz⟩,(O.eq _).trans (congrArg O.σ (Subtype.ext he))⟩

lemma single (x y : B) (h : O.q x ≠ O.o) (he : O.q x = O.q y) : x = y := by
  obtain ⟨u,rfl⟩ := O.top.surjective x
  obtain ⟨v,rfl⟩ := O.top.surjective y
  rw [O.eq,O.eq] at he
  obtain ⟨g,hg⟩ := (O.orbits _ _).mp he.symm
  have hv := (O.commute g v).trans hg
  refine ((O.orbit _ _).mpr ⟨g,Subtype.ext ?_⟩).symm
  exact (fibre (by decide : 2 ≤ 2) _ (blow u).property (mt (O.zero u).mpr h)).unique
    ⟨(O.a g v).property,congrArg Subtype.val hv⟩ ⟨u.property,rfl⟩

lemma blow_proper : IsProperMap blow := by
  have c : Continuous blow := ((continuous_proj 2).domRestrict).subtype_mk _
  apply isProperMap_of_comp_of_t2 c continuous_subtypeVal
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_subtypeVal.comp c,?_⟩
  intro K hk
  apply (show IsEmbedding (Subtype.val : L → Z) from IsEmbedding.subtypeVal).isCompact_iff.mpr
  convert Atlas.proper (by decide : 2 ≤ 2) _ hk using 1
  ext z
  exact ⟨fun ⟨x,hx,e⟩ => e ▸ (show x.val ∈ Y 2 ∩ proj 2 ⁻¹' K from ⟨x.property,hx⟩),
    fun h => ⟨⟨z,h.1⟩,h.2,rfl⟩⟩

lemma finiteProper [Finite G] : IsProperMap O.σ := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨O.target.continuous,?_,?_⟩
  · intro U hU
    rw [← O.target.isClosed_preimage]
    have e : O.σ ⁻¹' (O.σ '' U) = ⋃ g, O.b g '' U := by
      ext x
      simp only [mem_preimage,mem_image,mem_iUnion,O.orbits]
      aesop
    rw [e]
    exact isClosed_iUnion_of_finite fun g => (O.b g).isClosedMap _ hU
  · intro y
    obtain ⟨x,rfl⟩ := O.target.surjective y
    have e : O.σ ⁻¹' {O.σ x} = range (fun g => O.b g x) := by
      ext z
      exact Eq.comm.trans (O.orbits x z)
    rw [e]
    exact (finite_range _).isCompact

lemma proper [Finite G] : IsProperMap O.q := by
  have e : O.q ∘ O.ρ = O.σ ∘ blow := funext O.eq
  have h : IsProperMap (O.q ∘ O.ρ) := e.symm ▸ O.finiteProper.comp blow_proper
  exact isProperMap_of_comp_of_surj O.top.continuous (O.top.continuous_iff.mpr h.continuous)
    h O.top.surjective

end Orbit

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.FiniteOrbit
