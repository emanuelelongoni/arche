import Mathlib

namespace Arche.Lessons.Astra.SeriesSeriesAndRefinements1.Steps

open Subgroup QuotientGroup

variable {G H : Type*} [Group G] [Group H]

lemma lift (f : G →* H) (hf : Function.Surjective f) {A B : Subgroup H}
    (h : (B.subgroupOf A).Normal) :
    ∃ _hn : ((B.comap f).subgroupOf (A.comap f)).Normal,
      Nonempty (((A.comap f) ⧸ ((B.comap f).subgroupOf (A.comap f))) ≃* (A ⧸ B.subgroupOf A)) := by
  let r : A.comap f →* A := (f.comp (A.comap f).subtype).codRestrict A (fun x => x.property)
  have hr : Function.Surjective r := by
    rintro ⟨a,ha⟩
    obtain ⟨g,rfl⟩ := hf a
    exact ⟨⟨g,ha⟩,rfl⟩
  let ρ := (mk' (B.subgroupOf A)).comp r
  have sur : Function.Surjective ρ := (mk'_surjective _).comp hr
  have ker : (B.comap f).subgroupOf (A.comap f) = ρ.ker :=
    Subgroup.ext fun x => (QuotientGroup.eq_one_iff (N := B.subgroupOf A) (r x)).symm
  have hn : ((B.comap f).subgroupOf (A.comap f)).Normal := ker.symm ▸ ρ.normal_ker
  exact ⟨hn,⟨(quotientMulEquivOfEq ker).trans (quotientKerEquivOfSurjective ρ sur)⟩⟩

lemma push (f : G →* H) {A B : Subgroup G} (le : B ≤ A) (h : (B.subgroupOf A).Normal) :
    ((B.map f).subgroupOf (A.map f)).Normal := by
  constructor
  intro b hb a
  obtain ⟨x,hx,ex⟩ := show b.val ∈ B.map f from hb
  obtain ⟨g,hg,eg⟩ := a.property
  refine ⟨g*x*g⁻¹,h.conj_mem ⟨x,le hx⟩ hx ⟨g,hg⟩,?_⟩
  rw [map_mul,map_mul,map_inv,eg,ex]
  rfl

end Arche.Lessons.Astra.SeriesSeriesAndRefinements1.Steps
