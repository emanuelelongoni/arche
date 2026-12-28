import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Even
open MeasureTheory Set Real Filter Topology
noncomputable section

abbrev E := AddSubgroup.zmultiples (2 : ℤ)
def two : E := ⟨2, AddSubgroup.mem_zmultiples _⟩

lemma criterion {G : Type*} [AddCommGroup G] (f : E →+ G) :
    (∃ v : ℤ →+ G, ∀ x : E, v x.val = f x) ↔ Even (f two) := by
  constructor
  · rintro ⟨v,h⟩
    refine ⟨v 1, ?_⟩
    rw [← h,← map_add]
    rfl
  · rintro ⟨a,ha⟩
    let v := zmultiplesHom G a
    have e : v two.val = f two := by
      change (2:ℤ) • a = _
      rw [ha, two_zsmul]
    refine ⟨v,fun x => ?_⟩
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
    have eq : x = k • two := Subtype.ext hk.symm
    rw [eq,map_zsmul]
    change v (k • two.val) = _
    rw [map_zsmul,e]

theorem certificate :
    (∀ f : E →+ ℤ, (∃ v : ℤ →+ ℤ, ∀ x : E, v x.val = f x) ↔ Even (f two)) ∧
    (∀ f : E →+ ℚ, ∃ v : ℤ →+ ℚ, ∀ x : E, v x.val = f x) := by
  refine ⟨criterion, fun f => (criterion f).mpr ?_⟩
  exact ⟨f two / 2, by ring⟩

end
end Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Even
