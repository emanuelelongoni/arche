import Arche.Lessons.Loops.BorsukUlam

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Sphere
open Arche.Lessons.Loops Degree BorsukUlam
noncomputable section

def equator : C(Circle, S) :=
  ⟨fun z => ⟨((z : ℂ), (0 : ℝ)), by simp⟩, by fun_prop⟩

lemma north (z : Circle) : cap (boundary z) = equator z := by
  apply Subtype.ext
  simp [cap, boundary, equator]

lemma zero (F : C(S, Circle)) : degree (F.comp equator) = 0 := by
  apply (extension_iff _).mp
  exact ⟨⟨F ∘ cap, F.continuous.comp ccap⟩, fun z => congrArg F (north z)⟩

theorem certificate (F : C(S, Circle)) : degree (F.comp equator) = 0 ∧
    ¬ ∃ e : Circle ≃ₜ Circle, ∀ z, F (equator z) = e z := by
  refine ⟨zero F, ?_⟩
  rintro ⟨e, he⟩
  let g : C(S, Circle) := e.symm.toContinuousMap.comp F
  have h : g.comp equator = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    change e.symm (F (equator z)) = z
    rw [he, e.symm_apply_apply]
  have hz := zero g
  rw [h] at hz
  have ho := compute (ContinuousMap.id Circle) (a := fun s => s.val)
    continuous_subtypeVal (fun _ => rfl)
  simp [hz] at ho

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Sphere
