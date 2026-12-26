import Mathlib.Tactic.NormNum

namespace Arche.Lessons.Astra.ClaimsDevPhilAbsentStandInRootOfOne1.Stand

variable {M : Type*}

/-- The defining condition on a choice of stand-ins. -/
def StandIn (e : (M → Prop) → M) : Prop :=
  ∀ (F : M → Prop) (x : M), F x → (∀ y, F y → y = x) → e F = x

theorem m2 (F : M → Prop) :
    ((∀ e, StandIn e → F (e F)) ↔ (∃! x, F x) ∨ ∀ x, F x) ∧
    ((¬ ∃ x, F x) → ∀ e, StandIn e → ¬ F (e F)) ∧
    ((∃! x, F x) → ∀ e, StandIn e → F (e F)) := by
  classical
  have unique : (∃! x, F x) → ∀ e, StandIn e → F (e F) := by
    rintro ⟨x, hx, only⟩ e he
    rw [he F x hx only]
    exact hx
  refine ⟨⟨?_, ?_⟩, fun h e _ he => h ⟨e F, he⟩, unique⟩
  · intro h
    by_cases hF : ∃! x, F x
    · exact Or.inl hF
    right
    intro d
    let e := fun P : M → Prop => if hp : ∃! x, P x then hp.exists.choose else d
    have he : StandIn e := by
      intro P x hx only
      have hp : ∃! y, P y := ⟨x, hx, only⟩
      unfold e
      rw [dite_eq_left hp]
      exact only _ hp.exists.choose_spec
    have hd := h e he
    unfold e at hd
    rwa [dite_eq_right hF] at hd
  · rintro (h | h)
    · exact unique h
    · exact fun e _ => h (e F)

end Arche.Lessons.Astra.ClaimsDevPhilAbsentStandInRootOfOne1.Stand
