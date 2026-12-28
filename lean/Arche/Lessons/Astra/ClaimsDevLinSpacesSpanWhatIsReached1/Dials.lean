import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSpacesSpanWhatIsReached1.Dials

theorem certificate (x y z : ℤ) :
    Even ((x+z)+(x+y)+(y+z)) ∧
    ¬ List.Perm [x+z,x+y,y+z] [1,0,0] := by
  have h : Even ((x+z)+(x+y)+(y+z)) := ⟨x+y+z, by ring⟩
  refine ⟨h, fun hp => ?_⟩
  have e := hp.sum_eq
  simp only [List.sum_cons, List.sum_nil] at e
  obtain ⟨a,ha⟩ := h
  omega

end Arche.Lessons.Astra.ClaimsDevLinSpacesSpanWhatIsReached1.Dials
