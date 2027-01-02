import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGrpSmallSimpleOneSixEightEightPoints1.Normal

abbrev K := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def action (a b c d : K) : Option K → Option K
  | none => if c = 0 then none else some (a / c)
  | some x => if c*x+d = 0 then none else some ((a*x+b)/(c*x+d))

lemma squares : ∀ t : K, t ≠ 0 → (IsSquare t ↔ t = 1 ∨ t = 2 ∨ t = 4) := by
  unfold IsSquare
  decide +kernel

lemma negSquare : ∀ t : K, t ≠ 0 → (IsSquare (-t) ↔ ¬ IsSquare t) := by
  unfold IsSquare
  decide +kernel

lemma divideSquare (t u : K) (hu : u ≠ 0) : IsSquare (t / u^2) ↔ IsSquare t := by
  have s : IsSquare (u^2) := ⟨u, pow_two u⟩
  exact ⟨fun h => by simpa [hu] using h.mul s, fun h => h.div s⟩

lemma normalize (a b c d : K) (h : a*d-b*c ≠ 0) (s : IsSquare (a*d-b*c)) :
    ∃ A B C D : K, A*D-B*C = 1 ∧ action A B C D = action a b c d := by
  obtain ⟨u, hu⟩ := s
  have ne : u ≠ 0 := fun e => h (by simp [hu, e])
  refine ⟨a/u,b/u,c/u,d/u, ?_, ?_⟩
  · rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, hu, div_self (mul_ne_zero ne ne)]
  funext x
  cases x with
  | none =>
    simp only [action, div_eq_zero_iff, ne, or_false, div_div_div_cancel_right₀ ne]
  | some x =>
    simp only [action, div_mul_eq_mul_div, ← add_div, div_div_div_cancel_right₀ ne,
      div_eq_zero_iff, ne, or_false]

end Arche.Lessons.Astra.ClaimsDevGrpSmallSimpleOneSixEightEightPoints1.Normal
