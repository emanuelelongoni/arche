import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient2.Integers

/-- All combinations are exactly the multiples of d, with d the least
positive combination. -/
def Generates (P : ℤ → Prop) (d : ℤ) :=
  (∀ a, P a ↔ d ∣ a) ∧ IsLeast {a | P a ∧ 0 < a} d

lemma criterion {P : ℤ → Prop} {d : ℤ} (pos : 0 < d) (e : ∀ a, P a ↔ d ∣ a) :
    Generates P d := by
  refine ⟨e, ⟨(e d).2 dvd_rfl,pos⟩,?_⟩
  intro a ha
  exact Int.le_of_dvd ha.2 ((e a).1 ha.1)

theorem generators :
    Generates (fun a => ∃ x y : ℤ, a = 24*x + 30*y) 6 ∧
    Generates (fun a => ∃ x y : ℤ, a = 5*x + 7*y) 1 ∧
    Generates (fun a => ∃ x y z : ℤ, a = 10*x + 15*y + 25*z) 5 ∧
    Int.gcd 24 30 = 6 ∧ Int.gcd 5 7 = 1 ∧ Nat.gcd (Int.gcd 10 15) 25 = 5 := by
  refine ⟨criterion (by decide) ?_,criterion (by decide) ?_,criterion (by decide) ?_,by decide⟩
  · intro a
    constructor
    · rintro ⟨x,y,rfl⟩
      exact ⟨4*x + 5*y, by ring⟩
    · rintro ⟨k,rfl⟩
      exact ⟨-k,k,by ring⟩
  · intro a
    exact ⟨fun _ => one_dvd _, fun _ => ⟨3*a,-2*a,by ring⟩⟩
  · intro a
    constructor
    · rintro ⟨x,y,z,rfl⟩
      exact ⟨2*x + 3*y + 5*z,by ring⟩
    · rintro ⟨k,rfl⟩
      exact ⟨-k,k,0,by ring⟩

theorem smallest :
    (∀ a : ℤ, (a ≠ 0 ∧ ¬ IsUnit a ∧
      ∀ b : ℤ, b ≠ 0 → ¬ IsUnit b → |a| ≤ |b|) ↔ a = 2 ∨ a = -2) ∧
    (∀ a : ℤ, ∃ q r : ℤ, a = 2*q+r ∧ (r = 0 ∨ IsUnit r)) := by
  constructor
  · intro a
    simp only [Int.isUnit_iff]
    constructor
    · rintro ⟨ha,hu,h⟩
      have bound := h 2 (by decide) (by decide)
      rw [abs_le,abs_of_pos (by decide : (0 : ℤ) < 2)] at bound
      omega
    · rintro (rfl | rfl) <;> refine ⟨by decide,by decide,?_⟩ <;>
        intro b hb hu <;> rcases abs_cases b with ⟨e,hs⟩ | ⟨e,hs⟩ <;>
        norm_num [e] <;> omega
  · intro a
    exact ⟨a/2,a%2,by omega,by rw [Int.isUnit_iff]; omega⟩

end Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient2.Integers
