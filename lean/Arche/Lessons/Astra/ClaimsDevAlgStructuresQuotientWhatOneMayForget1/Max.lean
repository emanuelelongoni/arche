import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAlgStructuresQuotientWhatOneMayForget1.Max

/-- Taking the maximum respects exactly the equivalences whose classes are intervals. -/
theorem maximum (r : Fin 12 → Fin 12 → Prop) (h : Equivalence r) :
    (∀ a b c d, r a b → r c d → r (max a c) (max b d)) ↔
      ∀ a b c, a ≤ b → b ≤ c → r a c → r a b := by
  constructor
  · intro respect a b c ab bc ac
    have mid := respect a c b b ac (h.refl b)
    rw [max_eq_right ab, max_eq_left bc] at mid
    exact h.trans ac (h.symm mid)
  · intro interval
    have fixed (a b c : Fin 12) (ab : r a b) : r (max a c) (max b c) := by
      rcases le_total a c with ac | ca <;> rcases le_total b c with bc | cb
      · rw [max_eq_right ac, max_eq_right bc]
        exact h.refl c
      · rw [max_eq_right ac, max_eq_left cb]
        exact h.trans (h.symm (interval a c b ac cb ab)) ab
      · rw [max_eq_left ca, max_eq_right bc]
        exact h.trans ab (interval b c a bc ca (h.symm ab))
      · rw [max_eq_left ca, max_eq_left cb]
        exact ab
    intro a b c d ab cd
    apply h.trans (fixed a b c ab)
    rw [max_comm b c, max_comm b d]
    exact fixed c d b cd

end Arche.Lessons.Astra.ClaimsDevAlgStructuresQuotientWhatOneMayForget1.Max
