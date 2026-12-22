import Mathlib

namespace Arche.ExtremalElements

variable {P : Type*} [PartialOrder P]

theorem greatest (g h : P) (hg : ∀ x, x ≤ g) (hh : ∀ x, x ≤ h) : g = h :=
  le_antisymm (hh g) (hg h)

theorem maximal [Finite P] [Nonempty P] : ∃ m : P, ∀ y, m ≤ y → m = y := by
  classical
  let := Fintype.ofFinite P
  let above := fun x : P => Finset.univ.filter fun y => x < y
  have climb (n : ℕ) (x : P) (size : (above x).card = n) :
      ∃ m : P, x ≤ m ∧ ∀ y, m ≤ y → m = y := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases endpt : ∀ y, x ≤ y → x = y
      · exact ⟨x, le_rfl, endpt⟩
      push Not at endpt
      obtain ⟨y, hxy, ne⟩ := endpt
      have lt := lt_of_le_of_ne hxy ne
      have sub : above y ⊂ above x := by
        constructor
        · intro z hz
          have hyz := (Finset.mem_filter.mp hz).2
          have hxz : x ≤ z := hxy.trans hyz.le
          have neq : x ≠ z := by
            intro eq
            subst z
            exact ne (le_antisymm hxy hyz.le)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hxz neq⟩
        · intro rev
          have bad := rev (show y ∈ above x from Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)
          exact lt_irrefl y (Finset.mem_filter.mp bad).2
      obtain ⟨m, hym, hm⟩ := ih _ (size ▸ Finset.card_lt_card sub) y rfl
      exact ⟨m, hxy.trans hym, hm⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty P)
  obtain ⟨m, _, hm⟩ := climb _ x rfl
  exact ⟨m, hm⟩

end Arche.ExtremalElements
