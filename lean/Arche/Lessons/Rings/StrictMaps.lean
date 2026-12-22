import Mathlib

namespace Arche.StrictMaps

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

theorem implications (f : P → Q) :
    ((∀ x y, x ≤ y ↔ f x ≤ f y) → StrictMono f) ∧ (StrictMono f → Monotone f) := by
  constructor
  · intro reflect x y h
    exact lt_of_le_not_ge ((reflect x y).mp h.le)
      (fun back => h.not_ge ((reflect y x).mpr back))
  · intro strict x y h
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (strict lt).le

theorem constant : Monotone (fun _ : ℕ => (0 : ℕ)) ∧
    ¬ StrictMono (fun _ : ℕ => (0 : ℕ)) :=
  ⟨fun _ _ _ => le_rfl, fun h => lt_irrefl 0 (h Nat.zero_lt_one)⟩

def weight (p : ℕ × ℕ) := p.1 + p.2

theorem collapsed : StrictMono weight ∧ weight (1,0) = weight (0,1) ∧
    ¬ (∀ x y, x ≤ y ↔ weight x ≤ weight y) := by
  refine ⟨?_,rfl,?_⟩
  · intro x y h
    have a := h.le.1
    have b := h.le.2
    have c := h.not_ge
    change ¬ (y.1 ≤ x.1 ∧ y.2 ≤ x.2) at c
    unfold weight
    omega
  · intro h
    have bad : (1:ℕ) ≤ 0 := ((h (1,0) (0,1)).mpr (by decide)).1
    exact Nat.not_succ_le_zero _ bad

end Arche.StrictMaps
