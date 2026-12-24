import Mathlib

namespace Arche.StrictMaps

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

theorem strictOfInjective (f : P → Q) (h : Monotone f) (inj : Function.Injective f) :
    StrictMono f := by
  intro x y lt
  exact lt_of_le_of_ne (h lt.le) (fun eq => lt.ne (inj eq))

theorem implications (f : P → Q) :
    ((∀ x y, x ≤ y ↔ f x ≤ f y) → StrictMono f) ∧ (StrictMono f → Monotone f) ∧
    (Monotone f → Function.Injective f → StrictMono f) := by
  refine ⟨?_, ?_, strictOfInjective f⟩
  · intro reflect x y h
    apply lt_of_le_of_ne ((reflect x y).mp h.le)
    intro eq
    have back : f y ≤ f x := eq.ge
    exact h.ne (le_antisymm h.le ((reflect y x).mpr back))
  · intro strict x y h
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (strict lt).le

theorem constant : Monotone (fun _ : ℕ => (0 : ℕ)) ∧
    ¬ StrictMono (fun _ : ℕ => (0 : ℕ)) :=
  ⟨fun _ _ _ => le_rfl, fun h => lt_irrefl 0 (h Nat.zero_lt_one)⟩

def weight (p : ℕ × ℕ) := p.1 + p.2

theorem collapsed : StrictMono weight ∧ weight (1,0) = weight (0,1) ∧
    ¬ (∀ x y, weight x ≤ weight y → x ≤ y) := by
  refine ⟨?_,rfl,?_⟩
  · intro x y h
    have a := h.le.1
    have b := h.le.2
    have c := h.not_ge
    change ¬ (y.1 ≤ x.1 ∧ y.2 ≤ x.2) at c
    unfold weight
    omega
  · intro h
    have bad : (1:ℕ) ≤ 0 := (h (1,0) (0,1) (by decide)).1
    exact Nat.not_succ_le_zero _ bad

theorem inverseReversals (f : P → Q) (g : Q → P) (hf : Antitone f) (hg : Antitone g)
    (left : Function.LeftInverse g f) (right : Function.RightInverse g f) :
    (Function.Bijective f ∧ ∀ x y, x ≤ y ↔ f y ≤ f x) ∧
    (Function.Bijective g ∧ ∀ x y, x ≤ y ↔ g y ≤ g x) := by
  have inv : Function.LeftInverse f g := right
  refine ⟨⟨⟨left.injective, inv.surjective⟩, fun x y => ⟨fun h => hf h, ?_⟩⟩,
    ⟨⟨inv.injective, left.surjective⟩, fun x y => ⟨fun h => hg h, ?_⟩⟩⟩
  · intro h
    simpa only [left x, left y] using hg h
  · intro h
    simpa only [inv x, inv y] using hf h

end Arche.StrictMaps
