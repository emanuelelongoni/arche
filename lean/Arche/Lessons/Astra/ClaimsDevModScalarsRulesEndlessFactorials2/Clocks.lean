import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials2.Clocks
open MeasureTheory Set Real Filter Topology
noncomputable section

abbrev Family := ∀ M : Type, [AddCommGroup M] → [Finite M] → M → M

def NaturalFamily (t : Family) := ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N]
  [Finite M] [Finite N] (f : M →+ N) (m : M), f (t M m) = t N (f m)

lemma reduce (t : Family) (h : NaturalFamily t) {a b : ℕ} [NeZero a] [NeZero b]
    (d : b ∣ a) :
    t (ZMod b) 1 = ZMod.castHom d (ZMod b) (t (ZMod a) 1) := by
  let f := ZMod.castHom d (ZMod b)
  have e : t (ZMod b) (f 1) = f (t (ZMod a) 1) := (h f.toAddMonoidHom 1).symm
  rw [map_one] at e
  exact e

theorem forced (t : Family) (h : NaturalFamily t) (v : t (ZMod 60) 1 = 47) :
    t (ZMod 10) 1 = 7 ∧ t (ZMod 6) 1 = 5 ∧ t (ZMod 12) 1 = 11 ∧ t (ZMod 3) 1 = 2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [reduce t h (a := 60) (by decide), v] <;> decide

theorem two :
    (∀ t : Family, NaturalFamily t → t (ZMod 4) 1 = 3 → t (ZMod 6) 1 = 5 →
      t (ZMod 12) 1 = 11) ∧
    (∃ t : Family, NaturalFamily t ∧ t (ZMod 4) 1 = 3 ∧ t (ZMod 6) 1 = 5) := by
  constructor
  · intro t h h4 h6
    rw [reduce t h (a := 12) (by decide)] at h4 h6
    generalize t (ZMod 12) 1 = x at *
    fin_cases x <;> first | exact absurd h4 (by decide) | exact absurd h6 (by decide) | rfl
  · refine ⟨fun _ _ _ m => -m, ?_, by decide, by decide⟩
    intro M N _ _ _ _ f m
    exact map_neg f m

end
end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials2.Clocks
