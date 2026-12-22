import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases

namespace Arche.Developments.ActionsCauchyRotatingTuples.Check08

abbrev C (n : ℕ) := Multiplicative (Fin n)
abbrev V := C 2 × C 2
abbrev T := V × V × V × V

def good (t : T) : Prop := t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = 1
instance (t : T) : Decidable (good t) := by unfold good; infer_instance

def X := Finset.univ.filter good
def r (t : T) : T := (t.2.1, t.2.2.1, t.2.2.2, t.1)

def act (k : Fin 4) (t : T) := (r^[k.val]) t

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000 in
theorem certificate :
    (X.card = 64 ∧ 4 ∣ X.card) ∧
    (∀ t : T, good t → good (r t)) ∧ (∀ t : T, r^[4] t = t) ∧
    (∀ t : T, act 0 t = t ∧ act 1 t = r t) ∧
    (∀ i j : Fin 4, ∀ t : T, act (i + j) t = act i (act j t)) ∧
    (∀ t : T, (good t ∧ ∀ k : Fin 4, act k t = t) ↔
      t = (t.1, t.1, t.1, t.1) ∧ t.1 ^ 4 = 1) ∧
    ((X.filter fun t => ∀ k : Fin 4, act k t = t).card = 4 ∧ 0 < (4 : ℕ) ∧ 4 ∣ 4) ∧
    ¬∃ x : V, orderOf x = 4 := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
    ?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro i j t
    fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨x, hx⟩
    have h := orderOf_dvd_of_pow_eq_one ((by decide : ∀ y : V, y ^ 2 = 1) x)
    rw [hx] at h
    exact absurd h (by decide)

#print axioms certificate

end Arche.Developments.ActionsCauchyRotatingTuples.Check08
