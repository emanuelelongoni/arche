import Mathlib.Computability.NFA
import Mathlib.Data.Nat.Digits.Defs

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.Coins

def value (w : List (Fin 2)) : ℕ := Nat.ofDigits 2 (w.map Fin.val)

def total (a b : Fin 2) (c : Fin 10) := 3 * a.val + 7 * b.val + c.val

def next (a b : Fin 2) (c : Fin 10) : Fin 10 :=
  ⟨total a b c / 2, by unfold total; omega⟩

def machine : NFA (Fin 2) (Fin 10) where
  step c d := {k | ∃ a b, total a b c % 2 = d.val ∧ k = next a b c}
  start := {0}
  accept := {0}

/-- Split off one guessed pair of digits, carrying the higher bits onward. -/
lemma carry (w : List (Fin 2)) (c : Fin 10) :
    0 ∈ machine.evalFrom {c} w ↔ ∃ x y : ℕ, value w = 3*x + 7*y + c.val := by
  induction w generalizing c with
  | nil =>
    change (0 : Fin 10) = c ↔ ∃ x y : ℕ, 0 = 3*x + 7*y + c.val
    constructor
    · rintro rfl
      exact ⟨0,0,rfl⟩
    · rintro ⟨x,y,h⟩
      omega
  | cons d w ih =>
    rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists]
    simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left, ih]
    have eq : value (d::w) = d.val + 2 * value w := by simp [value, Nat.ofDigits_cons]
    rw [eq]
    constructor
    · rintro ⟨k, ⟨a,b,hd,rfl⟩, x,y,h⟩
      refine ⟨a.val + 2*x,b.val + 2*y,?_⟩
      simp only [next,total] at hd h
      omega
    · rintro ⟨x,y,h⟩
      let a : Fin 2 := ⟨x%2,by omega⟩
      let b : Fin 2 := ⟨y%2,by omega⟩
      refine ⟨next a b c, ⟨a,b,?_,rfl⟩, x/2,y/2,?_⟩ <;>
        simp only [a,b,next,total] <;> omega

theorem certificate (w : List (Fin 2)) :
    w ∈ machine.accepts ↔ ∃ x y : ℕ, value w = 3*x + 7*y := by
  rw [NFA.mem_accepts]
  change (∃ k ∈ ({0} : Set (Fin 10)), k ∈ machine.evalFrom {0} w) ↔ _
  simp [carry]

end Arche.Lessons.Astra.ClaimsFiniteMemory1.Coins
