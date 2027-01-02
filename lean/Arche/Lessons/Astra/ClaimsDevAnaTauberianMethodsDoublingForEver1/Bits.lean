import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaTauberianMethodsDoublingForEver1.Bits

/-- Incoming carry at position i. Position zero is the units digit. -/
def carry (b : Fin 8 → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => if h : i < 8 then carry b i && b ⟨i, h⟩ else false

/-- Only positions zero through seven are retained. -/
def increment (b : Fin 8 → Bool) (i : Fin 8) := b i ^^ carry b i.val

def digit (x : Bool) : ℤ := if x then 1 else 0

def read (b : Fin 8 → Bool) : ℤ :=
  digit (b 0) + 2 * digit (b 1) + 4 * digit (b 2) + 8 * digit (b 3) +
  16 * digit (b 4) + 32 * digit (b 5) + 64 * digit (b 6) - 128 * digit (b 7)

private lemma column (b : Fin 8 → Bool) (i : Fin 8) :
    digit (increment b i) + 2 * digit (carry b (i.val + 1)) =
      digit (b i) + digit (carry b i.val) := by
  rw [carry, dite_eq_left i.isLt, Fin.eta]
  unfold increment
  cases b i <;> cases carry b i.val <;> decide

theorem certificate (b : Fin 8 → Bool) :
    read (increment b) = read b + 1 ∨ (read b = 127 ∧ read (increment b) = -128) := by
  have eq : read (increment b) =
      read b + 1 - 256 * (digit (carry b 7) - digit (carry b 8)) := by
    unfold read
    have h : digit (carry b 0) = 1 := rfl
    linear_combination (norm := (norm_num; ring)) column b 0 + 2 * column b 1 + 4 * column b 2 +
      8 * column b 3 + 16 * column b 4 + 32 * column b 5 + 64 * column b 6 -
      128 * column b 7 + h
  by_cases h : carry b 7 = true ∧ b 7 = false
  · have h8 : carry b 8 = false := by change (carry b 7 && b 7) = false; simp [h.2]
    have h7 := h.1
    have top := h.2
    norm_num [carry] at h7
    obtain ⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := h7
    have hr : read b = 127 := by norm_num [read, digit, e0, e1, e2, e3, e4, e5, e6, top]
    exact Or.inr ⟨hr, by rw [eq, hr, h.1, h8]; decide⟩
  · have he : carry b 8 = carry b 7 := by
      change (carry b 7 && b 7) = carry b 7
      revert h
      cases carry b 7 <;> cases b 7 <;> decide
    exact Or.inl (by simpa [he] using eq)

end Arche.Lessons.Astra.ClaimsDevAnaTauberianMethodsDoublingForEver1.Bits
