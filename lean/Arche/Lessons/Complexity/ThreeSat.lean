import Mathlib

namespace Arche.Lessons.Complexity.ThreeSat

-- Evaluate original literals first. Each clause gets its own vector of fresh bits.
def chain : List Prop → List Prop → Prop
  | a::b::c::d::xs, y::ys => (a ∨ b ∨ y) ∧ chain ((¬y) :: c :: d :: xs) ys
  | _::_::_::_::_, [] => False
  | xs, ys => ys = [] ∧ True ∈ xs

def size : List Prop → ℕ
  | _::_::c::d::xs => 1 + size (True :: c :: d :: xs)
  | _ => 1

theorem count (xs : List Prop) : size xs = 1 + (xs.length - 3) := by
  induction xs using size.induct with
  | case1 a b c d xs ih => rw [size, ih]; simp; omega
  | case2 xs h =>
    match xs with
    | [] | [_] | [_,_] | [_,_,_] => simp [size]
    | _::_::_::_::_ => exact False.elim (h _ _ _ _ _ rfl)

theorem cut (xs : List Prop) :
    True ∈ xs ↔ ∃ ys, chain xs ys ∧ ys.length = xs.length - 3 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    subst n
    match xs with
    | a::b::c::d::zs =>
      constructor
      · intro h
        simp only [List.mem_cons] at h
        by_cases hab : True = a ∨ True = b
        · obtain ⟨ys, hy, hl⟩ := (ih ((c::d::zs).length+1) (by simp) ((¬False) :: c :: d :: zs) rfl).mp (by simp)
          exact ⟨False::ys, by rw [chain]; exact ⟨by simp at hab; tauto, hy⟩,
            by simp at hl ⊢; omega⟩
        · obtain ⟨ys, hy, hl⟩ := (ih ((c::d::zs).length+1) (by simp) ((¬True) :: c :: d :: zs) rfl).mp
            (by simp only [List.mem_cons]; tauto)
          exact ⟨True::ys, by rw [chain]; exact ⟨by simp, hy⟩, by simp at hl ⊢; omega⟩
      · rintro ⟨_ | ⟨y, ys⟩, h, hl⟩
        · simp [chain] at h
        rw [chain] at h
        have ht := (ih ((c::d::zs).length+1) (by simp) ((¬y) :: c :: d :: zs) rfl).mpr
          ⟨ys, h.2, by simp at hl ⊢; omega⟩
        simp at ht ⊢
        tauto
    | [] | [_] | [_,_] | [_,_,_] => simp [chain]

/-- logic.complexity.three-sat.proof. Independent chains for all clauses. -/
theorem reduction {V : Type} (F : List (List ((V → Bool) → Prop))) :
    (∃ v, ∀ i : Fin F.length, True ∈ (F.get i).map (· v)) ↔
    ∃ v, ∃ y : Fin F.length → List Prop, ∀ i,
      chain ((F.get i).map (· v)) (y i) ∧ (y i).length = (F.get i).length - 3 := by
  simp_rw [cut, List.length_map, Classical.skolem]

end Arche.Lessons.Complexity.ThreeSat
