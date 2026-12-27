import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles1.Seven
local notation "R" => ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev Motion := Bool × R

def act (g : Motion) (x : R) : R := if g.1 then g.2 - x else g.2 + x

def sends (g : Motion) (a b x y : R) : Prop :=
  (act g a = x ∧ act g b = y) ∨ (act g a = y ∧ act g b = x)

def distance (i : Fin 3) : R := ![1,2,3] i

def other (i : Fin 3) : R := ![2,3,4] i

private lemma pair (a b x y : R) :
    (∃ g, sends g a b x y) ↔ b - a = y - x ∨ b - a = -(y - x) := by
  constructor
  · rintro ⟨⟨t,k⟩,h⟩
    cases t <;> simp [sends,act] at h
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · left; abel
      · right; abel
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · right; abel
      · left; abel
  · rintro (h|h)
    · refine ⟨(false,x-a),Or.inl ⟨sub_add_cancel _ _,?_⟩⟩
      change x-a+b = y
      linear_combination h
    · refine ⟨(true,x+a),Or.inl ⟨add_sub_cancel_right _ _,?_⟩⟩
      change x+a-b = y
      linear_combination -h

private lemma stabilizer {a b : R} (h : a ≠ b) (g : Motion) :
    sends g a b a b ↔ g = (false,0) ∨ g = (true,a+b) := by
  obtain ⟨t,k⟩ := g
  cases t <;> simp [sends,act]
  · intro hk
    have : 2 * (a - b) = 0 := by linear_combination hk.1 - hk.2
    exact (h (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by decide)))).elim
  · constructor
    · rintro (hk|hk)
      · have : 2 * (a - b) = 0 := by linear_combination hk.2 - hk.1
        exact (h (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by decide)))).elim
      · linear_combination hk.1
    · rintro rfl
      right; constructor <;> abel

private lemma first : ∀ z : R, z ≠ 0 →
    ∃! i : Fin 3, z = distance i ∨ z = -distance i := by
  unfold ExistsUnique
  decide

private lemma second : ∀ z : R, z ≠ 0 → z ≠ 1 →
    ∃! i : Fin 3, z = other i ∨ z = 1 - other i := by
  unfold ExistsUnique
  decide

