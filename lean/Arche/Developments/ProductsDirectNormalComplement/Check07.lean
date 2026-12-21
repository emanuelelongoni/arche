import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsDirectNormalComplement.Check07

abbrev S := Equiv.Perm (Fin 3)
abbrev t : S := Equiv.swap 0 1
abbrev c : S := finRotate 3
def H : Finset S := {1, t}
def A : Finset S := {1, c, c⁻¹}

abbrev V := ZMod 2 × ZMod 2
def ret {G : Type} [Add G] [Zero G] (a : G) (f : G → G) :=
  (∀ x y, f (x+y) = f x + f y) ∧ f 0 = 0 ∧ f a = a ∧ ∀ x, f x = 0 ∨ f x = a

def p (x : V) : V := (x.1,0)
def q (x : V) : V := (x.1+x.2,0)

theorem certificate :
    (p ≠ q ∧ ∀ f : V → V, ret (1,0) f ↔ f = p ∨ f = q) ∧
    (∀ f : ZMod 4 → ZMod 4, ¬ret 2 f) ∧
    (∀ f : ZMod 6 → ZMod 6, ret 3 f ↔ f = fun x => 3*x) ∧
    (∀ f : S → S, (∀ x y, f (x*y) = f x * f y) →
      (∀ x, f x ∈ A) → ¬(∀ x ∈ A, f x = x)) := by
  refine ⟨⟨fun h => (by decide : p (0,1) ≠ q (0,1)) (congrFun h _), ?_⟩, ?_, ?_, ?_⟩
  · intro f
    constructor
    · rintro ⟨m,z,a,r⟩
      have ab := m (1,0) (0,1)
      rw [a] at ab
      have casesV : ∀ x : V, x = 0 ∨ x = (1,0) ∨ x = (0,1) ∨ x = (1,0)+(0,1) := by decide
      rcases r (0,1) with b|b
      · left; funext x; rcases casesV x with h|h|h|h <;> rw [h] <;> first | exact z | exact a | exact b | exact ab.trans (by rw [b]; decide)
      · right; funext x; rcases casesV x with h|h|h|h <;> rw [h] <;> first | exact z | exact a | exact b | exact ab.trans (by rw [b]; decide)
    · rintro (rfl|rfl) <;> unfold ret <;> decide
  · rintro f ⟨m,_,a,r⟩
    rw [show (2 : ZMod 4) = 1+1 by decide, m] at a
    rcases r 1 with h|h <;> rw [h] at a <;> revert a <;> decide
  · intro f
    constructor
    · rintro ⟨m,z,a,r⟩
      have two : f 2 = 0 := by
        rw [show (2 : ZMod 6) = 1+1 by decide, m]
        rcases r 1 with h|h <;> rw [h] <;> decide
      have four : f 4 = 0 := (m 2 2).trans (by rw [two]; decide)
      have casesC : ∀ x : ZMod 6, x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 3 ∨ x = 3+2 ∨ x = 3+4 := by decide
      funext x
      rcases casesC x with h|h|h|h|h|h <;> rw [h] <;>
        simp only [m,z,two,four,a] <;> decide
    · rintro rfl; unfold ret; decide
  · intro f m r fixes
    have kill (x : S) (hx : x*x = 1) : f x = 1 := by
      have sq := m x x
      rw [hx, fixes 1 (by decide)] at sq
      exact (by decide : ∀ y ∈ A, (1 : S) = y*y → y = 1) _ (r x) sq
    have eq := m t (Equiv.swap 1 2)
    rw [show t * Equiv.swap 1 2 = c by decide, fixes c (by decide),
        kill t (by decide), kill _ (by decide)] at eq
    exact (by decide : c ≠ 1*1) eq

#print axioms certificate
end Arche.Developments.ProductsDirectNormalComplement.Check07
