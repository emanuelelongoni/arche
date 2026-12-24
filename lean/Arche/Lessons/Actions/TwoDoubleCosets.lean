import Mathlib

namespace Arche.Lessons.Actions.TwoDoubleCosets
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def double {G : Type} [Group G] [DecidableEq G] (H : Finset G) (g : G) :=
  (H ×ˢ H).image (fun p => p.1 * g * p.2)

def meet {G : Type} [Group G] [DecidableEq G] (H : Finset G) (g : G) :=
  H.filter fun a => g⁻¹ * a * g ∈ H

def H : Finset (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1}
def a : Equiv.Perm (Fin 3) := Equiv.swap 0 2

def D : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun p => ({p 0, p 1} : Finset (Fin 4)) = {0,1} ∨
    ({p 0, p 1} : Finset (Fin 4)) = {2,3}
def b : Equiv.Perm (Fin 4) := Equiv.swap 1 2
def V : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}

private theorem exhaust {G : Type} [Fintype G] [Group G] [DecidableEq G]
    (S : Finset G) (g : G) (hd : Disjoint (double S 1) (double S g))
    (hs : (double S 1).card + (double S g).card = Fintype.card G) :
    double S 1 ∪ double S g = Finset.univ :=
  Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hd, hs])

theorem three :
    double H 1 = H ∧ a ∉ H ∧ meet H a = {1} ∧ (double H 1).card = 2 ∧
    (double H a).card = H.card ^ 2 / (meet H a).card ∧ (double H a).card = 4 ∧
    Disjoint (double H 1) (double H a) ∧ double H 1 ∪ double H a = Finset.univ := by
  have hd : Disjoint (double H 1) (double H a) := by decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, hd,
    exhaust H a hd (by rw [Fintype.card_perm, Fintype.card_fin]; decide)⟩

theorem four :
    double D 1 = D ∧ b ∉ D ∧ meet D b = V ∧ V.card = 4 ∧ (double D 1).card = 8 ∧
    (double D b).card = D.card ^ 2 / (meet D b).card ∧ (double D b).card = 16 ∧
    Disjoint (double D 1) (double D b) ∧ double D 1 ∪ double D b = Finset.univ := by
  have hd : Disjoint (double D 1) (double D b) := by decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, hd,
    exhaust D b hd (by rw [Fintype.card_perm, Fintype.card_fin]; decide)⟩

end Arche.Lessons.Actions.TwoDoubleCosets
