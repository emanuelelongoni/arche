import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sum
namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check06
open MulAction
open scoped Classical
abbrev A := ZMod 4
abbrev B := ZMod 6
abbrev C := A × B
abbrev Y := A ⊕ B

def act (g : C) : Y → Y := Sum.map (g.1 + ·) (g.2 + ·)
def fixes (x : Y) := (Finset.univ.filter fun g => act g x = x).card

theorem certificate (G X : Type*) [Group G] [MulAction G X] [Finite G] [Finite X]
    (hg : Nat.card G = 24) (hx : Nat.card X = 10) :
    (∃ x : X, ¬ 3 ∣ Nat.card (orbit G x) ∧ 3 ∣ Nat.card (stabilizer G x)) ∧
    Fintype.card C = 24 ∧ Fintype.card Y = 10 ∧
    (∀ x, act 0 x = x) ∧ (∀ g h x, act (g+h) x = act g (act h x)) ∧
    (∀ x, ¬ 8 ∣ fixes x) ∧ (∃ x, ¬ 3 ∣ fixes x) ∧ (∀ x, ∃ g, act g x ≠ x) := by
  let := Fintype.ofFinite X
  have someOrbit : ∃ x : X, ¬ 3 ∣ Nat.card (orbit G x) := by
    by_contra! h
    have e : Nat.card X = ∑ w : orbitRel.Quotient G X, Nat.card (orbit G w.out) :=
      (Nat.card_congr (selfEquivSigmaOrbits G X)).trans Nat.card_sigma
    have bad : 3 ∣ Nat.card X := by
      rw [e]
      exact Finset.dvd_sum fun w _ => h w.out
    rw [hx] at bad
    exact (by decide : ¬ 3 ∣ 10) bad
  obtain ⟨x,h⟩ := someOrbit
  have e := (stabilizer G x).index_mul_card
  rw [index_stabilizer, Set.ncard_def, hg] at e
  refine ⟨⟨x,h,((Nat.prime_three.dvd_mul.mp (e.symm ▸ (by decide : 3 ∣ 24))).resolve_left h)⟩,
    by decide,by decide,?_,?_,by decide⟩
  · intro y
    cases y <;> simp [act]
  · intro g t y
    cases y <;> simp [act,add_assoc]
#print axioms certificate
end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check06
