import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Arche.Developments.SylowExistenceFullPowerSubgroup.Check07
open MulAction Set
open scoped Classical
abbrev P := Equiv.Perm (Fin 3)
def a : P := Equiv.swap 0 2 * Equiv.swap 0 1
def A : Finset P := {1,a,a*a}
def conj (g : P) := A.image fun x => g*x*g⁻¹

theorem certificate (G X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X]
    {p n m : ℕ} (hp : p.Prime) (hg : Nat.card G = p^n*m) (escapes : ¬ p ∣ Nat.card X) :
    (∀ d (g : ConjAct G) (S : powersetCard G d),
      ((g • S : powersetCard G d) : Finset G).card = d) ∧
    (∃ x : X, ¬ p ∣ Nat.card (orbit G x) ∧ p^n ∣ Nat.card (stabilizer G x)) ∧
    (∀ x : X, p^n ∣ Nat.card (stabilizer G x) → Nat.card (stabilizer G x) ∣ p^n →
      ∃ H : Subgroup G, H = stabilizer G x ∧ Nat.card H = p^n) ∧
    (Finset.univ : Finset P).card = 6 ∧ A.card = 3 ∧
    (Finset.univ.image conj).card = 1 ∧
    (Finset.univ.filter fun g => conj g = A).card = 6 ∧ 3 ∣ 6 ∧ ¬ 6 ∣ 3 := by
  refine ⟨fun _ _ _ => powersetCard.card_eq _,?_,
    fun x lo hi => ⟨_,rfl,Nat.dvd_antisymm hi lo⟩,by decide⟩
  let := Fintype.ofFinite X
  have someOrbit : ∃ S : X, ¬ p ∣ Nat.card (orbit G S) := by
    by_contra! h
    apply escapes
    have e : Nat.card X = ∑ w : orbitRel.Quotient G X, Nat.card (orbit G w.out) :=
      (Nat.card_congr (selfEquivSigmaOrbits G X)).trans Nat.card_sigma
    rw [e]
    exact Finset.dvd_sum fun w _ => h w.out
  obtain ⟨S,hS⟩ := someOrbit
  have lower : p^n ∣ Nat.card (stabilizer G S) := by
    apply ((hp.coprime_iff_not_dvd.mpr hS).pow_left n).dvd_of_dvd_mul_left
    have e := (stabilizer G S).index_mul_card
    rw [index_stabilizer, Set.ncard_def, hg] at e
    change Nat.card (orbit G S) * Nat.card (stabilizer G S) = p^n*m at e
    rw [e]
    exact dvd_mul_right _ _
  exact ⟨S,hS,lower⟩
#print axioms certificate
end Arche.Developments.SylowExistenceFullPowerSubgroup.Check07
