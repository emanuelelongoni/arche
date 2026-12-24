import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check04
open MulAction

abbrev S := Equiv.Perm (Fin 3)

theorem triangle : Nat.card S = 6 ∧ Nat.card (fixedPoints S (Fin 3)) = 0 := by
  constructor
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  · have empty : fixedPoints S (Fin 3) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨y, hy⟩ := exists_ne x
      have h : Equiv.swap x y x = x := hx (Equiv.swap x y)
      exact hy (by simpa using h)
    simp [empty]

-- Generator 1 exchanges the two labels.
def flip (k : Fin 4) (x : Fin 2) : Fin 2 := x + ⟨k.val % 2, by omega⟩

def swaps : Prop := (∀ x, flip 0 x = x) ∧ (∀ i j x, flip (i+j) x = flip i (flip j x)) ∧
  (∀ x, flip 1 x ≠ x) ∧ (Finset.univ.filter fun x => ∀ k, flip k x = x).card = 0 ∧
  (Finset.univ.image fun k => flip k 0).card = 2

instance : Decidable swaps := by unfold swaps; infer_instance

theorem certificate (G X : Type*) [Group G] [MulAction G X] [Finite X]
    {p n : ℕ} (hp : p.Prime) (hg : Nat.card G = p^n) :
    (Nat.card (fixedPoints G X) ≡ Nat.card X [MOD p] ∧
      ∀ x : X, ∃ t ≤ n, Nat.card (orbit G x) = p^t) ∧
    (Nat.card S = 6 ∧ Nat.card (fixedPoints S (Fin 3)) = 0) ∧
    (2 ∣ (6:ℕ) ∧ ¬ 2 ∣ (3:ℕ) ∧ (∀ x : Fin 3, 1 + x ≠ x) ∧ ¬ 0 ≡ 3 [MOD 2]) ∧
    (swaps ∧ Fintype.card (Fin 4) = 2^2 ∧ ¬ 0 ≡ 2 [MOD 4] ∧
      2 ≠ (1:ℕ) ∧ 2 ≠ (2:ℕ)^2 ∧
      (Finset.univ.image fun k : Fin 4 => k + 0).card = 4 ∧ 4 ≠ (1:ℕ) ∧ 4 ≠ (2:ℕ)) := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨⟨((IsPGroup.of_card hg).card_modEq_card_fixedPoints X).symm, ?_⟩,
    triangle, by decide +kernel, by decide +kernel⟩
  intro x
  apply (Nat.dvd_prime_pow hp).mp
  rw [← hg, Nat.card_congr (orbitEquivQuotientStabilizer G x)]
  exact (stabilizer G x).index_dvd_card

#print axioms certificate
end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check04
