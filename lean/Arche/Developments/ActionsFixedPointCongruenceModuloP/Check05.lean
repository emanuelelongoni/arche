import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check05
open MulAction

-- Translation in each block. The generator advances one place cyclically.
def FreeExample (n : ℕ) {Y : Type} (size : ℕ) (f : ZMod n → Y → Y) : Prop :=
  Nat.card (ZMod n) = n ∧ Nat.card Y = size ∧
  (∀ x, f 0 x = x) ∧ (∀ i j x, f (i+j) x = f i (f j x)) ∧ ∀ x, f 1 x ≠ x

def shift {n p : ℕ} (h : p ∣ n) (i : ZMod n) (x : ZMod p) :=
  ZMod.castHom h (ZMod p) i + x

theorem blocks {n p : ℕ} [NeZero n] [NeZero p] (hne : (1 : ZMod p) ≠ 0)
    (h : p ∣ n) (k : ℕ) :
    FreeExample n (k*p) (fun i (x : Fin k × ZMod p) => (x.1, shift h i x.2)) := by
  refine ⟨by simp [Nat.card_eq_fintype_card, ZMod.card],
    by simp [Nat.card_eq_fintype_card, ZMod.card], ?_, ?_, ?_⟩
  · simp [shift]
  · simp [shift, -ZMod.castHom_apply, add_assoc]
  · simp [shift, -ZMod.castHom_apply, hne]

variable (G X : Type*) [Group G] [MulAction G X] [Finite X]

theorem residue {p n : ℕ} (hp : p.Prime) (hg : Nat.card G = p^n) :
    Nat.card X % p = Nat.card (fixedPoints G X) % p := by
  let : Fact p.Prime := ⟨hp⟩
  exact (IsPGroup.of_card hg).card_modEq_card_fixedPoints X

theorem certificate :
    (Nat.card G = 32 → Nat.card X = 45 → 1 ≤ Nat.card (fixedPoints G X)) ∧
    FreeExample 27 12 (fun i (x : Fin 4 × ZMod 3) => (x.1, shift (by decide : 3 ∣ 27) i x.2)) ∧
    (Nat.card G = 25 → Nat.card X = 37 → 2 ≤ Nat.card (fixedPoints G X)) ∧
    FreeExample 49 14 (fun i (x : Fin 2 × ZMod 7) => (x.1, shift (by decide : 7 ∣ 49) i x.2)) ∧
    (Nat.card G = 7 → Nat.card X = 6 → ∀ x : X, x ∈ fixedPoints G X) := by
  refine ⟨?_, blocks (by decide) (by decide : 3 ∣ 27) 4, ?_, blocks (by decide) (by decide : 7 ∣ 49) 2, ?_⟩
  · intro h hx
    have := residue G X (n := 5) Nat.prime_two h
    omega
  · intro h hx
    have := residue G X (p := 5) (n := 2) (by decide) h
    omega
  · intro h hx x
    have := residue G X (p := 7) (n := 1) (by decide) h
    have bound := Set.ncard_le_card (fixedPoints G X)
    change Nat.card (fixedPoints G X) ≤ Nat.card X at bound
    have all : fixedPoints G X = Set.univ := (Set.eq_univ_iff_ncard _).mpr
      (show Nat.card (fixedPoints G X) = Nat.card X by omega)
    rw [all]
    trivial

#print axioms certificate
end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check05
