import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check06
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

def mixed (i : ZMod 12) := Sum.map (shift (by decide : 3 ∣ 12) i) (shift (by decide : 4 ∣ 12) i)

theorem certificate :
    (Nat.card G = 125 → Nat.card X = 625 → 0 < Nat.card (fixedPoints G X) →
      5 ≤ Nat.card (fixedPoints G X)) ∧
    (Nat.card G = 7 → Nat.card (fixedPoints G X) = 3 → Nat.card X ≡ 3 [MOD 7]) ∧
    (Nat.card G = 81 → Nat.card X = 100 → 0 < Nat.card (fixedPoints G X)) ∧
    FreeExample 9 12 (fun i (x : Fin 4 × ZMod 3) => (x.1, shift (by decide : 3 ∣ 9) i x.2)) ∧
    FreeExample 12 7 mixed ∧ ¬ 2 ∣ (7:ℕ) ∧ ¬ 3 ∣ (7:ℕ) ∧
    (∀ p n : ℕ, p.Prime → 12 ≠ p^n) ∧
    -- The arithmetic premises that separate reading (a) from the others.
    (125 = 5^3 ∧ 5 ∣ (625:ℕ)) ∧ (81 = 3^4 ∧ ¬ 3 ∣ (100:ℕ)) ∧ (9 = 3^2 ∧ 3 ∣ (12:ℕ)) := by
  refine ⟨?_, ?_, ?_, blocks (by decide) (by decide : 3 ∣ 9) 4, ?_, by decide, by decide, ?_,
    by decide, by decide, by decide⟩
  · intro h hx hf
    have := residue G X (p := 5) (n := 3) (by decide) h
    omega
  · intro h hf
    rw [← hf]
    exact residue G X (p := 7) (n := 1) (by decide) h
  · intro h hx
    have := residue G X (n := 4) Nat.prime_three h
    omega
  · refine ⟨by simp [Nat.card_eq_fintype_card, ZMod.card],
      by simp [Nat.card_eq_fintype_card, ZMod.card], ?_, ?_, ?_⟩
    · rintro (x|x) <;> simp [mixed, shift]
    · rintro i j (x|x) <;> simp [mixed, shift, add_assoc]
    · rintro (x|x) <;> simp [mixed, shift]; decide
  · intro p n hp h
    have a := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p^n by rw [← h]; decide)
    have b := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^n by rw [← h]; decide)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp a
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp b
    omega

#print axioms certificate
end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check06
