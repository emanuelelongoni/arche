import Arche.Lessons.Next.N1Factoring.Count
import Mathlib.FieldTheory.Finiteness

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations2.Solutions

open Polynomial Arche.Lessons.Next.N1Factoring.Count

def Row (p : ℕ) [Fact p.Prime] (solutions answer : ℕ) : Prop :=
  ∀ f : (ZMod p)[X], 1 ≤ f.natDegree → NoSquare f →
    Nat.card {a : AdjoinRoot f // a^p = a} = solutions → (factors f).ncard = answer

lemma row (p : ℕ) [hp : Fact p.Prime] (s r : ℕ) (e : s = p^r) : Row p s r := by
  intro f hd hs h
  have hn : f ≠ 0 := by rintro rfl; simp at hd
  have : Module.Finite (ZMod p) (AdjoinRoot f) := (AdjoinRoot.powerBasis hn).finite
  have eq : {a : AdjoinRoot f | a^p = a} = (fixed f : Set (AdjoinRoot f)) := by
    ext a
    simp [mem_fixed, ZMod.card]
  apply Nat.pow_right_injective hp.out.two_le
  have card : Nat.card (fixed f) = p ^ (factors f).ncard := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),finrank_fixed hn hs,
      Nat.card_eq_fintype_card,ZMod.card]
  change p ^ (factors f).ncard = p ^ r
  rw [← card,← e,← h]
  change Nat.card (↥(fixed f : Set (AdjoinRoot f))) = Nat.card (↥{a : AdjoinRoot f | a^p = a})
  rw [eq]

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem rows : Row 2 8 3 ∧ Row 5 5 1 ∧ Row 3 9 2 ∧ Row 2 16 4 :=
  ⟨row _ _ _ rfl,row _ _ _ rfl,row _ _ _ rfl,row _ _ _ rfl⟩

theorem eight (F : Type*) [Field F] [Fintype F] (h : Fintype.card F = 8) :
    (∀ a : F, a^8 = a) ∧ (∀ a : F, a^2 = a ↔ a = 0 ∨ a = 1) ∧
    {a : F | a^2 = a}.ncard = 2 ∧ {a : F | a^2 ≠ a}.ncard = 6 := by
  have roots (a : F) : a^2 = a ↔ a = 0 ∨ a = 1 := by
    rw [← sub_eq_zero, pow_two, ← mul_sub_one, mul_eq_zero, sub_eq_zero]
  have two : {a : F | a^2 = a}.ncard = 2 := by
    rw [show {a : F | a^2 = a} = {0,1} by ext a; simp [roots]]
    exact Set.ncard_pair zero_ne_one
  refine ⟨fun a => by rw [← h,FiniteField.pow_card],roots,two,?_⟩
  have hc := Set.ncard_add_ncard_compl {a : F | a^2 = a}
  rw [two,Nat.card_eq_fintype_card,h] at hc
  change ({a : F | a^2 = a}ᶜ : Set F).ncard = 6
  omega

end Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations2.Solutions
