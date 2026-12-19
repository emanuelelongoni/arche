import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-! The two parties of the Diffie–Hellman key agreement compute the same key. Nothing here concerns
secrecy. -/

set_option autoImplicit false

namespace Arche.Lessons.Foundations.DiffieHellman

universe u

/-- grp.foundations.diffie-hellman-keys-agree.proof-multiply-the-exponents -/
theorem keys_agree {G : Type u} [Group G] (g : G) (a b : ℤ) :
    (g ^ b) ^ a = g ^ (a * b) ∧ g ^ (a * b) = (g ^ a) ^ b := by
  have alice : (g ^ b) ^ a = g ^ (b * a) := (zpow_mul g b a).symm
  have bob : (g ^ a) ^ b = g ^ (a * b) := (zpow_mul g a b).symm
  have same : b * a = a * b := mul_comm b a
  exact ⟨alice.trans (congrArg (g ^ ·) same), bob.symm⟩

/-- The case of the key agreement: `A` and `B` are units modulo a prime. The proposition holds for
every unit `g`, so in particular for a generator. -/
theorem keys_agree_units (p : ℕ) [Fact p.Prime] (g A B : (ZMod p)ˣ) (a b : ℤ)
    (hA : A = g ^ a) (hB : B = g ^ b) : B ^ a = g ^ (a * b) ∧ g ^ (a * b) = A ^ b := by
  subst hA hB
  exact keys_agree g a b

/-- grp.foundations.eg-diffie-hellman-mod-29: the number 2 as a unit modulo 29. -/
def two : (ZMod 29)ˣ := ⟨2, 15, by decide, by decide⟩

/-- grp.foundations.eg-diffie-hellman-mod-29: 2 generates the units modulo 29, by the test at the
prime divisors 2 and 7 of 28. -/
theorem two_generates : orderOf two = 28 ∧ ∀ x : (ZMod 29)ˣ, x ∈ Subgroup.zpowers two := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have card : Nat.card (ZMod 29)ˣ = 28 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have order : orderOf two = 28 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (x := two) (n := 28) (by decide) fun q hq hd => ?_
    have : q = 2 ∨ q = 7 := by
      have : q ∣ 2 ^ 2 * 7 := hd
      rcases (Nat.Prime.dvd_mul hq).mp this with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    rcases this with rfl | rfl <;> decide
  have whole : Subgroup.zpowers two = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, order, card]
  exact ⟨order, fun x => whole ▸ Subgroup.mem_top x⟩

/-- grp.foundations.eg-diffie-hellman-mod-29: the numbers of the example, in the integers modulo 29. -/
theorem numbers :
    ((2 : ZMod 29) ^ 14 = 28 ∧ (2 : ZMod 29) ^ 4 = 16) ∧
    ((2 : ZMod 29) ^ 9 = 19 ∧ (2 : ZMod 29) ^ 10 = 9 ∧ (2 : ZMod 29) ^ 20 = 23) ∧
    ((23 : ZMod 29) ^ 2 = 7 ∧ (23 : ZMod 29) ^ 4 = 20 ∧ (23 : ZMod 29) ^ 8 = 23 ∧
      (23 : ZMod 29) ^ 9 = 7) ∧
    ((19 : ZMod 29) ^ 2 = 13 ∧ (19 : ZMod 29) ^ 4 = 24 ∧ (19 : ZMod 29) ^ 8 = 25 ∧
      (19 : ZMod 29) ^ 16 = 16 ∧ (19 : ZMod 29) ^ 20 = 7) ∧
    ((2 : ZMod 29) ^ (9 * 20) = 7 ∧ (2 : ZMod 29) ^ 28 = 1 ∧ (2 : ZMod 29) ^ 12 = 7) ∧
    (List.map (fun k => (2 : ZMod 29) ^ k) [1, 2, 3, 4, 5, 6, 7, 8, 9] =
      [2, 4, 8, 16, 3, 6, 12, 24, 19]) := by
  decide

end Arche.Lessons.Foundations.DiffieHellman
