import Mathlib.Data.Set.Card
import Arche.Lessons.First.W8Digits.Ten
import Arche.Lessons.First.W8Digits.Units

/-!
Certificate for the claim `m8` of `dev.nt.digits.expansion.digits-to-the-left`, stated in the problem
"Which numbers are their own squares?".
-/

set_option autoImplicit false

namespace Arche.Developments.DigitsToTheLeft.Claim8

open Arche.Lessons.First.W8Digits Arche.Lessons.First.W8Digits.System

/-- In a prime base a number is its own square exactly if it is `0` or `1`. -/
theorem prime_base {p : ℕ} [Fact p.Prime] (x : Adic p) : x ^ 2 = x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have e : x * (x - 1) = 0 := by linear_combination h
    exact ((Units.units p).2.2 x (x - 1) e).imp_right sub_eq_zero.mp
  · rintro (rfl | rfl) <;> simp

theorem zero_ne_one {p : ℕ} [Fact p.Prime] : (0 : Adic p) ≠ 1 := fun h => by
  have := integers (g := p) (a₁ := 0) (a₂ := 1) (by simpa using h)
  norm_num at this

/-- The claim `m8`. -/
theorem certificate :
    -- there is an e with e = 1 modulo 2 ^ n and e = 0 modulo 5 ^ n for all n; for this e the
    -- solutions of x ^ 2 = x are 0, 1, e and 1 - e
    (∃ e : Adic 10, ∀ n, rem e n ≡ 1 [ZMOD 2 ^ n] ∧ rem e n ≡ 0 [ZMOD 5 ^ n]) ∧
    (∀ e : Adic 10, (∀ n, rem e n ≡ 1 [ZMOD 2 ^ n] ∧ rem e n ≡ 0 [ZMOD 5 ^ n]) →
      {x : Adic 10 | x ^ 2 = x} = {0, 1, e, 1 - e}) ∧
    -- these are exactly four
    {x : Adic 10 | x ^ 2 = x}.ncard = 4 ∧
    -- for a prime p there are exactly two solutions, 0 and 1
    (∀ (p : ℕ) [Fact p.Prime], {x : Adic p | x ^ 2 = x} = {0, 1} ∧
      {x : Adic p | x ^ 2 = x}.ncard = 2) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ne2 := zero_ne_one (p := 2)
  have ne5 := zero_ne_one (p := 5)
  have pe : ∀ e : Adic 10, (∀ n, rem e n ≡ 1 [ZMOD 2 ^ n] ∧ rem e n ≡ 0 [ZMOD 5 ^ n]) →
      Ten.pair e = (1, 0) ∧ Ten.pair (1 - e) = (0, 1) := fun e he => by
    have h : Ten.pair e = (1, 0) :=
      Ten.pair_e fun n => ⟨⟨rem_nonneg e n, by exact_mod_cast rem_lt e n⟩, he n⟩
    refine ⟨h, ?_⟩
    rw [map_sub, map_one, h]
    ext <;> simp
  have main : ∀ e : Adic 10, (∀ n, rem e n ≡ 1 [ZMOD 2 ^ n] ∧ rem e n ≡ 0 [ZMOD 5 ^ n]) →
      {x : Adic 10 | x ^ 2 = x} = {0, 1, e, 1 - e} := fun e he => by
    obtain ⟨h1, h2⟩ := pe e he
    ext x
    have inj := Ten.pair_bijective.1
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← inj.eq_iff, ← inj.eq_iff (b := 0), ← inj.eq_iff (b := 1), ← inj.eq_iff (b := e),
      ← inj.eq_iff (b := 1 - e), h1, h2, map_pow, map_zero, map_one]
    obtain ⟨y, z⟩ := Ten.pair x
    simp only [Prod.ext_iff, Prod.pow_fst, Prod.pow_snd, Prod.fst_zero, Prod.snd_zero,
      Prod.fst_one, Prod.snd_one, prime_base]
    tauto
  obtain ⟨e, he⟩ := Ten.exists_e
  refine ⟨⟨e, fun n => (he n).2⟩, main, ?_, fun p _ => ?_⟩
  · obtain ⟨h1, h2⟩ := pe e fun n => (he n).2
    have ne : ∀ {x y : Adic 10}, Ten.pair x ≠ Ten.pair y → x ≠ y := fun h e => h (e ▸ rfl)
    rw [main e fun n => (he n).2, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair]
    · refine ne ?_
      rw [h1, h2]
      simp [ne2.symm]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨ne ?_, ne ?_⟩
      · rw [h1, map_one]
        exact fun h => ne5 (congrArg Prod.snd h).symm
      · rw [h2, map_one]
        exact fun h => ne2 (congrArg Prod.fst h).symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨ne ?_, ne ?_, ne ?_⟩
      · rw [map_zero, map_one]
        exact fun h => ne2 (congrArg Prod.fst h)
      · rw [h1, map_zero]
        exact fun h => ne2 (congrArg Prod.fst h)
      · rw [h2, map_zero]
        exact fun h => ne5 (congrArg Prod.snd h)
  · have e : {x : Adic p | x ^ 2 = x} = {0, 1} := Set.ext prime_base
    exact ⟨e, by rw [e, Set.ncard_pair zero_ne_one]⟩

end Arche.Developments.DigitsToTheLeft.Claim8
