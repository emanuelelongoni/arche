import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Function
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SameNumber.Claim2

/-!
Certificate for the claim `m2` of `dev.comb.tally.rules.same-number`, stated in the section "One half
gives the other". `n % k` is the remainder of `n` on division by `k`. The proof follows the reading:
injective by divisibility, and then surjective because there are as many pairs as numbers.
-/

/-- The two remainders of a number, on division by `4` and by `9`. -/
def remainders (n : ℕ) : ℕ × ℕ := (n % 4, n % 9)

/-- The pairs `(r, s)` with `r < 4` and `s < 9`. -/
def pairs : Finset (ℕ × ℕ) := Finset.range 4 ×ˢ Finset.range 9

/-- Equal remainders by `4` and by `9` make the difference divisible by `36`. -/
theorem dvd_sub (m n : ℕ) (h4 : m % 4 = n % 4) (h9 : m % 9 = n % 9) :
    (36 : ℤ) ∣ (m : ℤ) - n := by
  have a : (4 : ℤ) ∣ (m : ℤ) - n := by omega
  have b : (9 : ℤ) ∣ (m : ℤ) - n := by omega
  have c : IsCoprime (4 : ℤ) 9 := ⟨-2, 1, by norm_num⟩
  simpa using c.mul_dvd a b

/-- The claim `m2`. -/
theorem certificate :
    -- equal remainders by 4 and by 9: the difference is divisible by 36
    (∀ m n : ℕ, m % 4 = n % 4 → m % 9 = n % 9 → (36 : ℤ) ∣ (m : ℤ) - n) ∧
    -- so the map to the two remainders is injective on the numbers from 0 to 35
    Set.InjOn remainders {n | n ≤ 35} ∧
    -- there are 36 pairs, and the map is bijective onto them
    pairs.card = 36 ∧
    Set.BijOn remainders {n | n ≤ 35} {c | c.1 < 4 ∧ c.2 < 9} ∧
    -- 23 belongs to (3, 5), and 26 to (2, 8), and no other number up to 35 does
    (∀ n ≤ 35, remainders n = (3, 5) ↔ n = 23) ∧
    (∀ n ≤ 35, remainders n = (2, 8) ↔ n = 26) := by
  have inj : Set.InjOn remainders {n | n ≤ 35} := by
    intro m hm n hn h
    have hm : m ≤ 35 := hm
    have hn : n ≤ 35 := hn
    have := dvd_sub m n (congrArg Prod.fst h) (congrArg Prod.snd h)
    omega
  have maps : ∀ n, remainders n ∈ pairs := fun n => by
    simp only [remainders, pairs, Finset.mem_product, Finset.mem_range]
    omega
  have card : pairs.card = 36 := by simp [pairs]
  refine ⟨dvd_sub, inj, card, ⟨fun n _ => ?_, inj, fun c hc => ?_⟩, fun n hn => ?_, fun n hn => ?_⟩
  · have := maps n
    simpa [pairs] using this
  · have hc' : c ∈ pairs := by simpa [pairs] using hc
    obtain ⟨n, hn, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range 36) (t := pairs)
      (fun n _ => remainders n) (fun n _ => maps n)
      (fun m n hm hn h => inj (Nat.le_of_lt_succ (Finset.mem_range.1 hm))
        (Nat.le_of_lt_succ (Finset.mem_range.1 hn)) h) (by simp [card]) c hc'
    exact ⟨n, Nat.le_of_lt_succ (Finset.mem_range.1 hn), h.symm⟩
  · simp only [remainders, Prod.mk.injEq]; omega
  · simp only [remainders, Prod.mk.injEq]; omega

end Arche.Developments.SameNumber.Claim2
