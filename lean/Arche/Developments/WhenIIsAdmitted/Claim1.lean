import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Developments.WhenIIsAdmitted.Claim1

/-!
Certificate for the claim `m1` of `dev.nt.whole.gaussian-table.when-i-is-admitted`, stated in the
opening and in the section "Choosing sides".

`GaussianInt` is the ring of the numbers `a + b i` with integers `a` and `b`; `z.re` is `a` and
`z.im` is `b`.
-/

/-- The number `i`. -/
def i : GaussianInt := ⟨0, 1⟩

/-- The norm `N(a + bi) = a ^ 2 + b ^ 2`. -/
def N (z : GaussianInt) : ℤ := z.re ^ 2 + z.im ^ 2

/-- The pairs of integers `(x, y)` with `0 ≤ x ≤ y` and `x ^ 2 + y ^ 2 = n`. -/
def ways (n : ℤ) : Set (ℤ × ℤ) := {q | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = n}

lemma norm_eq (z : GaussianInt) : z.norm = N z := by
  rw [Zsqrtd.norm_def, N]; ring

lemma isUnit_iff (z : GaussianInt) : IsUnit z ↔ N z = 1 := by
  rw [← norm_eq, Zsqrtd.norm_eq_one_iff' (by norm_num)]

lemma norm_one_iff (z : GaussianInt) : N z = 1 ↔ z = 1 ∨ z = -1 ∨ z = i ∨ z = -i := by
  constructor
  · obtain ⟨a, b⟩ := z
    intro h
    change a ^ 2 + b ^ 2 = 1 at h
    have a1 : a ≤ 1 := by nlinarith [sq_nonneg b]
    have a2 : -1 ≤ a := by nlinarith [sq_nonneg b]
    have b1 : b ≤ 1 := by nlinarith [sq_nonneg a]
    have b2 : -1 ≤ b := by nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> first | omega | decide
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- The search for the pairs is finite: both coordinates are at most `33`. -/
lemma mem_ways {n x y : ℤ} (hn : n < 34 ^ 2) (h : (x, y) ∈ ways n) :
    ∃ a b : Fin 34, x = (a : ℕ) ∧ y = (b : ℕ) ∧ (a : ℕ) ≤ b ∧
      (((a : ℕ) ^ 2 + (b : ℕ) ^ 2 : ℕ) : ℤ) = n := by
  obtain ⟨h0, h1, h2⟩ := h
  dsimp only at h0 h1 h2
  have hy : y < 34 := by nlinarith [sq_nonneg x]
  lift x to ℕ using h0
  lift y to ℕ using by omega
  exact ⟨⟨x, by omega⟩, ⟨y, by omega⟩, rfl, rfl, by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma ways_65 : ways 65 = {(1, 8), (4, 7)} := by
  ext ⟨x, y⟩
  constructor
  · intro h
    obtain ⟨a, b, rfl, rfl, l, e⟩ := mem_ways (by norm_num) h
    have e : (a : ℕ) ^ 2 + (b : ℕ) ^ 2 = 65 := by exact_mod_cast e
    clear h
    revert a b
    decide +kernel
  · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> norm_num [ways]

lemma ways_85 : ways 85 = {(2, 9), (6, 7)} := by
  ext ⟨x, y⟩
  constructor
  · intro h
    obtain ⟨a, b, rfl, rfl, l, e⟩ := mem_ways (by norm_num) h
    have e : (a : ℕ) ^ 2 + (b : ℕ) ^ 2 = 85 := by exact_mod_cast e
    clear h
    revert a b
    decide +kernel
  · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> norm_num [ways]

lemma ways_1105 : ways 1105 = {(4, 33), (9, 32), (12, 31), (23, 24)} := by
  ext ⟨x, y⟩
  constructor
  · intro h
    obtain ⟨a, b, rfl, rfl, l, e⟩ := mem_ways (by norm_num) h
    have e : (a : ℕ) ^ 2 + (b : ℕ) ^ 2 = 1105 := by exact_mod_cast e
    clear h
    revert a b
    decide +kernel
  · rintro (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> norm_num [ways]

/-- The claim `m1`. -/
theorem certificate :
    -- the pairs `(x, y)` with `0 ≤ x ≤ y` for 65 and for 85
    ways 65 = {(1, 8), (4, 7)} ∧ ways 85 = {(2, 9), (6, 7)} ∧
    -- for 1105 there are exactly four, namely these
    (1105 = 5 * 13 * 17 ∧ (ways 1105).ncard = 4 ∧
      ways 1105 = {(4, 33), (9, 32), (12, 31), (23, 24)}) ∧
    -- the products of the pause
    ((2 + i) * (3 + 2 * i) = 4 + 7 * i ∧ (2 + i) * (3 - 2 * i) = 8 - i) ∧
    -- the two ways to write 5 and how they are related
    (i ^ 2 = -1 ∧ 5 = (2 + i) * (2 - i) ∧ 5 = (1 + 2 * i) * (1 - 2 * i) ∧
      1 + 2 * i = i * (2 - i) ∧ 1 - 2 * i = -i * (2 + i)) ∧
    -- a product of two sums of two integer squares is a sum of two integer squares
    (∀ a b c d : ℤ, ∃ x y : ℤ, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = x ^ 2 + y ^ 2) ∧
    -- a Gaussian integer is a unit exactly if its norm is 1
    (∀ z : GaussianInt, IsUnit z ↔ N z = 1) ∧
    -- and the units are `1, -1, i, -i`
    (∀ z : GaussianInt, IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = i ∨ z = -i) := by
  refine ⟨ways_65, ways_85, ⟨by norm_num, ?_, ways_1105⟩, by decide, by decide,
    fun a b c d => ⟨a * c - b * d, a * d + b * c, by ring⟩, isUnit_iff,
    fun z => (isUnit_iff z).trans (norm_one_iff z)⟩
  have e : ways 1105 = (({(4, 33), (9, 32), (12, 31), (23, 24)} : Finset (ℤ × ℤ)) : Set _) := by
    rw [ways_1105]; push_cast; rfl
  rw [e, Set.ncard_coe_finset]
  decide

end Arche.Developments.WhenIIsAdmitted.Claim1
