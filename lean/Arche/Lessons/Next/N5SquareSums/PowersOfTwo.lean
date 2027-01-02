import Arche.Lessons.Next.N5SquareSums.FourSquaresByPairing
import Mathlib

/-! The numbers with exactly twenty-four quadruples: the powers of two. -/

namespace Arche.Lessons.Next.N5SquareSums.PowersOfTwo

open Finset FourSquaresByPairing

/-- Step 1. There are `24` quadruples exactly if `n = 2^k` with `k ≥ 1`. -/
theorem numbers (n : ℕ) (hn : 1 ≤ n) : r4 n = 24 ↔ ∃ k, 1 ≤ k ∧ n = 2^k := by
  rw [(fourSquares n hn).2]
  -- the divisors that are not divisible by `4` must have the sum `3`
  have three : 8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, d = 24 ↔
      ∑ d ∈ n.divisors with ¬ 4 ∣ d, d = 3 := by omega
  rw [three]
  constructor
  · intro h
    have mem (d : ℕ) (a : d ∣ n) (b : ¬ 4 ∣ d) : d ∈ {d ∈ n.divisors | ¬ 4 ∣ d} :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨a, by omega⟩, b⟩
    rcases Nat.mod_two_eq_zero_or_one n with e | o
    · -- `1` and `2` are among them, so there is no other one
      have no (d : ℕ) (a : d ∣ n) (b : ¬ 4 ∣ d) : d = 1 ∨ d = 2 := by
        by_contra! c
        have sub : ({1, 2, d} : Finset ℕ) ⊆ {d ∈ n.divisors | ¬ 4 ∣ d} := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem 1 (one_dvd _) (by decide)
          · exact mem 2 (Nat.dvd_of_mod_eq_zero e) (by decide)
          · exact mem _ a b
        have le := sum_le_sum_of_subset (f := fun d : ℕ => d) sub
        rw [sum_insert (by simp [c.1.symm]), sum_insert (by simp [c.2.symm]),
          sum_singleton] at le
        have := Nat.pos_of_dvd_of_pos a hn
        omega
      obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
      rw [Nat.odd_iff] at hu
      have : u = 1 := by
        rcases no u (dvd_mul_left _ _) (by omega) with h | h <;> omega
      subst this
      refine ⟨k, ?_, mul_one _⟩
      by_contra! c
      obtain rfl : k = 0 := by omega
      simp at e
    · exfalso
      rcases (show n = 1 ∨ 3 ≤ n by omega) with rfl | big
      · revert h; decide
      · have sub : ({1, n} : Finset ℕ) ⊆ {d ∈ n.divisors | ¬ 4 ∣ d} := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem 1 (one_dvd _) (by decide)
          · exact mem _ dvd_rfl (by omega)
        have le := sum_le_sum_of_subset (f := fun d : ℕ => d) sub
        rw [sum_insert (by simp; omega), sum_singleton] at le
        omega
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    have := divisors_even (u := 1) rfl j
    rw [mul_one] at this
    rw [this]
    decide

/-- One number is `±2`, the others are `0`. -/
def one : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(2,0,0,0), (-2,0,0,0), (0,2,0,0), (0,-2,0,0), (0,0,2,0), (0,0,-2,0), (0,0,0,2), (0,0,0,-2)}
/-- All four are `±1`. -/
def all : Finset (ℤ × ℤ × ℤ × ℤ) := {1,-1} ×ˢ {1,-1} ×ˢ {1,-1} ×ˢ {1,-1}
/-- Two numbers are `±1` and two are `0`: six choices of the places and four of the signs. -/
def two : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ({1,-1} ×ˢ {1,-1} ×ˢ {0} ×ˢ {0}) ∪ ({1,-1} ×ˢ {0} ×ˢ {1,-1} ×ˢ {0}) ∪
  ({1,-1} ×ˢ {0} ×ˢ {0} ×ˢ {1,-1}) ∪ ({0} ×ˢ {1,-1} ×ˢ {1,-1} ×ˢ {0}) ∪
  ({0} ×ˢ {1,-1} ×ˢ {0} ×ˢ {1,-1}) ∪ ({0} ×ˢ {0} ×ˢ {1,-1} ×ˢ {1,-1})

/-- Multiplication of a quadruple by `c`. -/
def scale (c : ℤ) (v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (c*v.1, c*v.2.1, c*v.2.2.1, c*v.2.2.2)

lemma scale_inj {c : ℤ} (hc : c ≠ 0) : Function.Injective (scale c) := by
  rintro ⟨a, b, d, e⟩ ⟨a', b', d', e'⟩ h
  simpa [scale, hc] using h

/-- If `24` quadruples with the sum `m` are known, then their multiples by `c` are all the quadruples
with the sum `c²m`, provided that there are only `24`. -/
lemma complete {n : ℕ} (hn : r4 n = 24) {c m : ℤ} (hc : c ≠ 0) (e : c^2*m = n)
    (L : Finset (ℤ × ℤ × ℤ × ℤ)) (card : #L = 24)
    (sol : ∀ v ∈ L, v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = m) (v : ℤ × ℤ × ℤ × ℤ) :
    v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = (n:ℤ) ↔ ∃ w ∈ L, scale c w = v := by
  have sub : L.image (scale c) ⊆ V n := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    rw [mem_V, ← e, ← sol w hw]
    simp only [scale]
    ring
  have eq : L.image (scale c) = V n := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ (scale_inj hc), card, ← r4_eq, hn])
  rw [← mem_V, ← eq, mem_image]

lemma sign {t x : ℤ} : (∃ y : ℤ, (y = 1 ∨ y = -1) ∧ t*y = x) ↔ x = t ∨ x = -t := by
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by simp⟩

/-- The multiples of the quadruples in `one`. -/
lemma mem_one (t a b c d : ℤ) : (∃ w ∈ one, scale t w = (a,b,c,d)) ↔
    ((a = 2*t ∨ a = -(2*t)) ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
    (a = 0 ∧ (b = 2*t ∨ b = -(2*t)) ∧ c = 0 ∧ d = 0) ∨
    (a = 0 ∧ b = 0 ∧ (c = 2*t ∨ c = -(2*t)) ∧ d = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ (d = 2*t ∨ d = -(2*t))) := by
  simp only [one, mem_insert, mem_singleton, or_and_right, exists_or, exists_eq_left, scale,
    Prod.mk.injEq, mul_zero, and_or_left]
  rw [show t*2 = 2*t by ring, show t*(-2) = -(2*t) by ring]
  simp only [eq_comm (b := a), eq_comm (b := b), eq_comm (b := c), eq_comm (b := d), or_assoc]

/-- The multiples of the quadruples in `all`. -/
lemma mem_all (t a b c d : ℤ) : (∃ w ∈ all, scale t w = (a,b,c,d)) ↔
    (a = t ∨ a = -t) ∧ (b = t ∨ b = -t) ∧ (c = t ∨ c = -t) ∧ (d = t ∨ d = -t) := by
  simp only [← sign (t := t)]
  constructor
  · rintro ⟨⟨w, x, y, z⟩, h, e⟩
    simp only [all, mem_product, mem_insert, mem_singleton, scale, Prod.mk.injEq] at h e
    exact ⟨⟨w, h.1, e.1⟩, ⟨x, h.2.1, e.2.1⟩, ⟨y, h.2.2.1, e.2.2.1⟩, ⟨z, h.2.2.2, e.2.2.2⟩⟩
  · rintro ⟨⟨w, hw, rfl⟩, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩⟩
    exact ⟨(w,x,y,z), by simp [all, hw, hx, hy, hz], rfl⟩

/-- The multiples of the quadruples in `two`. -/
lemma mem_two (t a b c d : ℤ) : (∃ w ∈ two, scale t w = (a,b,c,d)) ↔
    ((a = t ∨ a = -t) ∧ (b = t ∨ b = -t) ∧ c = 0 ∧ d = 0) ∨
    ((a = t ∨ a = -t) ∧ b = 0 ∧ (c = t ∨ c = -t) ∧ d = 0) ∨
    ((a = t ∨ a = -t) ∧ b = 0 ∧ c = 0 ∧ (d = t ∨ d = -t)) ∨
    (a = 0 ∧ (b = t ∨ b = -t) ∧ (c = t ∨ c = -t) ∧ d = 0) ∨
    (a = 0 ∧ (b = t ∨ b = -t) ∧ c = 0 ∧ (d = t ∨ d = -t)) ∨
    (a = 0 ∧ b = 0 ∧ (c = t ∨ c = -t) ∧ (d = t ∨ d = -t)) := by
  simp only [← sign (t := t)]
  constructor
  · rintro ⟨⟨w, x, y, z⟩, h, e⟩
    simp only [scale, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    simp only [two, mem_union, mem_product, mem_insert, mem_singleton] at h
    rcases h with ((((⟨p, q, rfl, rfl⟩ | ⟨p, rfl, q, rfl⟩) | ⟨p, rfl, rfl, q⟩) |
      ⟨rfl, p, q, rfl⟩) | ⟨rfl, p, rfl, q⟩) | ⟨rfl, rfl, p, q⟩
    · exact Or.inl ⟨⟨_, p, rfl⟩, ⟨_, q, rfl⟩, by simp, by simp⟩
    · exact Or.inr (Or.inl ⟨⟨_, p, rfl⟩, by simp, ⟨_, q, rfl⟩, by simp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨_, p, rfl⟩, by simp, by simp, ⟨_, q, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, ⟨_, p, rfl⟩, ⟨_, q, rfl⟩, by simp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, ⟨_, p, rfl⟩, by simp, ⟨_, q, rfl⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp, by simp, ⟨_, p, rfl⟩, ⟨_, q, rfl⟩⟩))))
  · rintro (⟨⟨w, hw, rfl⟩, ⟨x, hx, rfl⟩, rfl, rfl⟩ | ⟨⟨w, hw, rfl⟩, rfl, ⟨x, hx, rfl⟩, rfl⟩ |
      ⟨⟨w, hw, rfl⟩, rfl, rfl, ⟨x, hx, rfl⟩⟩ | ⟨rfl, ⟨w, hw, rfl⟩, ⟨x, hx, rfl⟩, rfl⟩ |
      ⟨rfl, ⟨w, hw, rfl⟩, rfl, ⟨x, hx, rfl⟩⟩ | ⟨rfl, rfl, ⟨w, hw, rfl⟩, ⟨x, hx, rfl⟩⟩)
    · exact ⟨(w,x,0,0), by simp [two, hw, hx], by simp [scale]⟩
    · exact ⟨(w,0,x,0), by simp [two, hw, hx], by simp [scale]⟩
    · exact ⟨(w,0,0,x), by simp [two, hw, hx], by simp [scale]⟩
    · exact ⟨(0,w,x,0), by simp [two, hw, hx], by simp [scale]⟩
    · exact ⟨(0,w,0,x), by simp [two, hw, hx], by simp [scale]⟩
    · exact ⟨(0,0,w,x), by simp [two, hw, hx], by simp [scale]⟩

/-- x.nt.counting-squares.twenty-four.solution. There are exactly `24` quadruples of integers with
`a² + b² + c² + d² = n` exactly for `n = 2^k` with `k ≥ 1`. For `2^100` one number is `±2^50` and the
others are `0`, or all four are `±2^49`. For `2^101` two numbers are `±2^50` and two are `0`. -/
theorem twentyFour :
    (∀ n : ℕ, 1 ≤ n →
      (Nat.card {v : ℤ × ℤ × ℤ × ℤ // v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = (n:ℤ)} = 24 ↔
        ∃ k, 1 ≤ k ∧ n = 2^k)) ∧
    (∀ a b c d : ℤ, a^2 + b^2 + c^2 + d^2 = 2^100 ↔
      ((a = 2^50 ∨ a = -2^50) ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      (a = 0 ∧ (b = 2^50 ∨ b = -2^50) ∧ c = 0 ∧ d = 0) ∨
      (a = 0 ∧ b = 0 ∧ (c = 2^50 ∨ c = -2^50) ∧ d = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ (d = 2^50 ∨ d = -2^50)) ∨
      ((a = 2^49 ∨ a = -2^49) ∧ (b = 2^49 ∨ b = -2^49) ∧ (c = 2^49 ∨ c = -2^49) ∧
        (d = 2^49 ∨ d = -2^49))) ∧
    (∀ a b c d : ℤ, a^2 + b^2 + c^2 + d^2 = 2^101 ↔
      ((a = 2^50 ∨ a = -2^50) ∧ (b = 2^50 ∨ b = -2^50) ∧ c = 0 ∧ d = 0) ∨
      ((a = 2^50 ∨ a = -2^50) ∧ b = 0 ∧ (c = 2^50 ∨ c = -2^50) ∧ d = 0) ∨
      ((a = 2^50 ∨ a = -2^50) ∧ b = 0 ∧ c = 0 ∧ (d = 2^50 ∨ d = -2^50)) ∨
      (a = 0 ∧ (b = 2^50 ∨ b = -2^50) ∧ (c = 2^50 ∨ c = -2^50) ∧ d = 0) ∨
      (a = 0 ∧ (b = 2^50 ∨ b = -2^50) ∧ c = 0 ∧ (d = 2^50 ∨ d = -2^50)) ∨
      (a = 0 ∧ b = 0 ∧ (c = 2^50 ∨ c = -2^50) ∧ (d = 2^50 ∨ d = -2^50))) := by
  refine ⟨numbers, fun a b c d => ?_, fun a b c d => ?_⟩
  · have h := complete ((numbers (2^100) Nat.one_le_two_pow).mpr ⟨100, by decide, rfl⟩)
      (c := 2^49) (m := 4) (by norm_num) (by norm_num) (one ∪ all) (by decide) (by decide)
      (a, b, c, d)
    simp only [mem_union, or_and_right, exists_or] at h
    rw [mem_one, mem_all, show (2:ℤ)*2^49 = 2^50 by norm_num, Nat.cast_pow, Nat.cast_ofNat] at h
    simpa only [or_assoc] using h
  · have h := complete ((numbers (2^101) Nat.one_le_two_pow).mpr ⟨101, by decide, rfl⟩)
      (c := 2^50) (m := 2) (by norm_num) (by norm_num) two (by decide) (by decide) (a, b, c, d)
    rw [mem_two, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h

end Arche.Lessons.Next.N5SquareSums.PowersOfTwo
