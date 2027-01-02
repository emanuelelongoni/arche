import Arche.Lessons.Next.N5SquareSums.FourOdd
import Mathlib

/-! Jacobi's theorem on four squares from the count for four odd squares. -/

namespace Arche.Lessons.Next.N5SquareSums.FourSquaresByPairing

open Finset FourOdd

/-- The quadruples of integers with `a² + b² + c² + d² = n`. -/
abbrev Quads (n : ℕ) : Type :=
  {v : ℤ × ℤ × ℤ × ℤ // v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = (n:ℤ)}

/-- `r₄(n)`, the number of quadruples of integers with `a² + b² + c² + d² = n`. -/
noncomputable def r4 (n : ℕ) : ℕ := Nat.card (Quads n)

/-- The same quadruples as a finite set. -/
def V (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {v ∈ Icc (-n:ℤ) n ×ˢ Icc (-n:ℤ) n ×ˢ Icc (-n:ℤ) n ×ˢ Icc (-n:ℤ) n |
    v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = (n:ℤ)}

lemma mem_V {n : ℕ} {v : ℤ × ℤ × ℤ × ℤ} :
    v ∈ V n ↔ v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = (n:ℤ) := by
  rw [V, mem_filter, and_iff_right_iff_imp]
  intro h
  have b (x : ℤ) : x ≤ x^2 ∧ -x ≤ x^2 := by
    constructor
    · exact Int.le_self_sq x
    · have := Int.le_self_sq (-x); rwa [neg_sq] at this
  have := b v.1
  have := b v.2.1
  have := b v.2.2.1
  have := b v.2.2.2
  have := sq_nonneg v.1
  have := sq_nonneg v.2.1
  have := sq_nonneg v.2.2.1
  have := sq_nonneg v.2.2.2
  simp only [mem_product, mem_Icc]
  omega

instance (n : ℕ) : Finite (Quads n) :=
  Finite.of_equiv (V n) (Equiv.subtypeEquivRight fun _ => mem_V)

lemma r4_eq (n : ℕ) : r4 n = #(V n) := Nat.subtype_card _ fun _ => mem_V

lemma sq_mod (a : ℤ) : (a % 2 = 0 ∧ a^2 % 4 = 0) ∨ (a % 2 = 1 ∧ a^2 % 4 = 1) := by
  rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩
  · left; rw [show (2*k)^2 = 4*k^2 by ring]; omega
  · right; rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]; omega

/-- Step 1. `r₄(n)` counts the quadruples with the sum `2n` for which `a + b` and `c + d` are even:
use `(a,b,c,d) ↦ (a+b, a-b, c+d, c-d)`. -/
theorem sums_differences (n : ℕ) :
    #(V n) = #{v ∈ V (2*n) | (v.1 + v.2.1) % 2 = 0 ∧ (v.2.2.1 + v.2.2.2) % 2 = 0} := by
  refine card_nbij' (fun v => (v.1+v.2.1, v.1-v.2.1, v.2.2.1+v.2.2.2, v.2.2.1-v.2.2.2))
    (fun v => ((v.1+v.2.1)/2, (v.1-v.2.1)/2, (v.2.2.1+v.2.2.2)/2, (v.2.2.1-v.2.2.2)/2))
    ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_coe, mem_V, mem_filter] at h ⊢
    exact ⟨by push_cast; linear_combination 2*h, by omega, by omega⟩
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_coe, mem_V, mem_filter] at h ⊢
    obtain ⟨h, p, q⟩ := h
    obtain ⟨s, hs⟩ : ∃ s, a + b = 2*s := ⟨(a+b)/2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, c + d = 2*t := ⟨(c+d)/2, by omega⟩
    obtain rfl : b = 2*s - a := by omega
    obtain rfl : d = 2*t - c := by omega
    rw [show (a + (2*s-a))/2 = s by omega, show (a - (2*s-a))/2 = a - s by omega,
      show (c + (2*t-c))/2 = t by omega, show (c - (2*t-c))/2 = c - t by omega]
    push_cast at h
    linarith
  · rintro ⟨a, b, c, d⟩ _
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_coe, mem_V, mem_filter] at h
    simp only [Prod.mk.injEq]
    omega

/-- Step 2. `r₄(4m) = r₄(2m)`: the number of odd terms in a sum with the value `4m` is `0` or `4`. -/
theorem fourfold (m : ℕ) : #(V (4*m)) = #(V (2*m)) := by
  rw [sums_differences (2*m), show 2*(2*m) = 4*m by ring, filter_true_of_mem]
  intro v hv
  have h := mem_V.mp hv
  push_cast at h
  have := sq_mod v.1
  have := sq_mod v.2.1
  have := sq_mod v.2.2.1
  have := sq_mod v.2.2.2
  omega

/-- Step 3. `r₄(2u) = 3r₄(u)` for odd `u`: exactly two terms are odd, and exactly one of the three
divisions of the places into pairs puts equal parities together. -/
theorem double {u : ℕ} (hu : u % 2 = 1) : #(V (2*u)) = 3 * #(V u) := by
  have one : #(V (2*u)) =
      #{v ∈ V (2*u) | (v.1 + v.2.1) % 2 = 0 ∧ (v.2.2.1 + v.2.2.2) % 2 = 0} +
      #{v ∈ V (2*u) | (v.1 + v.2.2.1) % 2 = 0 ∧ (v.2.1 + v.2.2.2) % 2 = 0} +
      #{v ∈ V (2*u) | (v.1 + v.2.2.2) % 2 = 0 ∧ (v.2.1 + v.2.2.1) % 2 = 0} := by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
      card_eq_sum_ones]
    refine sum_congr rfl fun v hv => ?_
    have h := mem_V.mp hv
    push_cast at h
    have := sq_mod v.1
    have := sq_mod v.2.1
    have := sq_mod v.2.2.1
    have := sq_mod v.2.2.2
    split_ifs <;> omega
  have two : #{v ∈ V (2*u) | (v.1 + v.2.2.1) % 2 = 0 ∧ (v.2.1 + v.2.2.2) % 2 = 0} =
      #{v ∈ V (2*u) | (v.1 + v.2.1) % 2 = 0 ∧ (v.2.2.1 + v.2.2.2) % 2 = 0} := by
    refine card_nbij' (fun v => (v.1, v.2.2.1, v.2.1, v.2.2.2))
      (fun v => (v.1, v.2.2.1, v.2.1, v.2.2.2)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    all_goals
      rintro ⟨a, b, c, d⟩ h
      simp only [mem_coe, mem_V, mem_filter] at h ⊢
      omega
  have three : #{v ∈ V (2*u) | (v.1 + v.2.2.2) % 2 = 0 ∧ (v.2.1 + v.2.2.1) % 2 = 0} =
      #{v ∈ V (2*u) | (v.1 + v.2.1) % 2 = 0 ∧ (v.2.2.1 + v.2.2.2) % 2 = 0} := by
    refine card_nbij' (fun v => (v.1, v.2.2.2, v.2.2.1, v.2.1))
      (fun v => (v.1, v.2.2.2, v.2.2.1, v.2.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    all_goals
      rintro ⟨a, b, c, d⟩ h
      simp only [mem_coe, mem_V, mem_filter] at h ⊢
      omega
  rw [two, three, ← sums_differences] at one
  omega

/-- The quadruples of odd integers with the sum `4u` are the quadruples of positive odd integers with
signs. -/
def signs4 (u : ℕ) : {v ∈ V (4*u) | v.1 % 2 = 1} ≃
    (Bool × Bool × Bool × Bool) × Quadruples u where
  toFun v := ((decide (0 < v.1.1), decide (0 < v.1.2.1), decide (0 < v.1.2.2.1),
      decide (0 < v.1.2.2.2)),
    ⟨(v.1.1.natAbs, v.1.2.1.natAbs, v.1.2.2.1.natAbs, v.1.2.2.2.natAbs), by
      obtain ⟨h, o⟩ := mem_filter.mp v.2
      have h := mem_V.mp h
      have a := sq_mod v.1.1
      have b := sq_mod v.1.2.1
      have c := sq_mod v.1.2.2.1
      have d := sq_mod v.1.2.2.2
      push_cast at h
      refine ⟨by simp only [Nat.odd_iff]; omega, ?_⟩
      rw [← Int.natAbs_sq v.1.1, ← Int.natAbs_sq v.1.2.1, ← Int.natAbs_sq v.1.2.2.1,
        ← Int.natAbs_sq v.1.2.2.2] at h
      exact_mod_cast h⟩)
  invFun q := ⟨(sg q.1.1 q.2.1.1, sg q.1.2.1 q.2.1.2.1, sg q.1.2.2.1 q.2.1.2.2.1,
      sg q.1.2.2.2 q.2.1.2.2.2), by
    obtain ⟨⟨a, _⟩, h⟩ := q.2.2
    rw [mem_filter, mem_V]
    refine ⟨by simp only [sg_sq]; exact_mod_cast h, ?_⟩
    rw [Nat.odd_iff] at a
    have := sg_natAbs q.1.1 q.2.1.1
    dsimp only
    omega⟩
  left_inv v := by simp [sg_self]
  right_inv q := by
    obtain ⟨⟨a, b, c, d⟩, h⟩ := q.2.2
    simp [sg_natAbs, sg_pos _ a.pos, sg_pos _ b.pos, sg_pos _ c.pos, sg_pos _ d.pos]

/-- Step 4, the sum `4u`: `16σ(u)` quadruples are odd, and `r₄(u)` are even. -/
theorem parity {u : ℕ} (hu : u % 2 = 1) :
    #(V (4*u)) = 16 * ∑ d ∈ u.divisors, d + #(V u) := by
  rw [← card_filter_add_card_filter_not (s := V (4*u)) (fun v => v.1 % 2 = 1)]
  congr 1
  · have := Nat.card_congr (signs4 u)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_prod,
      (fourOdd.1 u (Nat.odd_iff.mpr hu)).2, Nat.card_eq_fintype_card] at this
    simpa using this
  · symm
    refine card_nbij' (fun v => (2*v.1, 2*v.2.1, 2*v.2.2.1, 2*v.2.2.2))
      (fun v => (v.1/2, v.2.1/2, v.2.2.1/2, v.2.2.2/2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ h
      simp only [mem_coe, mem_V, mem_filter] at h ⊢
      exact ⟨by push_cast; linear_combination 4*h, by omega⟩
    · rintro ⟨a, b, c, d⟩ h
      simp only [mem_coe, mem_V, mem_filter] at h ⊢
      obtain ⟨h, o⟩ := h
      push_cast at h
      have := sq_mod a
      have := sq_mod b
      have := sq_mod c
      have := sq_mod d
      obtain ⟨a, rfl⟩ : (2:ℤ) ∣ a := by omega
      obtain ⟨b, rfl⟩ : (2:ℤ) ∣ b := by omega
      obtain ⟨c, rfl⟩ : (2:ℤ) ∣ c := by omega
      obtain ⟨d, rfl⟩ : (2:ℤ) ∣ d := by omega
      simp only [Int.mul_ediv_cancel_left _ (two_ne_zero' ℤ)]
      linarith
    · rintro ⟨a, b, c, d⟩ _
      simp
    · rintro ⟨a, b, c, d⟩ h
      simp only [mem_coe, mem_V, mem_filter] at h
      obtain ⟨h, o⟩ := h
      push_cast at h
      have := sq_mod a
      have := sq_mod b
      have := sq_mod c
      have := sq_mod d
      simp only [Prod.mk.injEq]
      omega

/-- Step 4. `r₄(u) = 8σ(u)` for odd `u`. -/
theorem odd {u : ℕ} (hu : u % 2 = 1) : #(V u) = 8 * ∑ d ∈ u.divisors, d := by
  have a := parity hu
  rw [fourfold, double hu] at a
  omega

/-- Step 5. `r₄(2^k u) = 24σ(u)` for `k ≥ 1` and odd `u`. -/
theorem even {u : ℕ} (hu : u % 2 = 1) (k : ℕ) :
    #(V (2^(k+1)*u)) = 24 * ∑ d ∈ u.divisors, d := by
  induction k with
  | zero => rw [zero_add, pow_one, double hu, odd hu]; ring
  | succ k ih =>
    rw [← ih, show 2^(k+1+1)*u = 4*(2^k*u) by ring, fourfold]
    congr 2; ring

/-- The divisors of `2^k u`, for `k ≥ 1`, that are not divisible by `4` are `d` and `2d` with `d ∣ u`;
their sum is `3σ(u)`. -/
theorem divisors_even {u : ℕ} (hu : u % 2 = 1) (k : ℕ) :
    ∑ d ∈ (2^(k+1)*u).divisors with ¬ 4 ∣ d, d = 3 * ∑ d ∈ u.divisors, d := by
  have cop (d : ℕ) (hd : d % 2 = 1) (h : d ∣ 2^(k+1)*u) : d ∣ u :=
    (Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd))).dvd_mul_left.mp h
  have ne : 2^(k+1)*u ≠ 0 := mul_ne_zero (by positivity) (by omega)
  have odd_dvd (d : ℕ) (hd : d ∣ u) : d % 2 = 1 := by
    obtain ⟨c, rfl⟩ := hd
    exact Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr hu)).1
  have set : {d ∈ (2^(k+1)*u).divisors | ¬ 4 ∣ d} = u.divisors ∪ u.divisors.image (2 * ·) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_union, mem_image]
    constructor
    · rintro ⟨⟨h, -⟩, n4⟩
      rcases Nat.mod_two_eq_zero_or_one d with e | o
      · right
        obtain ⟨c, rfl⟩ : 2 ∣ d := by omega
        exact ⟨c, ⟨cop c (by omega) ((Dvd.intro_left 2 rfl).trans h), by omega⟩, rfl⟩
      · exact Or.inl ⟨cop d o h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨c, ⟨h, _⟩, rfl⟩)
      · have := odd_dvd d h
        exact ⟨⟨h.mul_left _, ne⟩, by omega⟩
      · have := odd_dvd c h
        refine ⟨⟨?_, ne⟩, by omega⟩
        rw [pow_succ', mul_assoc]
        exact Nat.mul_dvd_mul_left 2 (h.mul_left _)
  rw [set, sum_union, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left two_pos h), ← mul_sum]
  · ring
  · rw [disjoint_left]
    intro d h g
    obtain ⟨c, -, rfl⟩ := mem_image.mp g
    have := odd_dvd _ (Nat.mem_divisors.mp h).1
    omega

/-- For odd `u` no divisor is divisible by `4`. -/
theorem divisors_odd {u : ℕ} (hu : u % 2 = 1) :
    ∑ d ∈ u.divisors with ¬ 4 ∣ d, d = ∑ d ∈ u.divisors, d := by
  rw [filter_true_of_mem]
  intro d hd h
  have := h.trans (Nat.mem_divisors.mp hd).1
  omega

/-- nt.modforms.four-squares.proof-by-pairing. For `n ≥ 1` the number `r₄(n)` of quadruples of
integers with `a² + b² + c² + d² = n` is `8` times the sum of the divisors of `n` that are not
divisible by `4`. -/
theorem fourSquares (n : ℕ) (hn : 1 ≤ n) :
    Finite (Quads n) ∧ r4 n = 8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, d := by
  refine ⟨inferInstance, ?_⟩
  rw [r4_eq]
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  rw [Nat.odd_iff] at hu
  rcases k with _ | k
  · rw [pow_zero, one_mul, odd hu, divisors_odd hu]
  · rw [even hu, divisors_even hu]; ring

end Arche.Lessons.Next.N5SquareSums.FourSquaresByPairing
