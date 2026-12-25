import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InsteadOfExponents.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.free.monoid.instead-of-exponents`, stated in the section "A coin that hides everything".
`R[G]` is `MonoidAlgebra R G`, and `single g r` is the single term `r g`. The ring `R` need not be commutative.
-/

open MonoidAlgebra Finset

/-- With each number exactly three of the numbers `1, …, 6` have an even sum. -/
theorem three_even (m : ℕ) : ((Icc 1 6).filter fun i => Even (i + m)).card = 3 := by
  rcases Nat.even_or_odd m with h | h
  · simp only [Nat.even_add, h, iff_true]
    decide
  · simp only [Nat.even_add, Nat.not_even_iff_odd.2 h, iff_false]
    decide

/-- The claim `m6`. -/
theorem certificate :
    -- even and odd
    (∀ (G : Type*) [Group G] (g : G), g ^ 2 = 1 →
      (1 + single g 1) * (1 - single g 1) = (0 : MonoidAlgebra ℤ G) ∧
      ∀ a b : ℤ, (3 + 3 * single g 1) * (single 1 a + single g b) =
        (single 1 (3 * (a + b)) * (1 + single g 1) : MonoidAlgebra ℤ G)) ∧
    (∀ f : Fin 6 → ℕ,
      ((Icc 1 6 ×ˢ (univ : Finset (Fin 6))).filter fun p => Even (p.1 + f p.2)).card = 18) ∧
    -- a whole round
    ∀ (R G : Type*) [Ring R] [Group G] (g : G) (n : ℕ), 1 ≤ n → g ^ n = 1 →
      let e : MonoidAlgebra R G := ∑ i ∈ range n, single (g ^ i) 1
      e * single g 1 = e ∧ e * (1 - single g 1) = 0 ∧
      ((∀ i < n, ∀ j < n, g ^ i = g ^ j → i = j) → (∀ x : G, ∃ i < n, x = g ^ i) →
        ∀ u : MonoidAlgebra R G, e * u = single 1 (u.coeff.sum fun _ r => r) * e) := by
  refine ⟨fun G _ g h2 => ?_, fun f => ?_, fun R G _ _ g n hn h => ?_⟩
  · have s2 : (single g 1 * single g 1 : MonoidAlgebra ℤ G) = 1 := by
      rw [single_mul_single, ← pow_two, h2, one_mul]; rfl
    refine ⟨by rw [mul_sub, mul_one, add_mul, one_mul, s2]; abel, fun a b => ?_⟩
    have c : ∀ (x : G) (r : ℤ), (single x r : MonoidAlgebra ℤ G) = r • single x 1 := fun x r => by simp
    rw [c 1 a, c g b, c 1 (3 * (a + b)), ← one_def]
    generalize (single g 1 : MonoidAlgebra ℤ G) = s at s2
    have e3 : (3 : MonoidAlgebra ℤ G) = (3 : ℤ) • 1 := by simp
    simp only [e3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, s2]
    module
  · rw [card_filter, sum_product_right]
    simp only [← card_filter, three_even]
    rfl
  · intro e
    have step : e * single g 1 = e := by
      have h1 : e * single g 1 = ∑ i ∈ range n, single (g ^ (i + 1)) 1 := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by rw [single_mul_single, one_mul, pow_succ]
      have h2 := (sum_range_succ (fun i => (single (g ^ i) 1 : MonoidAlgebra R G)) n).symm.trans
        (sum_range_succ' _ n)
      rw [h, pow_zero] at h2
      rw [h1]
      exact (add_right_cancel h2).symm
    refine ⟨step, by rw [mul_sub, mul_one, step, sub_self], fun _ hG u => ?_⟩
    have pow : ∀ i : ℕ, e * single (g ^ i) 1 = e := fun i => by
      induction i with
      | zero => rw [pow_zero, ← one_def, mul_one]
      | succ i ih =>
        rw [pow_succ, ← one_mul (1 : R), ← single_mul_single, ← mul_assoc, ih, step]
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [mul_add, hu, hv, coeff_add, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, single_add,
        add_mul]
    | single x r =>
      obtain ⟨i, -, rfl⟩ := hG x
      rw [coeff_single, Finsupp.sum_single_index rfl]
      have h1 : (single (g ^ i) r : MonoidAlgebra R G) = single (g ^ i) 1 * single 1 r := by
        rw [single_mul_single, mul_one, one_mul]
      rw [h1, ← mul_assoc, pow, sum_mul, mul_sum]
      exact sum_congr rfl fun j _ => by simp only [single_mul_single, one_mul, mul_one]

end Arche.Developments.InsteadOfExponents.Claim6
