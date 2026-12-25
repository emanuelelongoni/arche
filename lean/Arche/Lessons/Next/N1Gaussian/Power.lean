import Mathlib.FieldTheory.Finite.Basic
import Arche.Lessons.Next.N1Gaussian.Worlds

/-!
# The `p`-th power of a Gaussian integer

Certificate for `ring.gauss.power.proof`.  The congruences are divisibilities by `p` in Mathlib's
`GaussianInt`; they are proved in the quotient ring `R p` of the file `Worlds`.
-/

namespace Arche.Lessons.Next.N1Gaussian.Power

open Worlds

variable {p : ℕ} [hp : Fact p.Prime]

/-- Step 1: additivity of the `p`-th power, and Fermat's little theorem for the coordinates. -/
theorem el_pow (x y : ZMod p) : el x y ^ p = ι x + ι y * I ^ p := by
  rw [el, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]

omit hp in
theorem I_four : (I : R p) ^ 4 = 1 := by
  linear_combination (I ^ 2 - 1) * I_sq (p := p)

omit hp in
/-- Step 2: a power of `i` depends only on the exponent modulo `4`. -/
theorem I_pow_mod (n : ℕ) : (I : R p) ^ n = I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, I_four, one_pow, one_mul]

omit hp in
/-- Step 2, `p ≡ 1` modulo `4`. -/
theorem I_pow_one (h : p % 4 = 1) : (I : R p) ^ p = I := by
  rw [I_pow_mod p, h, pow_one]

omit hp in
/-- Step 2, `p ≡ 3` modulo `4`. -/
theorem I_pow_three (h : p % 4 = 3) : (I : R p) ^ p = -I := by
  rw [I_pow_mod p, h]
  linear_combination I * I_sq (p := p)

/-- Step 3 in the quotient, `p ≡ 1` modulo `4`. -/
theorem pow_one_mod (h : p % 4 = 1) (r : R p) : r ^ p = r := by
  obtain ⟨x, y, rfl⟩ := exists_el r
  rw [el_pow, I_pow_one h, el]

/-- Step 3 in the quotient, `p ≡ 3` modulo `4`: the power is the conjugate. -/
theorem pow_three_mod (h : p % 4 = 3) (x y : ZMod p) : el x y ^ p = el x (-y) := by
  rw [el_pow, I_pow_three h, el, map_neg, neg_mul, mul_neg]

/-- Step 3 in the quotient: `z^(p+1)` is the conjugate times `z`, which is the norm. -/
theorem pow_succ_mod (h : p % 4 = 3) (x y : ZMod p) :
    el x y ^ (p + 1) = ι (x ^ 2 + y ^ 2) := by
  rw [pow_succ, pow_three_mod h, mul_comm, el_conj]

omit hp in
/-- Equality of classes is congruence modulo `p`. -/
theorem cl_eq (z w : G) : cl p z = cl p w ↔ (p : G) ∣ z - w := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]

/-- `ring.gauss.power.proof`, with the two examples of the statement. -/
theorem power :
    (∀ (p : ℕ) [Fact p.Prime],
      (p % 4 = 1 → ∀ z : G, (p : G) ∣ z ^ p - z) ∧
      (p % 4 = 3 → ∀ z : G, (p : G) ∣ z ^ p - star z ∧
        (p : G) ∣ z ^ (p + 1) - ((z.re ^ 2 + z.im ^ 2 : ℤ) : G))) ∧
    ((⟨2, 1⟩ : G) ^ 5 = ⟨-38, 41⟩ ∧ (5 : G) ∣ ⟨-38, 41⟩ - ⟨2, 1⟩) ∧
    ((⟨2, 1⟩ : G) ^ 7 = ⟨-278, -29⟩ ∧ (7 : G) ∣ ⟨-278, -29⟩ - ⟨2, -1⟩) := by
  refine ⟨fun p _ => ⟨fun h z => ?_, fun h z => ⟨?_, ?_⟩⟩, ⟨by decide, ⟨⟨-8, 8⟩, by decide⟩⟩,
    ⟨by decide, ⟨⟨-40, -4⟩, by decide⟩⟩⟩
  · rw [← cl_eq, map_pow, pow_one_mod h]
  · obtain ⟨a, b⟩ := z
    rw [← cl_eq, map_pow, Zsqrtd.star_mk, cl_mk, cl_mk, pow_three_mod h, Int.cast_neg]
  · obtain ⟨a, b⟩ := z
    rw [← cl_eq, map_pow, cl_mk, pow_succ_mod h, map_intCast, ← map_intCast (ι : ZMod p →+* R p)]
    push_cast
    rfl

end Arche.Lessons.Next.N1Gaussian.Power
