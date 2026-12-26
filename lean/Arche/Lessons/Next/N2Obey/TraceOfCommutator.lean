import Arche.Lessons.Next.N2Obey.TriangleCounts

/-!
# When the orders of `a`, `b` and `ab` leave a finite group

The theorem grp.obey.three-orders. The matrices and Steps 1 to 4 are in `ThreeOrders.lean`, the coset
tables and Step 5 in `TriangleCounts.lean`.
-/

namespace Arche.Lessons.Next.N2Obey.TraceOfCommutator
open ThreeOrders TriangleCounts Matrix

/-- The remark on `l = 2`, `m = 3`: the trace of the commutator is `4 cos² (π/n) - 1`. -/
lemma trace23 (n : ℕ) : (C 2 3 n).1.trace = ((4 * Real.cos (Real.pi / n) ^ 2 - 1 : ℝ) : ℂ) := by
  rw [trace_C_real]
  push_cast [Real.cos_pi_div_two, Real.cos_pi_div_three]
  ring

/-- The third decimal of `4 cos² (π/7) - 1`. -/
lemma seven : 2.246 < 4 * Real.cos (Real.pi / 7) ^ 2 - 1 ∧ 4 * Real.cos (Real.pi / 7) ^ 2 - 1 < 2.247 := by
  have pi := Real.pi_pos
  have big : √3 / 2 < Real.cos (Real.pi / 7) := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith) (by linarith)
  have e : Real.cos (4 * (Real.pi / 7)) = -Real.cos (3 * (Real.pi / 7)) := by
    rw [← Real.cos_pi_sub]; ring_nf
  rw [show 4 * (Real.pi / 7) = 2 * (2 * (Real.pi / 7)) by ring, Real.cos_two_mul, Real.cos_two_mul,
    Real.cos_three_mul] at e
  generalize Real.cos (Real.pi / 7) = c at *
  have s0 := Real.sqrt_nonneg 3
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have c0 : 0 < c := by linarith
  have u3 : 3 < 4 * c ^ 2 := by nlinarith
  have f : 2 * c * (4 * c ^ 2 - 2) = 4 * c ^ 2 - 1 := by
    have : (c + 1) * (2 * c * (4 * c ^ 2 - 2) - (4 * c ^ 2 - 1)) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have g : 4 * c ^ 2 * (4 * c ^ 2 - 2) ^ 2 = (4 * c ^ 2 - 1) ^ 2 := by rw [← f]; ring
  generalize 4 * c ^ 2 = u at *
  constructor
  · by_contra h
    nlinarith [mul_nonneg (show 0 ≤ u - 3 by linarith) (show 0 ≤ 3.246 - u by linarith),
      mul_nonneg (mul_nonneg (show 0 ≤ u - 3 by linarith) (show 0 ≤ 3.246 - u by linarith))
        (show 0 ≤ u by linarith)]
  · by_contra h
    nlinarith [mul_nonneg (show 0 ≤ u - 3.247 by linarith) (show 0 ≤ u - 3 by linarith),
      mul_nonneg (mul_nonneg (show 0 ≤ u - 3.247 by linarith) (show 0 ≤ u - 3 by linarith))
        (show 0 ≤ u by linarith)]

/-- The values of `4 cos² (π/n) - 1` for `n = 2, …, 7`. -/
lemma values : let τ := fun n : ℕ => 4 * Real.cos (Real.pi / n) ^ 2 - 1
    τ 2 = -1 ∧ τ 3 = 0 ∧ τ 4 = 1 ∧ τ 5 = (1 + √5) / 2 ∧ τ 6 = 2 ∧ 2.246 < τ 7 ∧ τ 7 < 2.247 := by
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have s5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast
  · rw [Real.cos_pi_div_two]; norm_num
  · rw [Real.cos_pi_div_three]; norm_num
  · rw [Real.cos_pi_div_four]; linear_combination s2
  · rw [Real.cos_pi_div_five]; linear_combination s5 / 4
  · rw [Real.cos_pi_div_six]; linear_combination s3
  · exact seven.1
  · exact seven.2

/-- grp.obey.three-orders.proof. For `l, m, n ≥ 2` and `T = ⟨a, b | a ^ l, b ^ m, (a b) ^ n⟩`:
(a) the elements `a`, `b`, `ab` have exactly the orders `l`, `m`, `n`;
(b) if `1/l + 1/m + 1/n ≤ 1`, then `a b a⁻¹ b⁻¹` has infinite order, and `T` is infinite;
(c) if `1/l + 1/m + 1/n > 1`, then `T` is finite.
Then the case of the orders `2, 3, n`: the numbers of elements; matrices for `a` and `b` up to sign
whose commutator has the trace `4 cos² (π/n) - 1`; the values of this number for `n = 2, …, 7`; and the
powers of a matrix with the determinant `1` and a real trace from `2` on, if it is not the identity,
never come back to `1` or `-1`. -/
theorem three_orders :
    (∀ l m n : ℕ, 2 ≤ l → 2 ≤ m → 2 ≤ n →
      (orderOf (a l m n) = l ∧ orderOf (b l m n) = m ∧ orderOf (a l m n * b l m n) = n) ∧
      ((1 / l + 1 / m + 1 / n : ℚ) ≤ 1 →
        ¬ IsOfFinOrder (a l m n * b l m n * (a l m n)⁻¹ * (b l m n)⁻¹) ∧ Infinite (T l m n)) ∧
      ((1 / l + 1 / m + 1 / n : ℚ) > 1 → Finite (T l m n))) ∧
    (Nat.card (T 2 3 2) = 6 ∧ Nat.card (T 2 3 3) = 12 ∧ Nat.card (T 2 3 4) = 24 ∧
      Nat.card (T 2 3 5) = 60 ∧ ∀ n, 6 ≤ n → Infinite (T 2 3 n)) ∧
    (∀ n, 2 ≤ n → ∃ (X Y : SpecialLinearGroup (Fin 2) ℂ) (f : T 2 3 n →* PSL),
      f (a 2 3 n) = pm X ∧ f (b 2 3 n) = pm Y ∧
      orderOf (pm X) = 2 ∧ orderOf (pm Y) = 3 ∧ orderOf (pm (X * Y)) = n ∧
      (X * Y * X⁻¹ * Y⁻¹).1.trace = ((4 * Real.cos (Real.pi / n) ^ 2 - 1 : ℝ) : ℂ)) ∧
    (let τ := fun n : ℕ => 4 * Real.cos (Real.pi / n) ^ 2 - 1;
      τ 2 = -1 ∧ τ 3 = 0 ∧ τ 4 = 1 ∧ τ 5 = (1 + √5) / 2 ∧ τ 6 = 2 ∧ 2.246 < τ 7 ∧ τ 7 < 2.247) ∧
    (∀ (X : SpecialLinearGroup (Fin 2) ℂ) (t : ℝ), X.1.trace = t → 2 ≤ t → X ≠ 1 →
      ∀ k, 1 ≤ k → X ^ k ≠ 1 ∧ X ^ k ≠ -1) := by
  refine ⟨fun l m n hl hm hn => ⟨orders hl hm hn, commutator_infinite hl hm hn,
    finite_triangle hl hm hn⟩, ⟨count232, count233, count234, count235, fun n hn => ?_⟩,
    fun n hn => ?_, values, fun X t ht h2 h1 k hk => ?_⟩
  · refine (commutator_infinite le_rfl (by norm_num) (by omega) ?_).2
    have : (1 / n : ℚ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    push_cast; linarith
  · exact ⟨A 2, B 3 n, toPSL le_rfl (by norm_num) hn, toGroup_a .., toGroup_b ..,
      pm_order (A_order le_rfl), pm_order (B_order n (by norm_num)), pm_order (AB_order 2 3 hn),
      trace23 n⟩
  · obtain ⟨p, q⟩ := never_back X.2 ht h2 (fun h => h1 (Subtype.ext h)) hk
    exact ⟨fun h => p (by simpa using congrArg Subtype.val h),
      fun h => q (by simpa using congrArg Subtype.val h)⟩

end Arche.Lessons.Next.N2Obey.TraceOfCommutator
