import Mathlib.NumberTheory.Padics.Complex

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.ana.near.nested.nowhere-to-meet`, stated after the map of the
two proofs.

The field is `ℂ_[3]`, the completion of the algebraic closure of the 3-adic numbers. Take square
roots again and again, beginning with `-1`. Any two of these numbers have the distance 1.
-/

namespace Arche.Developments.NowhereToMeet.Claim5

open Filter Topology Finset

/-- In `ℂ_[3]` the number 2 has the size 1, and so have its powers. -/
theorem norm_two_pow (k : ℕ) : ‖((2 ^ k : ℕ) : ℂ_[3])‖ = 1 := by
  have h : ‖((2 ^ k : ℕ) : ℚ_[3])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact Nat.Coprime.pow_right k (by norm_num)
  have e := PadicComplex.norm_extends' 3 ((2 ^ k : ℕ) : ℚ_[3])
  rw [h] at e
  rw [← e]
  congr 1
  exact (map_natCast (algebraMap ℚ_[3] ℂ_[3]) _).symm

/-- A number `a ≠ 1` with `a ^ (2 ^ k) = 1` is not closer to 1 than 1. For otherwise the sum
`1 + a + a² + ⋯` with `2 ^ k` terms, which is 0, would be close to `2 ^ k`, which has the size 1. -/
theorem far {a : ℂ_[3]} {k : ℕ} (ha : a ^ 2 ^ k = 1) (h1 : a ≠ 1) : 1 ≤ ‖a - 1‖ := by
  have na : ‖a‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg a) (pow_ne_zero k two_ne_zero)).1
    (by rw [← norm_pow, ha, norm_one])
  have pow_le : ∀ i : ℕ, ‖a ^ i - 1‖ ≤ ‖a - 1‖ := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : a ^ (i + 1) - 1 = a * (a ^ i - 1) + (a - 1) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
      rwa [norm_mul, na, one_mul]
  have sum0 : ∑ i ∈ range (2 ^ k), a ^ i = 0 := by
    have := geom_sum_mul a (2 ^ k)
    rw [ha, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  have e : ∑ i ∈ range (2 ^ k), (a ^ i - 1) = -((2 ^ k : ℕ) : ℂ_[3]) := by
    rw [sum_sub_distrib, sum0, sum_const, card_range, nsmul_eq_mul, mul_one, zero_sub]
  rw [← norm_two_pow k, ← norm_neg, ← e]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => pow_le i

/-- Square roots of square roots, beginning with `-1`. -/
theorem roots : ∃ z : ℕ → ℂ_[3], ∀ k, z k ^ 2 ^ k = -1 := by
  choose r hr using fun a : ℂ_[3] => IsAlgClosed.exists_pow_nat_eq a two_pos
  refine ⟨fun k => r^[k] (-1), fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    beta_reduce at ih ⊢
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, hr, ih]

/-- The claim `m5`. The norm of a `NontriviallyNormedField` is an absolute value (`|ab| = |a||b|`
and the triangle inequality), and some number has a size above 1. -/
theorem certificate : ∃ (K : Type) (_ : NontriviallyNormedField K), CompleteSpace K ∧
    ∃ x : ℕ → K, (∀ n, ‖x n‖ ≤ 1) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ a, Tendsto (fun n => x (φ n)) atTop (𝓝 a) := by
  obtain ⟨z, hz⟩ := roots
  have nz : ∀ k, ‖z k‖ = 1 := fun k =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k two_ne_zero)).1
      (by rw [← norm_pow, hz, norm_neg, norm_one])
  have apart : ∀ j k, j < k → 1 ≤ dist (z j) (z k) := fun j k hjk => by
    have z0 : z k ≠ 0 := norm_ne_zero_iff.1 (by rw [nz]; exact one_ne_zero)
    have pj : z j ^ 2 ^ k = 1 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      rw [add_assoc, pow_add, pow_mul, hz]
      exact Even.neg_one_pow (Nat.even_pow.2 ⟨even_two, d.succ_ne_zero⟩)
    have two : (2 : ℂ_[3]) ≠ 0 := two_ne_zero
    have ne : z j / z k ≠ 1 := fun h => by
      have e : z j = z k := (div_eq_one_iff_eq z0).1 h
      rw [e, hz] at pj
      exact two (by linear_combination -pj)
    have root : (z j / z k) ^ 2 ^ (k + 1) = 1 := by
      rw [pow_succ, pow_mul, div_pow, pj, hz]
      norm_num
    have f := far root ne
    have e : z j - z k = z k * (z j / z k - 1) := by field_simp
    rwa [dist_eq_norm, e, norm_mul, nz, one_mul]
  refine ⟨ℂ_[3], inferInstance, inferInstance, z, fun n => (nz n).le, ?_⟩
  rintro φ hφ ⟨a, ha⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq 1 one_pos
  exact absurd (hN N le_rfl (N + 1) N.le_succ) (not_lt.2 (apart _ _ (hφ N.lt_succ_self)))

end Arche.Developments.NowhereToMeet.Claim5
