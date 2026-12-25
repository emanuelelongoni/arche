import Arche.Lessons.First.W7Extensions.Multiplication
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic

/-! What the norm tells about the integers of a number field. An element of `K` lies in the ring
of integers if it is integral over `ℤ`; norm and trace are the determinant and the trace of the
matrix `M_α` in any basis of `K` over `ℚ`. Mathlib's results on `Algebra.norm` are not used. -/

namespace Arche.Lessons.First.W8Whole.NormIntegral

open Polynomial Module
open Arche.Lessons.First.W7Extensions.Multiplication (mat multiplication)

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Basis ι ℚ K)

/-- `χ_α` is a power of `m` with a positive exponent. -/
theorem power (α : K) : ∃ k, 0 < k ∧ (mat b α).charpoly = minpoly ℚ α ^ k := by
  obtain ⟨dvd, h⟩ := (multiplication b).2.2 α
  exact ⟨_, Nat.div_pos (Nat.le_of_dvd finrank_pos dvd)
    (minpoly.natDegree_pos (IsIntegral.of_finite ℚ α)), h⟩

/-- `α` is a root of `χ_α`. -/
theorem root (α : K) : aeval α (mat b α).charpoly = 0 := by
  obtain ⟨k, hk, h⟩ := power b α
  rw [h, map_pow, minpoly.aeval, zero_pow hk.ne']

/-- Step 1. `α` is an algebraic integer exactly if all coefficients of `χ_α` are integers. -/
theorem step1 (α : K) :
    IsIntegral ℤ α ↔ ∀ i, ∃ z : ℤ, (mat b α).charpoly.coeff i = z := by
  constructor
  · intro h i
    obtain ⟨k, -, hk⟩ := power b α
    refine ⟨(minpoly ℤ α ^ k).coeff i, ?_⟩
    rw [hk, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h, ← Polynomial.map_pow, coeff_map]
    rfl
  · intro h
    have lifts : (mat b α).charpoly ∈ Polynomial.lifts (algebraMap ℤ ℚ) := by
      rw [lifts_iff_coeff_lifts]
      intro i
      obtain ⟨z, hz⟩ := h i
      exact ⟨z, hz.symm⟩
    obtain ⟨q, hq, -, monic⟩ :=
      lifts_and_natDegree_eq_and_monic lifts (Matrix.charpoly_monic _)
    refine ⟨q, monic, ?_⟩
    rw [← aeval_def, ← aeval_map_algebraMap ℚ, hq, root]

/-- The constant term of `χ_α` is `(-1)^n N(α)`. -/
theorem constant (α : K) :
    (mat b α).charpoly.coeff 0 = (-1) ^ Fintype.card ι * (mat b α).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, ← mul_assoc, ← mul_pow]
  simp

theorem norm_integer (α : K) (h : IsIntegral ℤ α) : ∃ z : ℤ, (mat b α).det = z := by
  obtain ⟨z, hz⟩ := (step1 b α).mp h 0
  exact ⟨(-1) ^ Fintype.card ι * z, by rw [Matrix.det_eq_sign_charpoly_coeff, hz]; push_cast; rfl⟩

theorem trace_integer (α : K) (h : IsIntegral ℤ α) : ∃ z : ℤ, (mat b α).trace = z := by
  have : Nonempty ι := b.index_nonempty
  obtain ⟨z, hz⟩ := (step1 b α).mp h (Fintype.card ι - 1)
  exact ⟨-z, by rw [Matrix.trace_eq_neg_charpoly_coeff, hz]; push_cast; rfl⟩

/-- Step 1, last part. In degree `2` the coefficients other than the first are `-Tr(α)` and
`N(α)`. -/
theorem quadratic (two : finrank ℚ K = 2) (α : K) (hN : ∃ z : ℤ, (mat b α).det = z)
    (hT : ∃ z : ℤ, (mat b α).trace = z) : IsIntegral ℤ α := by
  have card : Fintype.card ι = 2 := (finrank_eq_card_basis b).symm.trans two
  have : Nonempty ι := b.index_nonempty
  obtain ⟨N, hN⟩ := hN
  obtain ⟨T, hT⟩ := hT
  have deg : (mat b α).charpoly.natDegree = 2 := (Matrix.charpoly_natDegree_eq_dim _).trans card
  rw [step1 b]
  intro i
  match i with
  | 0 => exact ⟨N, by rw [constant, card, hN]; norm_num⟩
  | 1 =>
    have t := Matrix.trace_eq_neg_charpoly_coeff (mat b α)
    rw [card, hT] at t
    exact ⟨-T, by push_cast; rw [t, neg_neg]⟩
  | 2 =>
    have lead := (Matrix.charpoly_monic (mat b α)).coeff_natDegree
    rw [deg] at lead
    exact ⟨1, by rw [lead]; norm_num⟩
  | i + 3 => exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; norm_num⟩

/-- Step 2. `N(α) = α β` with an algebraic integer `β`, which is up to the sign the bracket
`α^(n-1) + c_(n-1) α^(n-2) + ⋯ + c_1`. -/
theorem step2 (α : K) (h : IsIntegral ℤ α) :
    ∃ β : K, IsIntegral ℤ β ∧ ((mat b α).det : K) = α * β := by
  set c := (mat b α).charpoly.coeff with hc
  let B : K := ∑ i ∈ Finset.range (Fintype.card ι), (c (i + 1) : K) * α ^ i
  -- `0 = χ_α(α) = α B + c_0`
  have zero : α * B + (c 0 : K) = 0 := by
    have := root b α
    rw [aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Finset.sum_range_succ'] at this
    simp only [Rat.smul_def, pow_zero, mul_one] at this
    rw [← this, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
  have whole : IsIntegral ℤ B := by
    refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ (h.pow i)
    obtain ⟨z, hz⟩ := (step1 b α).mp h (i + 1)
    rw [hc, hz, Rat.cast_intCast]
    exact isIntegral_algebraMap (R := ℤ) (x := z)
  have sign : ((mat b α).det : K) = (-1) ^ Fintype.card ι * (c 0 : K) := by
    rw [Matrix.det_eq_sign_charpoly_coeff]; push_cast; rfl
  have value : (c 0 : K) = -(α * B) := eq_neg_of_add_eq_zero_right zero
  rcases neg_one_pow_eq_or K (Fintype.card ι) with e | e
  · exact ⟨-B, whole.neg, by rw [sign, e, value]; ring⟩
  · exact ⟨B, whole, by rw [sign, e, value]; ring⟩

/-- Step 3. The units of the ring of integers are its elements of norm `±1`. -/
theorem step3 (α : K) (h : IsIntegral ℤ α) :
    (∃ β : K, IsIntegral ℤ β ∧ α * β = 1) ↔ (mat b α).det = 1 ∨ (mat b α).det = -1 := by
  constructor
  · rintro ⟨β, hβ, one⟩
    obtain ⟨x, hx⟩ := norm_integer b α h
    obtain ⟨y, hy⟩ := norm_integer b β hβ
    have unit : mat b (1 : K) = 1 := by simpa using (multiplication b).1.2.2.1 1
    have product : (mat b α).det * (mat b β).det = 1 := by
      rw [← Matrix.det_mul, ← (multiplication b).1.2.1, one, unit, Matrix.det_one]
    rw [hx, hy] at product
    have : x * y = 1 := by exact_mod_cast product
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with e | e
    · exact Or.inl (by rw [hx, e]; norm_num)
    · exact Or.inr (by rw [hx, e]; norm_num)
  · intro hN
    obtain ⟨β, hβ, e⟩ := step2 b α h
    rcases hN with hN | hN
    · exact ⟨β, hβ, by rw [← e, hN, Rat.cast_one]⟩
    · exact ⟨-β, hβ.neg, by rw [mul_neg, ← e, hN]; norm_num⟩

/-- `nt.whole.norm-integral.proof`. All three parts, for the matrix of `α` in any basis. -/
theorem norm_integral (α : K) :
    -- (a)
    ((IsIntegral ℤ α ↔ ∀ i, ∃ z : ℤ, (mat b α).charpoly.coeff i = z) ∧
      (IsIntegral ℤ α → (∃ z : ℤ, (mat b α).det = z) ∧ ∃ z : ℤ, (mat b α).trace = z) ∧
      (finrank ℚ K = 2 → (∃ z : ℤ, (mat b α).det = z) → (∃ z : ℤ, (mat b α).trace = z) →
        IsIntegral ℤ α)) ∧
    -- (b)
    (IsIntegral ℤ α → ∃ β : K, IsIntegral ℤ β ∧ ((mat b α).det : K) = α * β) ∧
    -- (c)
    (IsIntegral ℤ α → ((∃ β : K, IsIntegral ℤ β ∧ α * β = 1) ↔
      (mat b α).det = 1 ∨ (mat b α).det = -1)) :=
  ⟨⟨step1 b α, fun h => ⟨norm_integer b α h, trace_integer b α h⟩,
    fun two => quadratic b two α⟩, step2 b α, step3 b α⟩

end Arche.Lessons.First.W8Whole.NormIntegral
