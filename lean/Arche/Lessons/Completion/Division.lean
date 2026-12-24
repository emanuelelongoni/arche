import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Arche.Lessons.Completion.Limits

/-!
# Division by a power series over a complete local ring
-/

namespace Arche.Lessons.Completion.Division

open PowerSeries IsLocalRing

variable {R : Type*} [CommRing R]

/-- `τ h` is the part of `h` from `X ^ n` on, divided by `X ^ n`. -/
noncomputable def tail (n : ℕ) : R⟦X⟧ →+ R⟦X⟧ where
  toFun h := PowerSeries.mk fun i => coeff (i + n) h
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

@[simp] theorem coeff_tail (n i : ℕ) (h : R⟦X⟧) : coeff i (tail n h) = coeff (i + n) h := by
  simp [tail]

theorem tail_X_pow_mul (n : ℕ) (h : R⟦X⟧) : tail n (X ^ n * h) = h := by
  ext i; simp [coeff_X_pow_mul]

/-- `h` is its terms of degree less than `n` plus `X ^ n * τ h`. -/
theorem eq_trunc_add (n : ℕ) (h : R⟦X⟧) : h = (trunc n h : R⟦X⟧) + X ^ n * tail n h := by
  ext i
  rw [map_add, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul']
  rcases lt_or_ge i n with hi | hi
  · simp [hi, not_le.mpr hi]
  · simp [hi, not_lt.mpr hi, Nat.sub_add_cancel hi]

/-- `τ h = 0` exactly if `h` is a polynomial of degree less than `n`. -/
theorem tail_eq_zero_iff (n : ℕ) (h : R⟦X⟧) :
    tail n h = 0 ↔ ∃ r : Polynomial R, r.degree < n ∧ (r : R⟦X⟧) = h := by
  constructor
  · intro h0
    refine ⟨trunc n h, degree_trunc_lt h n, ?_⟩
    conv_rhs => rw [eq_trunc_add n h, h0, mul_zero, add_zero]
  · rintro ⟨r, hr, rfl⟩
    ext i
    rw [coeff_tail, Polynomial.coeff_coe, map_zero]
    exact Polynomial.coeff_eq_zero_of_degree_lt (hr.trans_le (by exact_mod_cast Nat.le_add_left n i))

/-- `A_k` for `J = 𝔪 ^ k`: the series with all coefficients in the ideal `J`. -/
def small (J : Ideal R) : Ideal R⟦X⟧ where
  carrier := {h | ∀ i, coeff i h ∈ J}
  zero_mem' i := by simp
  add_mem' ha hb i := by rw [map_add]; exact J.add_mem (ha i) (hb i)
  smul_mem' c h hh i := by
    rw [smul_eq_mul, coeff_mul]
    exact J.sum_mem fun p _ => J.mul_mem_left _ (hh _)

theorem mem_small {J : Ideal R} {h : R⟦X⟧} : h ∈ small J ↔ ∀ i, coeff i h ∈ J := Iff.rfl

theorem mul_mem_small {J K : Ideal R} {a b : R⟦X⟧} (ha : a ∈ small J) (hb : b ∈ small K) :
    a * b ∈ small (J * K) := fun i => by
  rw [coeff_mul]
  exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_mul (ha _) (hb _)

theorem tail_mem_small {J : Ideal R} (n : ℕ) {a : R⟦X⟧} (ha : a ∈ small J) :
    tail n a ∈ small J := fun i => by rw [coeff_tail]; exact ha _

/-- Step 2. If an additive `φ` sends `A_k` into `A_{k+1}` for every `k`, then `z + φ z = y` has
exactly one solution. -/
theorem existsUnique_solution {I : Ideal R} [IsAdicComplete I R] (φ : R⟦X⟧ →+ R⟦X⟧)
    (hφ : ∀ k z, z ∈ small (I ^ k) → φ z ∈ small (I ^ (k + 1))) (y : R⟦X⟧) :
    ∃! z, z + φ z = y := by
  have hzero : ∀ w : R⟦X⟧, (∀ k, w ∈ small (I ^ k)) → w = 0 := fun w hw => by
    ext i
    exact Limits.eq_zero (I := I) fun k => hw k i
  have hit : ∀ k, φ^[k] y ∈ small (I ^ k) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact hφ k _ ih
  -- the series converges in every coefficient
  have hterm : ∀ k, (-1) ^ k * φ^[k] y ∈ small (I ^ k) := fun k => Ideal.mul_mem_left _ _ (hit k)
  choose c hc using fun i => Limits.exists_sum (I := I)
    (fun k => coeff i ((-1) ^ k * φ^[k] y)) (fun k => hterm k i)
  let z : R⟦X⟧ := PowerSeries.mk c
  let zN : ℕ → R⟦X⟧ := fun N => ∑ k ∈ Finset.range N, (-1) ^ k * φ^[k] y
  have hz : ∀ N, z - zN N ∈ small (I ^ N) := fun N i => by
    simpa [z, zN, map_sum] using hc i N
  have hpart : ∀ N, zN N + φ (zN N) - y = -((-1) ^ N * φ^[N] y) := by
    intro N
    induction N with
    | zero => simp [zN]
    | succ N ih =>
      have h1 : zN (N + 1) = zN N + (-1) ^ N * φ^[N] y := Finset.sum_range_succ _ _
      have h2 : φ ((-1) ^ N * φ^[N] y) = (-1) ^ N * φ^[N + 1] y := by
        rw [Function.iterate_succ_apply']
        rcases neg_one_pow_eq_or R⟦X⟧ N with h | h <;> simp [h]
      rw [h1, map_add, h2, pow_succ]
      linear_combination ih
  have hz0 : z + φ z - y = 0 := by
    refine hzero _ fun N => ?_
    have e : z + φ z - y = (z - zN N) + φ (z - zN N) + (zN N + φ (zN N) - y) := by
      rw [map_sub]; ring
    rw [e, hpart]
    refine add_mem (add_mem (hz N) fun i => ?_) (neg_mem (hterm N))
    exact Ideal.pow_le_pow_right (Nat.le_succ N) (hφ N _ (hz N) i)
  refine ⟨z, sub_eq_zero.mp hz0, ?_⟩
  · intro z' hz'
    have hw : z' - z = -φ (z' - z) := by rw [map_sub]; linear_combination hz' - hz0
    refine sub_eq_zero.mp (hzero _ fun k => ?_)
    induction k with
    | zero => intro i; simp
    | succ k ih => rw [hw]; exact neg_mem (hφ k _ ih)

variable [IsLocalRing R]

omit [IsLocalRing R] in
/-- Step 1. With `f = P₀ + X ^ n * U`, the quotients `q` of `g` correspond to the solutions `z` of
`z + τ (z * U⁻¹ * P₀) = τ g` by `z = q * U`. -/
theorem tail_sub_eq_zero_iff {n : ℕ} {f V : R⟦X⟧} (hV : tail n f * V = 1) (g q : R⟦X⟧) :
    tail n (g - q * f) = 0 ↔
      q * tail n f + tail n (q * tail n f * V * (trunc n f : R⟦X⟧)) = tail n g := by
  have h1 : tail n (q * f) = tail n (q * (trunc n f : R⟦X⟧)) + q * tail n f := by
    conv_lhs => rw [eq_trunc_add n f, mul_add, map_add,
      show q * (X ^ n * tail n f) = X ^ n * (q * tail n f) by ring, tail_X_pow_mul]
  have h2 : q * tail n f * V * (trunc n f : R⟦X⟧) = q * (trunc n f : R⟦X⟧) := by
    linear_combination q * (trunc n f : R⟦X⟧) * hV
  rw [map_sub, h1, h2, sub_eq_zero, eq_comm, add_comm]

/-- `ring.completion.division`, proof `ring.completion.division.proof`: division by a series of
order `n` modulo the maximal ideal of a complete local ring. There is exactly one pair `(q, r)`. -/
theorem existsUnique_division [IsAdicComplete (maximalIdeal R) R] {n : ℕ} {f : R⟦X⟧}
    (hlt : ∀ i < n, coeff i f ∈ maximalIdeal R) (hn : coeff n f ∉ maximalIdeal R) (g : R⟦X⟧) :
    ∃! p : R⟦X⟧ × Polynomial R, g = p.1 * f + p.2 ∧ p.2.degree < n := by
  have hU : IsUnit (tail n f) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_tail, zero_add]
    simpa using hn
  obtain ⟨V, hV⟩ := hU.exists_right_inv
  have hP : (trunc n f : R⟦X⟧) ∈ small (maximalIdeal R) := fun i => by
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · exact hlt i h
    · exact zero_mem _
  let φ : R⟦X⟧ →+ R⟦X⟧ :=
    (tail n).comp ((AddMonoidHom.mulRight (trunc n f : R⟦X⟧)).comp (AddMonoidHom.mulRight V))
  have hφ : ∀ k z, z ∈ small (maximalIdeal R ^ k) → φ z ∈ small (maximalIdeal R ^ (k + 1)) := by
    intro k z hz
    rw [pow_succ]
    exact tail_mem_small n (mul_mem_small (Ideal.mul_mem_right V _ hz) hP)
  obtain ⟨z, hz, huniq⟩ := existsUnique_solution φ hφ (tail n g)
  have hzq : z * V * tail n f = z := by linear_combination z * hV
  obtain ⟨r, hr, hrg⟩ := (tail_eq_zero_iff n (g - z * V * f)).mp
    ((tail_sub_eq_zero_iff hV g (z * V)).mpr (by rw [hzq]; exact hz))
  refine ⟨(z * V, r), ⟨by rw [hrg]; ring, hr⟩, ?_⟩
  rintro ⟨q', r'⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  have h3 : tail n (g - q' * f) = 0 :=
    (tail_eq_zero_iff n _).mpr ⟨r', h2, by rw [h1]; ring⟩
  have h4 := huniq _ ((tail_sub_eq_zero_iff hV g q').mp h3)
  have h5 : q' = z * V := by linear_combination V * h4 - q' * hV
  refine Prod.ext h5 (Polynomial.coe_injective R ?_)
  dsimp only
  rw [hrg, ← h5, h1]; ring

omit [IsLocalRing R] in
/-- For `n = 0` the condition on the remainder means `r = 0`. -/
theorem degree_lt_zero_iff (r : Polynomial R) : r.degree < ((0 : ℕ) : WithBot ℕ) ↔ r = 0 := by
  rw [Nat.cast_zero, ← Polynomial.degree_eq_bot, Nat.WithBot.lt_zero_iff]

/-- If not all coefficients are in the maximal ideal, there is exactly one order `n`. -/
theorem existsUnique_order {f : R⟦X⟧} (hf : ∃ i, coeff i f ∉ maximalIdeal R) :
    ∃! n, (∀ i < n, coeff i f ∈ maximalIdeal R) ∧ coeff n f ∉ maximalIdeal R := by
  classical
  refine ⟨Nat.find hf, ⟨fun i hi => not_not.mp (Nat.find_min hf hi), Nat.find_spec hf⟩, ?_⟩
  rintro m ⟨h1, h2⟩
  exact ((Nat.find_eq_iff hf).mpr ⟨h2, fun i hi => not_not.mpr (h1 i hi)⟩).symm


end Arche.Lessons.Completion.Division
