import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `ana.plane.roots-of-unity.proof`.

`Ω n` is the finite set of the complex numbers `ω` with `ω ^ n = 1`. A polynomial of degree less
than `n` is a `p : ℂ[X]` with `p.degree < n`, so `p = 0` is allowed.
-/

namespace Arche.Lessons.Next.CxPlane.RootsOfUnity

open Complex ComplexConjugate Polynomial Finset

/-- The set of the complex numbers `ω` with `ω ^ n = 1`, for `n ≥ 1`. -/
noncomputable def Ω (n : ℕ) : Finset ℂ := nthRootsFinset n (1 : ℂ)

theorem mem_Ω {n : ℕ} (hn : 0 < n) (ω : ℂ) : ω ∈ Ω n ↔ ω ^ n = 1 := mem_nthRootsFinset hn 1

/-- There are `n` corners. -/
theorem card_Ω {n : ℕ} (hn : 0 < n) : (Ω n).card = n :=
  (isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset

/-- A corner is not `0`. -/
theorem ne_zero {n : ℕ} (hn : 0 < n) {ω : ℂ} (h : ω ∈ Ω n) : ω ≠ 0 := by
  rintro rfl
  rw [mem_Ω hn, zero_pow hn.ne'] at h
  exact zero_ne_one h

/-- For a corner the conjugate is the inverse. -/
theorem conj_eq {n : ℕ} (hn : 0 < n) {ω : ℂ} (h : ω ∈ Ω n) : conj ω = ω⁻¹ := by
  have h₁ : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one ((mem_Ω hn ω).1 h) hn.ne'
  rw [inv_def, normSq_eq_norm_sq, h₁]
  simp

/-- Step 1: multiplication by `ζ = e^{2πi/n}` permutes the corners, so the sum of the `m`-th
powers does not change if it is multiplied by `ζ ^ m ≠ 1`. -/
theorem sum_zpow {n : ℕ} (hn : 0 < n) {m : ℤ} (h₀ : 0 < |m|) (h₁ : |m| < n) :
    ∑ ω ∈ Ω n, ω ^ m = 0 := by
  have hζ : IsPrimitiveRoot (exp (2 * Real.pi * I / n)) n := isPrimitiveRoot_exp n hn.ne'
  set ζ : ℂ := exp (2 * Real.pi * I / n)
  have hz : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have perm : ∑ ω ∈ Ω n, (ζ * ω) ^ m = ∑ ω ∈ Ω n, ω ^ m := by
    refine sum_nbij' (fun ω => ζ * ω) (fun ω => ζ⁻¹ * ω) ?_ ?_ ?_ ?_ ?_
    · intro ω h
      rw [mem_Ω hn] at h ⊢
      rw [mul_pow, hζ.pow_eq_one, h, one_mul]
    · intro ω h
      rw [mem_Ω hn] at h ⊢
      rw [mul_pow, inv_pow, hζ.pow_eq_one, h, inv_one, one_mul]
    · exact fun ω _ => inv_mul_cancel_left₀ hz ω
    · exact fun ω _ => mul_inv_cancel_left₀ hz ω
    · exact fun ω _ => rfl
  simp_rw [mul_zpow] at perm
  rw [← mul_sum] at perm
  have hne : ζ ^ m ≠ 1 := by
    intro e
    have hd := Int.eq_zero_of_abs_lt_dvd ((hζ.zpow_eq_one_iff_dvd m).1 e) h₁
    simp [hd] at h₀
  have : (ζ ^ m - 1) * ∑ ω ∈ Ω n, ω ^ m = 0 := by rw [sub_mul, one_mul, perm, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

/-- The case `m = 0` of step 1. -/
theorem sum_zpow_zero {n : ℕ} (hn : 0 < n) : ∑ ω ∈ Ω n, ω ^ (0 : ℤ) = n := by
  simp [card_Ω hn]

/-- Step 2: only the terms with `j = k` remain. -/
theorem formula {n : ℕ} (hn : 0 < n) {p : ℂ[X]} (hp : p.degree < n) (z : ℂ) :
    p.eval z = 1 / n * ∑ ω ∈ Ω n, p.eval ω * ∑ k ∈ range n, (z * conj ω) ^ k := by
  have hnat : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have ev : ∀ w : ℂ, p.eval w = ∑ j ∈ range n, p.coeff j * w ^ j := by
    intro w
    by_cases h : p = 0
    · simp [h]
    · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).2 hp) w
  have key : ∑ ω ∈ Ω n, p.eval ω * ∑ k ∈ range n, (z * conj ω) ^ k =
      ∑ k ∈ range n, z ^ k * ∑ j ∈ range n, p.coeff j * ∑ ω ∈ Ω n, ω ^ ((j : ℤ) - k) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ω h => ?_
    rw [ev, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [conj_eq hn h, zpow_sub₀ (ne_zero hn h), zpow_natCast, zpow_natCast, mul_pow, inv_pow]
    ring
  have diag : ∀ k ∈ range n,
      ∑ j ∈ range n, p.coeff j * ∑ ω ∈ Ω n, ω ^ ((j : ℤ) - k) = p.coeff k * n := by
    intro k hk
    rw [sum_eq_single_of_mem k hk, sub_self, sum_zpow_zero hn]
    intro j hj hjk
    rw [mem_range] at hj hk
    rw [sum_zpow hn (abs_pos.2 (by omega)) (abs_lt.2 (by omega)), mul_zero]
  rw [key, sum_congr rfl fun k hk => by rw [diag k hk], ev, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  field_simp

/-- `ana.plane.roots-of-unity` with the first step of its proof. -/
theorem rootsOfUnity (n : ℕ) (hn : 1 ≤ n) :
    -- the set `Ω` has `n` elements
    (∀ ω : ℂ, ω ∈ Ω n ↔ ω ^ n = 1) ∧ (Ω n).card = n ∧
    -- step 1
    (∀ m : ℤ, 0 < |m| → |m| < n → ∑ ω ∈ Ω n, ω ^ m = 0) ∧
    -- the formula
    (∀ p : ℂ[X], p.degree < n → ∀ z : ℂ,
      p.eval z = 1 / n * ∑ ω ∈ Ω n, p.eval ω * ∑ k ∈ range n, (z * conj ω) ^ k) ∧
    -- the value at the centre is the average
    (∀ p : ℂ[X], p.degree < n → p.eval 0 = 1 / n * ∑ ω ∈ Ω n, p.eval ω) ∧
    -- the bracket as a quotient
    ∀ z : ℂ, z ∉ Ω n → ∀ ω ∈ Ω n, 1 - z * conj ω ≠ 0 ∧
      ∑ k ∈ range n, (z * conj ω) ^ k = (1 - z ^ n) / (1 - z * conj ω) := by
  refine ⟨mem_Ω hn, card_Ω hn, fun m => sum_zpow hn, fun p hp z => formula hn hp z,
    fun p hp => ?_, fun z hz ω h => ?_⟩
  · rw [formula hn hp 0]
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    have : ∑ k ∈ range n, ((0 : ℂ) * conj ω) ^ k = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_range.2 hn)]
      · simp
      · intro k _ hk
        rw [zero_mul, zero_pow hk]
    rw [this, mul_one]
  · have hc := conj_eq hn h
    have h₀ := ne_zero hn h
    have h₁ : z * conj ω ≠ 1 := by
      intro e
      rw [hc, mul_inv_eq_one₀ h₀] at e
      exact hz (e ▸ h)
    have h₂ : (z * conj ω) ^ n = z ^ n := by
      rw [hc, mul_pow, inv_pow, (mem_Ω hn ω).1 h, inv_one, mul_one]
    refine ⟨sub_ne_zero.2 h₁.symm, ?_⟩
    rw [geom_sum_eq h₁, h₂, ← neg_div_neg_eq, neg_sub, neg_sub]

end Arche.Lessons.Next.CxPlane.RootsOfUnity
