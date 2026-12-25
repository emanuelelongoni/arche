import Arche.Developments.StepThatVanished.Basic
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false

/-!
Certificate for the claim `m9` of `dev.ana.linearise.derivative.step-that-vanished`, the problem
"Chords in a table".
-/

namespace Arche.Developments.StepThatVanished.Claim9

open Finset Matrix
open Arche.Lessons.First.W5Linearise Arche.Lessons.First.W5Linearise.Basic
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)

/-- The sum `∑ AʲHA^(m-1-j)` over `j < m`. -/
def turns {R : Type*} [Ring R] (m : ℕ) (A H : R) : R := ∑ j ∈ range m, A ^ j * H * A ^ (m - 1 - j)

/-- Part 1 in a normed algebra, by induction with the product rule for `Xᵐ · X`. -/
theorem power {𝕜 E : Type*} [RCLike 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] {m : ℕ} (hm : 1 ≤ m)
    (A : E) : ∃ L : E →L[𝕜] E, (∀ H, L H = turns m A H) ∧
      IsDerivOn 𝕜 Set.univ (fun X : E => X ^ m) A L := by
  have hid := StepThatVanished.Basic.id_deriv (𝕜 := 𝕜) (U := Set.univ) (a := A)
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨ContinuousLinearMap.id 𝕜 E, fun H => by simp [turns], ?_⟩
    simpa only [pow_one] using hid
  | succ m hm ih =>
    obtain ⟨L, hL, h⟩ := ih
    obtain ⟨D, hD, h'⟩ := StepThatVanished.Basic.mul_deriv h hid
    refine ⟨D, fun H => ?_, ?_⟩
    · rw [hD, hL, turns, turns, sum_range_succ, sum_mul]
      congr 1
      · refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        rw [mul_assoc _ _ A, ← pow_succ]
        congr 2
        omega
      · simp
    · simpa only [pow_succ] using h'

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- Part 1 for the square matrices with any norm. -/
theorem power_matrix {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (hm : 1 ≤ m)
    {N : Matrix (Fin n) (Fin n) 𝕜 → ℝ} (hN : IsNorm 𝕜 N) (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜,
      (∀ H, L H = turns m A H) ∧ IsDerivFor N N Set.univ (fun X => X ^ m) A L := by
  obtain ⟨L, hL, h⟩ := power (𝕜 := 𝕜) hm A
  exact ⟨L, hL, StepThatVanished.Basic.deriv_any_norm hN h⟩

section
variable {K : Type*} [Field K] {n : ℕ}

/-- Part 2: row `i` is multiplied by `a_i ^ j`, and column `k` by `a_k ^ (m - 1 - j)`. -/
theorem entry (m : ℕ) (a : Fin n → K) (H : Matrix (Fin n) (Fin n) K) (i k : Fin n) :
    turns m (diagonal a) H i k = H i k * ∑ j ∈ range m, a i ^ j * a k ^ (m - 1 - j) := by
  rw [turns, Matrix.sum_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diagonal_pow, diagonal_pow, mul_diagonal, diagonal_mul, Pi.pow_apply, Pi.pow_apply]
  ring

/-- The number for `b = c`. -/
theorem number_eq (m : ℕ) (b : K) : ∑ j ∈ range m, b ^ j * b ^ (m - 1 - j) = m * b ^ (m - 1) := by
  rw [sum_congr rfl fun j hj => ?_, sum_const, card_range, nsmul_eq_mul]
  have := mem_range.1 hj
  rw [← pow_add]
  congr 1
  omega

/-- The number for `b ≠ c`. -/
theorem number_ne (m : ℕ) {b c : K} (h : b ≠ c) :
    ∑ j ∈ range m, b ^ j * c ^ (m - 1 - j) = (b ^ m - c ^ m) / (b - c) := by
  rw [eq_div_iff (sub_ne_zero.mpr h), (Commute.all b c).geom_sum₂_mul]

/-- Part 4: squaring takes some step `H ≠ 0` to `0` exactly if `a_i + a_k = 0` for some `i`, `k`. -/
theorem vanishes (a : Fin n → K) :
    (∃ H, H ≠ 0 ∧ turns 2 (diagonal a) H = 0) ↔ ∃ i k, a i + a k = 0 := by
  have two : ∀ H i k, turns 2 (diagonal a) H i k = H i k * (a i + a k) := fun H i k => by
    rw [entry]
    simp [sum_range_succ, add_comm]
  constructor
  · rintro ⟨H, hH, h⟩
    by_contra! hne
    refine hH (Matrix.ext fun i k => ?_)
    have := two H i k
    rw [h, Matrix.zero_apply] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (hne i k)
  · rintro ⟨i, k, h⟩
    refine ⟨Matrix.single i k 1, fun h0 => ?_, Matrix.ext fun i' k' => ?_⟩
    · have := congrFun (congrFun h0 i) k
      simp at this
    · rw [two, Matrix.zero_apply]
      by_cases hik : i = i' ∧ k = k'
      · rw [← hik.1, ← hik.2, h, mul_zero]
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ hik, zero_mul]

end

/-- The claim `m9`, for real or complex matrices. -/
theorem certificate (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    -- 1. the derivative of `Xᵐ`, for any norm on the matrices
    (∀ m : ℕ, 1 ≤ m → ∀ N : Matrix (Fin n) (Fin n) 𝕜 → ℝ, IsNorm 𝕜 N →
      ∀ A : Matrix (Fin n) (Fin n) 𝕜,
        ∃ L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜,
          (∀ H, L H = ∑ j ∈ range m, A ^ j * H * A ^ (m - 1 - j)) ∧
          IsDerivFor N N Set.univ (fun X => X ^ m) A L) ∧
    -- 2. its entries for a diagonal matrix
    (∀ m : ℕ, 1 ≤ m → ∀ (a : Fin n → 𝕜) (H : Matrix (Fin n) (Fin n) 𝕜) (i k : Fin n),
      (a i = a k → (∑ j ∈ range m, diagonal a ^ j * H * diagonal a ^ (m - 1 - j)) i k =
        H i k * (m * a i ^ (m - 1))) ∧
      (a i ≠ a k → (∑ j ∈ range m, diagonal a ^ j * H * diagonal a ^ (m - 1 - j)) i k =
        H i k * ((a i ^ m - a k ^ m) / (a i - a k)))) ∧
    -- 4. for `m = 2` the derivative takes some step `H ≠ 0` to 0 exactly if `a_i + a_k = 0`
    (∀ a : Fin n → 𝕜, (∃ H : Matrix (Fin n) (Fin n) 𝕜, H ≠ 0 ∧
      ∑ j ∈ range 2, diagonal a ^ j * H * diagonal a ^ (2 - 1 - j) = 0) ↔
        ∃ i k, a i + a k = 0) := by
  refine ⟨fun m hm N hN A => power_matrix hm hN A, fun m _ a H i k => ⟨fun h => ?_, fun h => ?_⟩,
    vanishes⟩
  · refine (entry m a H i k).trans ?_
    rw [← h, number_eq]
  · exact (entry m a H i k).trans (by rw [number_ne m h])

end Arche.Developments.StepThatVanished.Claim9
