import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Powers of a matrix

Certificate for `x.ana.linearise.power.solution`. The space `M_n` with an operator norm is a normed
ring `E` over `ℝ` with `‖1‖ = 1`, together with a bijection `e` onto the `n` by `n` matrices that
keeps sums, products and multiples. So only the two properties of the norm are used that the exercise
names. Mathlib's derivative of a power is not used.
-/

namespace Arche.Lessons.First.W5Linearise.Powers

open Finset

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- The map `H ↦ ∑ AʲHA^(m-1-j)`, bounded. -/
noncomputable def D (m : ℕ) (A : E) : E →L[ℝ] E :=
  ∑ j ∈ range m, ContinuousLinearMap.mulLeftRight ℝ E (A ^ j) (A ^ (m - 1 - j))

theorem D_apply (m : ℕ) (A H : E) :
    D m A H = ∑ j ∈ range m, A ^ j * H * A ^ (m - 1 - j) := by
  simp [D, _root_.sum_apply]

/-- (a), by induction with the product rule for `f_{m+1}(A) = f_m(A) A`. -/
theorem derivative {m : ℕ} (hm : 1 ≤ m) (A : E) : HasFDerivAt (fun X : E => X ^ m) (D m A) A := by
  induction m, hm using Nat.le_induction with
  | base =>
    have : D 1 A = ContinuousLinearMap.id ℝ E := by ext H; simp [D_apply]
    simp only [pow_one, this]
    exact hasFDerivAt_id A
  | succ m hm ih =>
    have product := ih.mul' (hasFDerivAt_id (𝕜 := ℝ) A)
    have sum : D (m + 1) A = A ^ m • ContinuousLinearMap.id ℝ E + MulOpposite.op A • D m A := by
      ext H
      refine Eq.trans ?_ (add_comm (D m A H * A) (A ^ m * H))
      rw [D_apply, D_apply, sum_range_succ, sum_mul]
      congr 1
      · refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        rw [mul_assoc _ _ A, ← pow_succ]
        congr 2
        omega
      · simp
    rw [sum]
    exact product.congr_of_eventuallyEq (.of_forall fun X => pow_succ X m)

/-- The bound for the derivative at a matrix of length at most `r`. -/
theorem norm_D_le [NormOneClass E] {m : ℕ} (hm : 1 ≤ m) {r : ℝ} {X : E} (hX : ‖X‖ ≤ r) :
    ‖D m X‖ ≤ m * r ^ (m - 1) := by
  have hr : 0 ≤ r := (norm_nonneg X).trans hX
  have pow (k : ℕ) : ‖X ^ k‖ ≤ r ^ k :=
    (norm_pow_le X k).trans (pow_le_pow_left₀ (norm_nonneg X) hX k)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H => ?_
  rw [D_apply]
  calc _ ≤ ∑ j ∈ range m, r ^ j * ‖H‖ * r ^ (m - 1 - j) := by
        refine norm_sum_le_of_le _ fun j _ => (norm_mul_le _ _).trans ?_
        gcongr
        · exact (norm_mul_le _ _).trans (by gcongr; exact pow j)
        · exact pow _
    _ = ∑ j ∈ range m, r ^ (m - 1) * ‖H‖ := by
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        rw [show m - 1 = j + (m - 1 - j) by omega, pow_add, Nat.add_sub_cancel_left]
        ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

/-- (b), by the bound for the derivative along the segment from `B` to `A`. -/
theorem difference [NormOneClass E] {m : ℕ} (hm : 1 ≤ m) {r : ℝ} {A B : E} (hA : ‖A‖ ≤ r)
    (hB : ‖B‖ ≤ r) : ‖A ^ m - B ^ m‖ ≤ m * r ^ (m - 1) * ‖A - B‖ := by
  -- the matrices of length at most `r` are a convex set
  have inside : segment ℝ B A ⊆ Metric.closedBall 0 r :=
    (convex_closedBall (0 : E) r).segment_subset (by simpa using hB) (by simpa using hA)
  exact (convex_segment (𝕜 := ℝ) B A).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun X : E => X ^ m) (f' := D m) (C := m * r ^ (m - 1)) (fun X _ => (derivative hm X).hasFDerivWithinAt)
    (fun X hX => norm_D_le hm (mem_closedBall_zero_iff.1 (inside hX)))
    (left_mem_segment ℝ B A) (right_mem_segment ℝ B A)

/-- (c), because the trace of a product does not change if the factors are exchanged. -/
theorem trace_D {n : ℕ} (e : E ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (A H : E) :
    (e (D m A H)).trace = m * (e (A ^ (m - 1) * H)).trace := by
  have term : ∀ j ∈ range m,
      (e (A ^ j * H * A ^ (m - 1 - j))).trace = (e (A ^ (m - 1) * H)).trace := fun j hj => by
    have := mem_range.1 hj
    rw [map_mul, Matrix.trace_mul_comm, ← map_mul, ← mul_assoc, ← pow_add]
    congr 4
    omega
  rw [D_apply, map_sum, Matrix.trace_sum, sum_congr rfl term, sum_const, card_range, nsmul_eq_mul]

/-- `x.ana.linearise.power.solution`: parts (a), (b) and (c), for `m ≥ 1`. -/
theorem power {n : ℕ} (e : E ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ) [NormOneClass E] {m : ℕ}
    (hm : 1 ≤ m) :
    (∀ A : E, ∃ L : E →L[ℝ] E, HasFDerivAt (fun X : E => X ^ m) L A ∧
      (∀ H, L H = ∑ j ∈ range m, A ^ j * H * A ^ (m - 1 - j)) ∧
      ∀ H, (e (L H)).trace = m * (e (A ^ (m - 1) * H)).trace) ∧
    ∀ (A B : E) (r : ℝ), ‖A‖ ≤ r → ‖B‖ ≤ r → ‖A ^ m - B ^ m‖ ≤ m * r ^ (m - 1) * ‖A - B‖ :=
  ⟨fun A => ⟨D m A, derivative hm A, D_apply m A, trace_D e m A⟩,
    fun _ _ _ => difference hm⟩

end Arche.Lessons.First.W5Linearise.Powers
