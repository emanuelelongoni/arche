import Arche.Lessons.Astra.NtPlacesNumbers2.Shared

/-! Multiplication, trace and norm in the basis 1, t, t². Traces give a uniform denominator of 18. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Norm

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared

variable {K : Type*} [Field K] [NumberField K] (m : Model K)

theorem right (a b c : ℚ) : rat m a b c * (m.t:K) = rat m (6*c) a b := by
  unfold rat
  push_cast
  linear_combination (c:K) * cube m

theorem right_sq (a b c : ℚ) : rat m a b c * (m.t:K)^2 = rat m (6*b) (6*c) a := by
  rw [sq,← mul_assoc,right,right]

theorem matrix (a b c : ℚ) : Algebra.leftMulMatrix m.B (rat m a b c) =
    !![a,6*c,6*b; b,a,6*c; c,b,a] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,m.powers]
  fin_cases j
  · simp only [Fin.isValue,Fin.zero_eta,pow_zero,mul_one,Shared.repr]
    fin_cases i <;> rfl
  · change m.B.repr (rat m a b c * (m.t:K)^1) i = _
    rw [pow_one,right,Shared.repr]; fin_cases i <;> rfl
  · change m.B.repr (rat m a b c * (m.t:K)^2) i = _
    rw [right_sq,Shared.repr]; fin_cases i <;> rfl

theorem traceQ (a b c : ℚ) : Algebra.trace ℚ K (rat m a b c) = 3*a := by
  rw [Algebra.trace_eq_matrix_trace m.B,matrix]
  simp [Matrix.trace,Fin.sum_univ_succ]; ring

theorem normQ (a b c : ℚ) :
    Algebra.norm ℚ (rat m a b c) = a^3 + 6*b^3 + 36*c^3 - 18*a*b*c := by
  rw [Algebra.norm_eq_matrix_det m.B,matrix,Matrix.det_fin_three]
  simp
  ring

theorem traceZ (a b c : ℤ) : Algebra.trace ℤ (𝓞 K) (elem m a b c) = 3*a := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_trace_int,coe_elem,traceQ]
  push_cast; rfl

theorem normZ (a b c : ℤ) :
    Algebra.norm ℤ (elem m a b c) = a^3 + 6*b^3 + 36*c^3 - 18*a*b*c := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int,coe_elem,normQ]
  push_cast; rfl

theorem clear (x : 𝓞 K) : ∃ a b c : ℤ, 18*x = elem m a b c := by
  obtain ⟨a,b,c,h⟩ := spanQ m (x:K)
  refine ⟨6*Algebra.trace ℤ (𝓞 K) x,Algebra.trace ℤ (𝓞 K) (x*m.t^2),
    Algebra.trace ℤ (𝓞 K) (x*m.t),?_⟩
  apply RingOfIntegers.ext
  rw [coe_elem]
  simp only [Int.cast_mul,Int.cast_ofNat,Algebra.coe_trace_int]
  push_cast
  change 18*(x:K) = rat m (6 * Algebra.trace ℚ K (x:K))
    (Algebra.trace ℚ K ((x:K) * (m.t:K)^2)) (Algebra.trace ℚ K ((x:K) * (m.t:K)))
  rw [h,right_sq,right,traceQ,traceQ,traceQ]
  unfold rat
  push_cast
  ring

end Arche.Lessons.Astra.NtPlacesNumbers2.Norm
