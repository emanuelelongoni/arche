import Arche.Lessons.First.W8Whole.IntegralBasis
import Arche.Lessons.QuadraticIdeals.Integers

/-! The two discriminants in `ℚ(√d)` of `nt.whole.discriminant`, and the discriminant of the field in
`nt.whole.integral-basis`. The field `K d` is that of the certificate of `nt.ideals.integers`: the
numbers `x + y √d` with rational `x, y`, written `⟨x, y⟩`. -/

namespace Arche.Lessons.First.W8Whole.QuadraticDiscriminant

open TraceForm IntegralBasis
open Arche.Lessons.QuadraticIdeals.Integers (K integers basis)

variable (d : ℤ)

/-- The number `√d`. -/
def root : K d := ⟨0, 1⟩

theorem root_sq : root d ^ 2 = d := by
  apply QuadraticAlgebra.ext <;> simp [root, sq]

/-- The trace of `x + y √d` is `2x`. -/
theorem trace (x y : ℚ) : Algebra.trace ℚ (K d) ⟨x, y⟩ = 2 * x := by
  have M : Algebra.leftMulMatrix (QuadraticAlgebra.basis (d : ℚ) 0) ⟨x, y⟩ =
      !![x, d * y; y, x] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases i <;> fin_cases j <;> simp [QuadraticAlgebra.basis]
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis (d : ℚ) 0), M, Matrix.trace_fin_two_of]
  ring

section field
variable [no : Fact (¬ IsSquare d)]

instance : Fact (¬ IsSquare (d : ℚ)) := ⟨fun h => no.out (Rat.isSquare_intCast_iff.mp h)⟩

noncomputable instance : NumberField (K d) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem half : (1 + root d) / 2 = (⟨1 / 2, 1 / 2⟩ : K d) := by
  rw [div_eq_iff two_ne_zero, mul_two]
  apply QuadraticAlgebra.ext <;> simp [root] <;> norm_num <;> rfl

/-- For an integer `d` that is not a square, `disc(1, √d) = 4d` and `disc(1, (1 + √d)/2) = d`. -/
theorem two_bases : disc ![1, root d] = 4 * d ∧ disc ![1, (1 + root d) / 2] = d := by
  have one : (1 : K d) = ⟨1, 0⟩ := rfl
  have mul (x y z w : ℚ) : (⟨x, y⟩ : K d) * ⟨z, w⟩ = ⟨x * z + d * y * w, x * w + y * z⟩ := by
    apply QuadraticAlgebra.ext <;> simp
  constructor
  · simp only [disc, gram, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one, root, mul, trace]
    ring
  · simp only [disc, gram, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, half d]
    simp only [one, mul, trace]
    ring

/-- For a squarefree `d` the bases of `nt.ideals.integers` are integral bases, and the discriminant
of the field is `d` if `d ≡ 1` modulo `4`, and `4d` otherwise. -/
theorem field_disc (sf : Squarefree d) :
    (d % 4 = 1 → IsIntegralBasis ![1, (1 + root d) / 2] ∧ fieldDisc (K d) = d) ∧
    (d % 4 ≠ 1 → IsIntegralBasis ![1, root d] ∧ fieldDisc (K d) = 4 * d) := by
  have whole (x y : ℚ) : IsIntegral ℤ (⟨x, y⟩ : K d) ↔ basis d x y :=
    have h := integers d sf.ne_zero sf x y
    h.1.trans h.2.1
  have deg : Module.finrank ℚ (K d) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  constructor
  · intro h
    have b : IsIntegralBasis ![1, (1 + root d) / 2] := by
      constructor
      · intro i
        fin_cases i
        · exact isIntegral_one
        · change IsIntegral ℤ ((1 + root d) / 2)
          rw [half d, whole, basis, ite_eq_left h]
          exact ⟨0, 1, by norm_num, by norm_num⟩
      · rintro ⟨x, y⟩ hα
        rw [whole, basis, ite_eq_left h] at hα
        obtain ⟨a, b, rfl, rfl⟩ := hα
        refine ⟨![a, b], ?_, fun z hz => ?_⟩
        · apply QuadraticAlgebra.ext <;> simp [Fin.sum_univ_two, half] <;> ring
        · have h1 := congrArg QuadraticAlgebra.re hz
          have h2 := congrArg QuadraticAlgebra.im hz
          simp [Fin.sum_univ_two, half] at h1 h2
          have e2 : z 1 = b := by
            have : (z 1 : ℚ) = b := by linarith
            exact_mod_cast this
          have e1 : z 0 = a := by
            have : (z 0 : ℚ) = a := by linarith
            exact_mod_cast this
          funext i; fin_cases i <;> simp [e1, e2]
    exact ⟨b, by exact_mod_cast (disc_eq_fieldDisc deg b).symm.trans (two_bases d).2⟩
  · intro h
    have b : IsIntegralBasis ![1, root d] := by
      constructor
      · intro i
        fin_cases i
        · exact isIntegral_one
        · change IsIntegral ℤ (⟨0, 1⟩ : K d)
          rw [whole, basis, ite_eq_right h]
          exact ⟨0, 1, by norm_num, by norm_num⟩
      · rintro ⟨x, y⟩ hα
        rw [whole, basis, ite_eq_right h] at hα
        obtain ⟨a, b, rfl, rfl⟩ := hα
        refine ⟨![a, b], ?_, fun z hz => ?_⟩
        · apply QuadraticAlgebra.ext <;> simp [Fin.sum_univ_two, root]
        · have h1 := congrArg QuadraticAlgebra.re hz
          have h2 := congrArg QuadraticAlgebra.im hz
          simp [Fin.sum_univ_two, root] at h1 h2
          funext i; fin_cases i <;> simp [h1, h2]
    exact ⟨b, by exact_mod_cast (disc_eq_fieldDisc deg b).symm.trans (two_bases d).1⟩

end field

end Arche.Lessons.First.W8Whole.QuadraticDiscriminant
