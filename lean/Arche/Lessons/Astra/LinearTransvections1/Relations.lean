import Mathlib

namespace Arche.Lessons.Astra.LinearTransvections1.Relations
open Matrix
open scoped MatrixGroups commutatorElement
open Matrix.SpecialLinearGroup (toGL)
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] {i j k l : ι}

abbrev E (h : i ≠ j) (a : F) := SpecialLinearGroup.transvection h a

lemma chain (h : i ≠ j) (g : j ≠ k) (f : i ≠ k) (a b : F) :
    ⁅E h a, E g b⁆ = E f (a*b) := by
  have step : E h a * E g b = E f (a*b) * E g b * E h a := by
    apply Subtype.ext
    change (1 + single i j a) * (1 + single j k b) = (1 + single i k (a*b)) * (1 + single j k b) * (1 + single i j a)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      single_mul_single_of_ne _ _ _ _ g.symm, single_mul_single_of_ne _ _ _ _ f.symm,
      single_mul_single_same, zero_mul]
    abel
  rw [commutatorElement_def, step, mul_inv_cancel_right, mul_inv_cancel_right]

lemma diag (D : GL ι F) (d : ι → F) (hd : D.val = diagonal d) (h : i ≠ j) (a : F) :
    D * toGL (E h a) * D⁻¹ = toGL (E h (d i * (d j)⁻¹ * a)) := by
  have hn : d j ≠ 0 := by
    have ne := D.det_ne_zero
    rw [hd,det_diagonal] at ne
    exact (Finset.prod_ne_zero_iff.mp ne) j (Finset.mem_univ _)
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Units.ext
  simp only [Units.val_mul, hd, SpecialLinearGroup.coe_GL_coe_matrix, E,
    SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_one]
  congr 1
  ext x y
  rw [diagonal_mul, mul_diagonal, single_apply, single_apply]
  split
  · next e =>
      rcases e with ⟨rfl,rfl⟩
      field_simp
  · simp

lemma diagComm (D : GL ι F) (d : ι → F) (hd : D.val = diagonal d) (h : i ≠ j) (a : F) :
    ⁅D, toGL (E h a)⁆ = toGL (E h ((d i * (d j)⁻¹ - 1) * a)) := by
  rw [commutatorElement_def, diag D d hd, ← map_inv, ← map_mul]
  simp only [E, SpecialLinearGroup.transvection_inv, ← SpecialLinearGroup.transvection_add,
    sub_mul, one_mul]
  rw [sub_eq_add_neg]

theorem certificate (h : i ≠ j) (a b : F) :
    (E h a * E h b = E h (a+b)) ∧ (E h a)⁻¹ = E h (-a) ∧
    (∀ m : ℤ, E h a ^ m = E h (m • a)) ∧
    (∀ k : ι, ∀ (g : j ≠ k) (f : i ≠ k), ⁅E h a, E g b⁆ = E f (a*b)) ∧
    (∀ k l : ι, ∀ w : k ≠ l, j ≠ k → i ≠ l → Commute (E h a) (E w b)) ∧
    (∀ (D : GL ι F) (d : ι → F), D.val = diagonal d →
      D * toGL (E h a) * D⁻¹ = toGL (E h (d i * (d j)⁻¹ * a)) ∧
      ⁅D, toGL (E h a)⁆ = toGL (E h ((d i * (d j)⁻¹ - 1) * a))) := by
  refine ⟨(SpecialLinearGroup.transvection_add h a b).symm,
    SpecialLinearGroup.transvection_inv h a, ?_, fun _ g f => chain h g f a b, ?_,
    fun D d hd => ⟨diag D d hd h a, diagComm D d hd h a⟩⟩
  · let φ : Multiplicative F →* SpecialLinearGroup ι F :=
      { toFun := fun x => E h x.toAdd
        map_one' := SpecialLinearGroup.transvection_coeff_zero h
        map_mul' := fun x y => SpecialLinearGroup.transvection_add h x.toAdd y.toAdd }
    intro m
    exact (map_zpow φ (Multiplicative.ofAdd a) m).symm
  · intro k l w hjk hil
    apply (commute_iff_eq _ _).mpr
    apply Subtype.ext
    change (1 + single i j a) * (1 + single k l b) = (1 + single k l b) * (1 + single i j a)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      single_mul_single_of_ne _ _ _ _ hjk, single_mul_single_of_ne _ _ _ _ hil.symm]
    abel

end Arche.Lessons.Astra.LinearTransvections1.Relations
