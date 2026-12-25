import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.PointLinePlane.Claim4

open Matrix

/-!
Certificate for the claim `m4` of `dev.lin.invariant.flag.point-line-plane`, stated in the problem
"Triangles with two numbers". The field with two elements is `ZMod 2`.
-/

/-- Over the field `K` the matrix `M` is similar to an upper triangular one: for some invertible `P`
the entry of `P⁻¹ M P` below the diagonal is 0. -/
def Reachable {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ, ((P⁻¹).val * M * P.val) 1 0 = 0

/-- If `M` is similar to a triangular matrix, the first column of `P` is an eigenvector. -/
theorem Reachable.exists_eigenvector {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}
    (h : Reachable M) : ∃ (v : Fin 2 → K) (c : K), v ≠ 0 ∧ M *ᵥ v = c • v := by
  obtain ⟨P, hP⟩ := h
  have h1 : M * P.val = P.val * ((P⁻¹).val * M * P.val) := by
    rw [mul_assoc, ← mul_assoc P.val, Units.mul_inv, one_mul]
  refine ⟨P.val *ᵥ Pi.single 0 1, ((P⁻¹).val * M * P.val) 0 0, fun h0 => ?_, ?_⟩
  · have h2 := congrArg (fun w => (P⁻¹).val *ᵥ w) h0
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h2
    simpa using congrFun h2 0
  · rw [mulVec_mulVec, h1, ← mulVec_mulVec]
    generalize (P⁻¹).val * M * P.val = R at hP
    have : R *ᵥ Pi.single 0 1 = R 0 0 • Pi.single 0 1 := by
      ext i
      fin_cases i <;> simp [hP]
    rw [this, mulVec_smul]

/-- Two matrices `P` and `Q` with `P Q = 1` are enough to show that `M` has a triangular form. -/
theorem reachable_of_witness {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}
    (h : ∃ P Q : Matrix (Fin 2) (Fin 2) K, P * Q = 1 ∧ (Q * M * P) 1 0 = 0) : Reachable M := by
  obtain ⟨P, Q, h1, h2⟩ := h
  exact ⟨⟨P, Q, h1, mul_eq_one_comm.1 h1⟩, h2⟩

/-- In a field with four elements `2 = 0`, and some number `x` satisfies `x^2 = x + 1`. -/
theorem exists_roots {K : Type*} [Field K] (hK : Nat.card K = 4) :
    (2 : K) = 0 ∧ ∃ x : K, x ^ 2 = x + 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  classical
  have hc : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card, hK]
  have h4 : (4 : K) = 0 := by
    have := Nat.cast_card_eq_zero K
    rw [hc] at this
    exact_mod_cast this
  have h2 : (2 : K) = 0 := by
    have : (2 : K) * 2 = 0 := by linear_combination h4
    exact mul_self_eq_zero.1 this
  refine ⟨h2, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : K, x ∉ ({0, 1} : Finset K) := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset K) ⊆ {0, 1})
    rw [Finset.card_univ, hc] at h1
    have h3 := Finset.card_le_two (a := (0 : K)) (b := 1)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have h3 := FiniteField.pow_card_sub_one_eq_one x hx.1
  rw [hc] at h3
  refine ⟨x, ?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.2 hx.2)
  linear_combination h3 - (x ^ 2 - 1) * h2

/-- Two eigenvectors `v` and `w` with `v 0 * w 1 - v 1 * w 0 ≠ 0` are a basis. -/
theorem exists_basis {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (v w : Fin 2 → K)
    (a b : K) (hd : v 0 * w 1 - v 1 * w 0 ≠ 0) (hv : M *ᵥ v = a • v) (hw : M *ᵥ w = b • w) :
    ∃ e : Module.Basis (Fin 2) K (Fin 2 → K), ∀ i, ∃ c : K, M *ᵥ e i = c • e i := by
  have hli : LinearIndependent K ![v, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 : s * v 0 + t * w 0 = 0 := by simpa using congrFun h 0
    have h1 : s * v 1 + t * w 1 = 0 := by simpa using congrFun h 1
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_right hd
      linear_combination w 1 * h0 - w 0 * h1
    · refine (mul_eq_zero.1 ?_).resolve_right hd
      linear_combination v 0 * h1 - v 1 * h0
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), fun i => ?_⟩
  fin_cases i
  · exact ⟨a, by simpa using hv⟩
  · exact ⟨b, by simpa using hw⟩

/-- The claim `m4`. -/
theorem certificate :
    -- sixteen matrices; exactly the two named ones have no triangular form, and they are different
    Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 ∧
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
      ¬ Reachable M ↔ M = !![0, 1; 1, 1] ∨ M = !![1, 1; 1, 0]) ∧
    (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ !![1, 1; 1, 0] ∧
    -- each leads the three nonzero columns around in a circle of length 3
    (Fintype.card {v : Fin 2 → ZMod 2 // v ≠ 0} = 3 ∧
      ∀ M ∈ ({!![0, 1; 1, 1], !![1, 1; 1, 0]} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))),
      ∀ v : Fin 2 → ZMod 2, v ≠ 0 →
        M *ᵥ v ≠ 0 ∧ M *ᵥ v ≠ v ∧ M *ᵥ (M *ᵥ v) ≠ v ∧ M *ᵥ (M *ᵥ v) ≠ M *ᵥ v ∧
          M *ᵥ (M *ᵥ (M *ᵥ v)) = v) ∧
    -- they are inverse to each other
    ((!![0, 1; 1, 1] * !![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 ∧
      (!![1, 1; 1, 0] * !![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1) ∧
    -- over every field with four elements both have a basis of eigenvectors
    (∀ (K : Type*) [Field K], Nat.card K = 4 →
      ∀ M : Matrix (Fin 2) (Fin 2) K, M = !![0, 1; 1, 1] ∨ M = !![1, 1; 1, 0] →
        ∃ e : Module.Basis (Fin 2) K (Fin 2 → K), ∀ i, ∃ c : K, M *ᵥ e i = c • e i) ∧
    -- and there is such a field
    ∃ (K : Type) (_ : Field K), Nat.card K = 4 := by
  refine ⟨by decide, fun M => ⟨fun h => ?_, fun h hr => ?_⟩, by decide, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, fun K _ hK M hM => ?_, ⟨GaloisField 2 2, inferInstance, ?_⟩⟩
  · by_contra hM
    refine h (reachable_of_witness ?_)
    clear h
    revert M
    decide
  · obtain ⟨v, c, hv, hvc⟩ := hr.exists_eigenvector
    clear hr
    revert M v c
    decide
  · obtain ⟨h2, x, hx⟩ := exists_roots hK
    rcases hM with rfl | rfl
    · refine exists_basis _ ![1, x] ![1, x + 1] x (x + 1) ?_ ?_ ?_
      · simp
      · ext i
        fin_cases i
        · simp
        · simp
          linear_combination -hx
      · ext i
        fin_cases i
        · simp
        · simp
          linear_combination -hx - x * h2
    · refine exists_basis _ ![x, 1] ![x + 1, 1] x (x + 1) ?_ ?_ ?_
      · simp
      · ext i
        fin_cases i
        · simp
          linear_combination -hx
        · simp
      · ext i
        fin_cases i
        · simp
          linear_combination -hx - x * h2
        · simp
  · rw [GaloisField.card 2 2 (by norm_num)]
    norm_num

end Arche.Developments.PointLinePlane.Claim4
