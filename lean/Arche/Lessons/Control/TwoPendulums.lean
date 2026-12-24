import Arche.Lessons.Control.Hautus
/-! # Two pendulums on one cart (`x.ana.control.two-pendulums.solution`) -/
open Matrix
noncomputable section
namespace Arche.Lessons.Control.TwoPendulums
open Shared Kalman Hautus

/-- The matrices for the state `(y₁, y₁', y₂, y₂')`. -/
def A (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -a, 0, 0, 0; 0, 0, 0, 1; 0, 0, -b, 0]
def B : Matrix (Fin 4) (Fin 1) ℝ := !![0; 1; 0; 1]

/-- The matrices describe `y₁'' = -αy₁ + u` and `y₂'' = -βy₂ + u`. -/
lemma equations (a b : ℝ) (x : V 4) (u : V 1) :
    A a b *ᵥ x + B *ᵥ u = ![x 1, -a * x 0 + u 0, x 3, -b * x 2 + u 0] := by
  funext i
  fin_cases i <;> simp [A, B, dotProduct, Fin.sum_univ_four]

/-- Step 1: for different frequencies no eigenvector is orthogonal to `B`. -/
lemma different {a b : ℝ} (h : a ≠ b) : Controllable (A a b) B := by
  refine ((hautus (A a b) B).1.out 1 2).mpr ?_
  rintro ⟨l, w, ne, hA, hB⟩
  have wB : w 1 + w 3 = 0 := by
    simpa [B, vecMul, dotProduct, Fin.sum_univ_four] using congrFun hB 0
  have e0 : -(w 1 * a) = l * w 0 := by
    simpa [A, vecMul, dotProduct, Fin.sum_univ_four] using congrFun hA 0
  have e1 : w 0 = l * w 1 := by
    simpa [A, vecMul, dotProduct, Fin.sum_univ_four] using congrFun hA 1
  have e2 : -(w 3 * b) = l * w 2 := by
    simpa [A, vecMul, dotProduct, Fin.sum_univ_four] using congrFun hA 2
  have e3 : w 2 = l * w 3 := by
    simpa [A, vecMul, dotProduct, Fin.sum_univ_four] using congrFun hA 3
  have w3 : w 3 = -w 1 := eq_neg_of_add_eq_zero_right wB
  have key : ((a : ℂ) - b) * w 1 = 0 := by
    rw [e1] at e0
    rw [e3, w3] at e2
    linear_combination -e0 - e2
  have w1 : w 1 = 0 := (mul_eq_zero.mp key).resolve_left
    (sub_ne_zero.mpr fun e => h (Complex.ofReal_injective e))
  apply ne
  funext i
  fin_cases i
  · simp [e1, w1]
  · exact w1
  · simp [e3, w3, w1]
  · simp [w3, w1]

/-- Step 2: for equal frequencies `B` and `AB` span the column space. -/
lemma columns (a : ℝ) (x : V 4) :
    (∃ c, K (A a a) B *ᵥ c = x) ↔ x 0 = x 2 ∧ x 1 = x 3 := by
  have b1 : A a a * B = !![1; 0; 1; 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have b2 : A a a ^ 2 * B = -a • B := by
    rw [pow_two, Matrix.mul_assoc, b1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have b3 : A a a ^ 3 * B = -a • (A a a * B) := by
    rw [pow_succ', Matrix.mul_assoc, b2, Matrix.mul_smul]
  have val : ∀ c : Fin 4 × Fin 1 → ℝ, K (A a a) B *ᵥ c =
      ![c (1, 0) - a * c (3, 0), c (0, 0) - a * c (2, 0),
        c (1, 0) - a * c (3, 0), c (0, 0) - a * c (2, 0)] := by
    intro c
    have e : ∀ i, (K (A a a) B *ᵥ c) i = B i 0 * c (0, 0) + (A a a * B) i 0 * c (1, 0) +
        (A a a ^ 2 * B : Matrix (Fin 4) (Fin 1) ℝ) i 0 * c (2, 0) + (A a a ^ 3 * B : Matrix (Fin 4) (Fin 1) ℝ) i 0 * c (3, 0) := fun i => by
      simp [K, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    funext i
    rw [e, b3, b2, b1]
    fin_cases i <;> simp [B] <;> ring
  constructor
  · rintro ⟨c, rfl⟩
    rw [val]; simp
  · rintro ⟨h0, h1⟩
    refine ⟨fun p => ![x 1, x 0, 0, 0] p.1, ?_⟩
    rw [val]
    funext i
    fin_cases i <;> simp [h0, h1]

/-- `x.ana.control.two-pendulums.solution`: the system is controllable, for one or for all times,
exactly if the frequencies differ; if they agree, the states that can be reached from `0` are the
`(p, q, p, q)`. -/
theorem twoPendulums (a b : ℝ) (_ : 0 < a) (_ : 0 < b) :
    (∀ (x : V 4) (u : V 1), A a b *ᵥ x + B *ᵥ u = ![x 1, -a * x 0 + u 0, x 3, -b * x 2 + u 0]) ∧
    ((∀ T : ℝ, 0 < T → ControllableIn (A a b) B T) ↔ a ≠ b) ∧
    ((∃ T : ℝ, 0 < T ∧ ControllableIn (A a b) B T) ↔ a ≠ b) ∧
    (a = b → ∀ T : ℝ, 0 < T → ∀ x : V 4,
      (∃ u, Steers (A a b) B T u 0 x) ↔ x 0 = x 2 ∧ x 1 = x 3) := by
  have eq : a = b → ∀ T : ℝ, 0 < T → ∀ x : V 4,
      (∃ u, Steers (A a b) B T u 0 x) ↔ x 0 = x 2 ∧ x 1 = x 3 := by
    rintro rfl T hT x
    rw [(kalman (A a a) B).1 T hT x, columns]
  have no : ∀ T : ℝ, 0 < T → ControllableIn (A a b) B T → a ≠ b := fun T hT h e => by
    have := ((eq e T hT ![1, 0, 0, 0]).mp (h 0 _)).1
    simp at this
  have yes : a ≠ b → ∀ T : ℝ, 0 < T → ControllableIn (A a b) B T := fun h =>
    ((kalman (A a b) B).2.out 2 3 : (∀ T : ℝ, 0 < T → ControllableIn (A a b) B T) ↔
      (K (A a b) B).rank = 4).mpr (different h)
  exact ⟨equations a b, ⟨fun h => no 1 one_pos (h 1 one_pos), yes⟩,
    ⟨fun ⟨T, hT, h⟩ => no T hT h, fun h => ⟨1, one_pos, yes h 1 one_pos⟩⟩, eq⟩

end Arche.Lessons.Control.TwoPendulums
