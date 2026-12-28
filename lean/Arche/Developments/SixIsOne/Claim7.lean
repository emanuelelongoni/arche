import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SixIsOne.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.cancel.corner.six-is-one`, stated in the problem
"Ones on the right only".
-/

/-- The matrix with the rows `a, a` and `b, b`. -/
def D (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, a; b, b]

/-- The real matrices with two rows and two equal columns. -/
def Part : Set (Matrix (Fin 2) (Fin 2) ℝ) := {M | ∀ i, M i 0 = M i 1}

theorem mem_iff (M : Matrix (Fin 2) (Fin 2) ℝ) : M ∈ Part ↔ ∃ a b, M = D a b := by
  constructor
  · intro h
    refine ⟨M 0 0, M 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, h 0, h 1]
  · rintro ⟨a, b, rfl⟩ i
    fin_cases i <;> simp [D]

theorem add_eq (a b x y : ℝ) : D a b + D x y = D (a + x) (b + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

theorem neg_eq (a b : ℝ) : -D a b = D (-a) (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

theorem mul_eq (a b x y : ℝ) : D a b * D x y = D (a * (x + y)) (b * (x + y)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem D_inj {a b x y : ℝ} (h : D a b = D x y) : a = x ∧ b = y :=
  ⟨by simpa [D] using congrFun (congrFun h 0) 0, by simpa [D] using congrFun (congrFun h 1) 0⟩

theorem right_iff (x y : ℝ) : (∀ X ∈ Part, X * D x y = X) ↔ x + y = 1 := by
  constructor
  · intro h
    have h1 := h (D 1 0) ((mem_iff _).2 ⟨1, 0, rfl⟩)
    rw [mul_eq, one_mul] at h1
    exact (D_inj h1).1
  · rintro h X hX
    obtain ⟨a, b, rfl⟩ := (mem_iff X).1 hX
    rw [mul_eq, h, mul_one, mul_one]

/-- The claim `m7`. -/
theorem certificate :
    -- the matrices with equal columns are the `D(a, b)`, and they are a part
    (∀ M, M ∈ Part ↔ ∃ a b, M = D a b) ∧
    (0 ∈ Part ∧ (∀ M ∈ Part, ∀ N ∈ Part, M + N ∈ Part ∧ M * N ∈ Part) ∧ ∀ M ∈ Part, -M ∈ Part) ∧
    -- the formula for the product
    (∀ a b x y, D a b * D x y = D (a * (x + y)) (b * (x + y))) ∧
    -- the ones on the right, of which there are infinitely many
    (∀ x y, (∀ X ∈ Part, X * D x y = X) ↔ x + y = 1) ∧
    {E | E ∈ Part ∧ ∀ X ∈ Part, X * E = X}.Infinite ∧
    -- there is no one on the left
    ¬ ∃ E ∈ Part, ∀ X ∈ Part, E * X = X := by
  refine ⟨mem_iff, ⟨fun _ => rfl, ?_, ?_⟩, mul_eq, right_iff, ?_, ?_⟩
  · intro M hM N hN
    obtain ⟨a, b, rfl⟩ := (mem_iff M).1 hM
    obtain ⟨x, y, rfl⟩ := (mem_iff N).1 hN
    exact ⟨(mem_iff _).2 ⟨_, _, add_eq a b x y⟩, (mem_iff _).2 ⟨_, _, mul_eq a b x y⟩⟩
  · intro M hM
    obtain ⟨a, b, rfl⟩ := (mem_iff M).1 hM
    exact (mem_iff _).2 ⟨_, _, neg_eq a b⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun x : ℝ => D x (1 - x))
      (fun x y h => (D_inj h).1) fun x => ⟨(mem_iff _).2 ⟨_, _, rfl⟩, (right_iff _ _).2 ?_⟩
    ring
  · rintro ⟨E, hE, h⟩
    have h1 := (right_iff 1 0).2 (by norm_num) E hE
    have h2 := (right_iff 0 1).2 (by norm_num) E hE
    rw [h _ ((mem_iff _).2 ⟨_, _, rfl⟩)] at h1 h2
    exact one_ne_zero (D_inj (h1.trans h2.symm)).1

end Arche.Developments.SixIsOne.Claim7
