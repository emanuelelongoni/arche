import Mathlib
namespace Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Entries
open Matrix
variable {F : Type*} [Field F] {n : ℕ}

lemma scalar (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F)
    (h : ∀ i j : Fin n, i ≠ j → A * transvection i j 1 = transvection i j 1 * A) :
    ∃ c : F, A = c • 1 := by
  have move (i j : Fin n) (ne : i ≠ j) : A * single i j 1 = single i j 1 * A := by
    simpa only [transvection,Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,
      add_right_inj] using h i j ne
  let z : Fin n := ⟨0, by omega⟩
  refine ⟨A z z, ?_⟩
  ext i j
  by_cases e : i = j
  · subst j
    by_cases eq : i = z
    · simp [eq]
    have v := congrArg (fun M => M i z) (move i z eq)
    simpa using v
  · have v := congrArg (fun M => M i i) (move j i (Ne.symm e))
    simpa [single_mul_apply_of_ne _ _ _ _ _ e, Matrix.one_apply,e] using v

theorem certificate (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F) :
    ((∀ i j : Fin n, i ≠ j → A * transvection i j 1 = transvection i j 1 * A) →
      ∃ c : F, A = c • 1) ∧
    ((∀ s : SpecialLinearGroup (Fin n) F, A * s.val = s.val * A) ↔ ∃ c : F, A = c • 1) := by
  refine ⟨scalar hn A, fun h => scalar hn A (fun i j ne =>
    h ⟨transvection i j 1,det_transvection_of_ne i j ne 1⟩),?_⟩
  rintro ⟨c,rfl⟩ s
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
end Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Entries
