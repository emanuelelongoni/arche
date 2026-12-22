import Mathlib
import Arche.Lessons.Rings.ZeroDivisors
import Arche.Lessons.Rings.FunctionExamples

noncomputable section
namespace Arche.ZeroOperators
open ZeroDivisors Matrix

abbrev Seq := ℕ → ℝ

def projection : Module.End ℝ Seq where
  toFun x n := if n = 0 then x 0 else 0
  map_add' x y := by funext n; by_cases h : n = 0 <;> simp [h]
  map_smul' c x := by funext n; by_cases h : n = 0 <;> simp [h]

theorem shift (ρ : Module.End ℝ Seq) (start : ∀ x, ρ x 0 = 0)
    (tail : ∀ x n, ρ x (n+1) = x n) :
    ρ ≠ 0 ∧ projection ≠ 0 ∧ projection * ρ = 0 ∧ ρ * projection ≠ 0 ∧
    romanRight ρ ∧ ¬ romanLeft ρ := by
  let e : Seq := fun n => if n = 0 then 1 else 0
  have hn : ρ ≠ 0 := by
    intro h
    have := tail e 0
    rw [h] at this
    exact zero_ne_one (α := ℝ) this
  have hp : projection ≠ 0 := fun h =>
    one_ne_zero (show (1 : ℝ) = 0 from congrArg (fun f : Module.End ℝ Seq => f e 0) h)
  have kill : projection * ρ = 0 := by
    ext x n
    change (if n = 0 then ρ x 0 else 0) = 0
    simp [start]
  have rev : ρ * projection ≠ 0 := by
    intro h
    have hh : ρ (projection e) (0+1) = 0 :=
      congrArg (fun f : Module.End ℝ Seq => f e 1) h
    rw [tail] at hh
    exact one_ne_zero (α := ℝ) hh
  refine ⟨hn,hp,kill,rev,⟨hn,projection,hp,kill⟩,?_⟩
  rintro ⟨_,f,hf,h⟩
  apply hf
  ext x n
  exact (tail (f x) n).symm.trans (congrArg (fun g : Module.End ℝ Seq => g x (n+1)) h)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

theorem singular {n : ℕ} [NeZero n] (A : Mat n) (hA : A ≠ 0) :
    (romanRight A ↔ A.det = 0) ∧ (romanLeft A ↔ A.det = 0) ∧
    (romanLeft A ↔ romanRight A) := by
  have inv : A.det ≠ 0 → IsUnit A := fun h =>
    (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)
  have right : romanRight A ↔ A.det = 0 := by
    constructor
    · rintro ⟨_,B,hB,e⟩
      by_contra h
      exact hB ((inv h).mul_left_eq_zero.mp e)
    · intro h
      obtain ⟨v,hv,kill⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
      let B : Mat n := Matrix.of fun _ j => v j
      refine ⟨hA,B,fun e => hv ?_,?_⟩
      · funext j
        exact congrArg (fun C : Mat n => C 0 j) e
      · ext i j
        exact congrFun kill j
  have left : romanLeft A ↔ A.det = 0 := by
    constructor
    · rintro ⟨_,B,hB,e⟩
      by_contra h
      exact hB ((inv h).mul_right_eq_zero.mp e)
    · intro h
      obtain ⟨v,hv,kill⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      let C : Mat n := Matrix.of fun i _ => v i
      refine ⟨hA,C,fun e => hv ?_,?_⟩
      · funext i
        exact congrArg (fun B : Mat n => B i 0) e
      · ext i j
        exact congrFun kill i
  exact ⟨right,left,left.trans right.symm⟩

theorem zeroMatrix (n : ℕ) [NeZero n] :
    (0 : Mat n).det = 0 ∧ ¬ romanRight (0 : Mat n) ∧ ¬ romanLeft (0 : Mat n) :=
  ⟨Matrix.det_zero,fun h => h.1 rfl,fun h => h.1 rfl⟩

theorem shared {n : ℕ} (A : Mat n) (h : A.det = 0) :
    ∃ D : Mat n, D ≠ 0 ∧ A * D = 0 ∧ D * A = 0 := by
  obtain ⟨v,hv,hvA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨w,hw,hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨vecMulVec w v, vecMulVec_ne_zero hw hv, ?_, ?_⟩
  · rw [mul_vecMulVec, hAw, zero_vecMulVec]
  · rw [vecMulVec_mul, hvA, vecMulVec_zero]

theorem repeated :
    let A : Mat 2 := !![1,2;2,4]
    let B : Mat 2 := !![-2,1;-2,1]
    let C : Mat 2 := !![-2,-2;1,1]
    let D : Mat 2 := !![4,-2;-2,1]
    A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ A.det = 0 ∧ B*A = 0 ∧ A*C = 0 ∧
      A*B = !![-6,3;-12,6] ∧ A*B ≠ 0 ∧ D ≠ 0 ∧ A*D = 0 ∧ D*A = 0 := by
  intro A B C D
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,?_,?_,?_,?_,fun e => ?_,fun e => ?_,?_,?_⟩
  · exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun M : Mat 2 => M 0 0) e)
  · exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun M : Mat 2 => M 0 1) e)
  · exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun M : Mat 2 => M 1 0) e)
  · norm_num [A,Matrix.det_fin_two]
  all_goals try
    have H := congrArg (fun M : Mat 2 => M 0 0) e
    norm_num [A,B,D,Matrix.mul_apply,Fin.sum_univ_two] at H
  all_goals ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,B,C,D,Matrix.mul_apply,Fin.sum_univ_two]

theorem rightShift :
    let ρ := Arche.FunctionExamples.rightShift ℝ
    ρ ≠ 0 ∧ projection ≠ 0 ∧ projection * ρ = 0 ∧ ρ * projection ≠ 0 ∧
    romanRight ρ ∧ ¬ romanLeft ρ := by
  exact shift _ (fun _ => rfl) (fun _ _ => rfl)

end Arche.ZeroOperators
end
