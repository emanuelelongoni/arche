import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap2.Commute
open Matrix NormedSpace Finset
open scoped Matrix.Norms.L2Operator

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

theorem one_commutator :
    let A : Mat := !![0,2;0,0]
    let B : Mat := !![1,0;0,3]
    A*B = !![0,6;0,0] ∧ B*A = !![0,2;0,0] ∧ A*B-B*A = !![0,4;0,0] := by
  dsimp
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

def ExactPair (A B : Mat) : Prop :=
  Commute A B ∧ ∀ h : ℝ, 0 < h → exp (h • A) * exp (h • B) = exp (h • (A+B))

lemma exact_of_commute {A B : Mat} (h : Commute A B) : ExactPair A B := by
  refine ⟨h,fun t _ => ?_⟩
  rw [smul_add,NormedSpace.exp_add_of_commute ((h.smul_left t).smul_right t)]

lemma shear_exp {M : Mat} (hm : M ^ 2 = 0) : exp M = 1 + M := by
  have hs : exp M = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • M^k := by rw [exp_eq_tsum ℝ]
  rw [hs, tsum_eq_sum (s := range 2) (fun n hn => ?_)]
  · simp [sum_range_succ]
  · have h : 2 ≤ n := le_of_not_gt (fun h => hn (mem_range.mpr h))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,hm,zero_mul,smul_zero]

theorem nothing_lost :
    (∀ a b : Fin 2 → ℝ, ExactPair (diagonal a) (diagonal b)) ∧
    (∀ A : Mat, ExactPair A (A^2)) ∧
    (∀ A : Mat, ExactPair A ((3 : ℝ) • A + 1)) ∧
    (let A : Mat := !![0,1;0,0]
     let B : Mat := !![0,0;1,0]
     A*B-B*A = !![1,0;0,-1] ∧
     exp ((1 : ℝ) • A) * exp ((1 : ℝ) • B) ≠ exp ((1 : ℝ) • (A+B))) := by
  refine ⟨fun a b => exact_of_commute ?_, fun A => exact_of_commute ((Commute.refl A).pow_right 2),
    fun A => exact_of_commute (((Commute.refl A).smul_right (3 : ℝ)).add_right (Commute.one_right A)),
    ?_⟩
  · show diagonal a * diagonal b = diagonal b * diagonal a
    simp [diagonal_mul_diagonal,mul_comm]
  · intro A B
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A,B, Matrix.mul_apply, Fin.sum_univ_two]
    have ha : A ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A,pow_two]
    have hb : B ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B,pow_two]
    rw [one_smul,one_smul,one_smul,shear_exp ha,shear_exp hb]
    intro he
    have hc := (Commute.refl (A+B)).exp_right.eq
    rw [← he] at hc
    have := congrArg (fun M : Mat => M 0 1) hc
    norm_num [A,B,Matrix.mul_apply,Fin.sum_univ_two] at this

end Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap2.Commute
