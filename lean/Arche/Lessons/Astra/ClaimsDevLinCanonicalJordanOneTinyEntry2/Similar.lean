import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry2.Similar

open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def Like (A : M) : Prop :=
  ∃ P : M, P.det ≠ 0 ∧ A * P = P * !![3,1;0,3]

theorem similar_to_this :
    Like !![3,0;1,3] ∧ Like !![3,-7;0,3] ∧ ¬ Like !![3,0;0,3] ∧
    Like !![4,1;-1,2] ∧ ¬ Like !![2,1;0,4] := by
  refine ⟨⟨!![0,1;1,0], ?_, ?_⟩, ⟨!![-7,0;0,1], ?_, ?_⟩, ?_,
    ⟨!![1,1;-1,0], ?_, ?_⟩, ?_⟩
  all_goals try norm_num [det_fin_two]
  · rintro ⟨P, hp, e⟩
    have a := congrArg (fun A : M => A 0 1) e
    have b := congrArg (fun A : M => A 1 1) e
    simp [Matrix.mul_apply, Fin.sum_univ_two] at a b
    apply hp
    rw [det_fin_two, show P 0 0 = 0 by linarith, show P 1 0 = 0 by linarith]
    ring
  · rintro ⟨P,hp,e⟩
    have h := congrArg Matrix.det e
    rw [det_mul,det_mul] at h
    norm_num [det_fin_two] at h hp
    exact hp (by linarith)

end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry2.Similar
