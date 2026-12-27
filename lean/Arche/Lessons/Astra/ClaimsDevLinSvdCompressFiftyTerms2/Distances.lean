import Arche.Lessons.SingularValues.Consequences

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms2.Distances
open Arche.Lessons.SingularValues.Existence
open Arche.Lessons.SingularValues.Consequences
open Module Matrix

variable {K : Type*} [RCLike K]
abbrev M (K : Type*) := Matrix (Fin 4) (Fin 4) K
abbrev E (K : Type*) [RCLike K] := EuclideanSpace K (Fin 4)

def op (A : M K) := ‖A.toEuclideanLin.toContinuousLinearMap‖

lemma greatest (A : M K) :
    IsGreatest {r | ∃ x : E K, ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = r} (op A) := by
  obtain ⟨d,_⟩ := maximising A.toEuclideanLin finrank_euclideanSpace_fin finrank_euclideanSpace_fin
  have g := (normResult d (by decide)).1
  obtain ⟨x,hx,e⟩ := g.1
  have ho : op A = d.σ ⟨0,by decide⟩ := by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_of_unit_norm (d.nn _) fun y hy =>
        g.2 ⟨y,hy,rfl⟩
    · have h := A.toEuclideanLin.toContinuousLinearMap.le_opNorm x
      rw [hx,mul_one] at h
      rw [← e]
      exact h
  rw [ho]
  exact g

def errors (A : M K) (k : ℕ) := {r | ∃ B : M K, B.rank ≤ k ∧ op (A-B) = r}

lemma rank (A : M K) : A.rank = finrank K A.toEuclideanLin.range := by
  rw [toEuclideanLin_eq_toLin_orthonormal, rank_eq_finrank_range_toLin A
    (EuclideanSpace.basisFun (Fin 4) K).toBasis (EuclideanSpace.basisFun (Fin 4) K).toBasis]

lemma least (A : M K) (d : SVD A.toEuclideanLin 4 4) (k : Fin 4) :
    IsLeast (errors A k.val) (d.σ k) := by
  obtain ⟨B,_,r,e,best⟩ := lowRank d k.val
  rw [dite_eq_left k.isLt] at e
  constructor
  · refine ⟨toEuclideanLin.symm B, ?_, ?_⟩
    · rwa [rank, LinearEquiv.apply_symm_apply]
    · rwa [op, map_sub, LinearEquiv.apply_symm_apply]
  · rintro _ ⟨C,hC,rfl⟩
    rw [rank] at hC
    rw [op,map_sub,← e]
    exact best _ hC

def values : Fin 4 → ℝ := ![7,4,4,1]

lemma example_exists (K : Type*) [RCLike K] :
    ∃ (A : M K) (d : SVD A.toEuclideanLin 4 4), d.σ = values := by
  let b := EuclideanSpace.basisFun (Fin 4) K
  let T := b.toBasis.constr K (fun i => (values i : K) • b i)
  refine ⟨toEuclideanLin.symm T, ⟨b,b,values,?_,?_,?_,?_⟩,rfl⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [values] at h <;> norm_num [values]
  · intro i; fin_cases i <;> norm_num [values]
  · intro i j h
    obtain rfl := Fin.ext h
    rw [LinearEquiv.apply_symm_apply]
    exact b.toBasis.constr_basis K _ i
  · intro i hi; omega

theorem certificate (K : Type*) [RCLike K] :
    (∃ (A : M K) (d : SVD A.toEuclideanLin 4 4), d.σ = values) ∧
    (∀ A : M K, IsGreatest {r | ∃ x : E K, ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = r} (op A)) ∧
    ∀ (A : M K) (d : SVD A.toEuclideanLin 4 4), d.σ = values →
      IsLeast (errors A 1) 4 ∧ IsLeast (errors A 2) 4 ∧ IsLeast (errors A 3) 1 := by
  refine ⟨example_exists K,greatest,fun A d h => ?_⟩
  have e := least A d
  rw [h] at e
  exact ⟨e 1,e 2,e 3⟩

end Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms2.Distances
