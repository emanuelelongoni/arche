import Arche.Lessons.SingularValues.Consequences

namespace Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms2.Singular
open Matrix Module
open Arche.Lessons.SingularValues.Existence
open Arche.Lessons.SingularValues.Consequences
open scoped InnerProductSpace
noncomputable section

abbrev M (K : Type*) := Matrix (Fin 3) (Fin 3) K
abbrev E (K : Type*) [RCLike K] := EuclideanSpace K (Fin 3)

variable (K : Type*) [RCLike K]
def A : M K := !![0,0,6; -2,0,0; 0,5,0]
def v : Fin 3 → E K := ![EuclideanSpace.single 2 1, EuclideanSpace.single 1 1,
  EuclideanSpace.single 0 1]
def u : Fin 3 → E K := ![EuclideanSpace.single 0 1, EuclideanSpace.single 2 1,
  EuclideanSpace.single 1 (-1)]
def lengths : Fin 3 → ℝ := ![6,5,2]

private lemma input : Orthonormal K (v K) := by
  constructor
  · intro i
    fin_cases i <;> simp [v]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v, EuclideanSpace.inner_single_left]

private lemma output : Orthonormal K (u K) := by
  constructor
  · intro i
    fin_cases i <;> simp [u]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [u, EuclideanSpace.inner_single_left]

lemma images (i : Fin 3) :
    (A K).toEuclideanLin (v K i) = (lengths i : K) • u K i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [A, v, u, lengths, toEuclideanLin, toLpLin_apply] <;> simp [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_ofNat]

def axes : SVD (A K).toEuclideanLin 3 3 where
  v := OrthonormalBasis.mk (input K)
    ((input K).linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E])).ge
  u := OrthonormalBasis.mk (output K)
    ((output K).linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E])).ge
  σ := lengths
  anti := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [lengths] at *
  nn := by intro i; fin_cases i <;> norm_num [lengths]
  eqn := by
    intro i j e
    obtain rfl := Fin.ext e
    simpa using images K i
  tail := by intro i h; omega

lemma rank (B : M K) : ¬ IsUnit B ↔ finrank K B.toEuclideanLin.range ≤ 2 := by
  have unit : IsUnit B ↔ Function.Bijective B.toEuclideanLin := by
    rw [← Module.End.isUnit_iff]
    let e := Matrix.toLpLinAlgEquiv (n := Fin 3) (R := K) 2
    change IsUnit B ↔ IsUnit (e B)
    exact ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩
  have hi : finrank K (E K) = 3 := by simp [E]
  rw [unit, Function.Bijective, LinearMap.injective_iff_surjective, and_self,
    ← LinearMap.range_eq_top]
  constructor
  · intro h
    by_contra! gt
    apply h
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top, hi]; omega)
  · intro le e
    rw [e, finrank_top, hi] at le
    omega

/-- Operator norm for the Euclidean norms on the two copies of K³. -/
def op (B : M K) := ‖B.toEuclideanLin.toContinuousLinearMap‖

/-- The basis vectors e₃,e₂,e₁ map into the orthonormal directions
e₁,e₃,-e₂, with lengths 6,5,2. Truncating at rank two is optimal. -/
theorem distance_to_singular :
    Orthonormal K (v K) ∧ Orthonormal K (u K) ∧
    (∀ i, (A K).toEuclideanLin (v K i) = (lengths i : K) • u K i) ∧
    (∃ d : SVD (A K).toEuclideanLin 3 3, d.σ = ![6,5,2]) ∧
    IsLeast {r : ℝ | ∃ B : M K, ¬ IsUnit B ∧ op K (A K - B) = r} 2 := by
  refine ⟨input K, output K, images K, ⟨axes K,rfl⟩, ?_⟩
  obtain ⟨L, _, rl, hit, best⟩ := lowRank (axes K) 2
  have eq : ‖((A K).toEuclideanLin - L).toContinuousLinearMap‖ = 2 := hit
  constructor
  · let B : M K := Matrix.toEuclideanLin.symm L
    have e : B.toEuclideanLin = L := Matrix.toEuclideanLin.apply_symm_apply L
    refine ⟨B, (rank K B).mpr (by rwa [e]), ?_⟩
    rwa [op, map_sub, e]
  · rintro _ ⟨B, ns, rfl⟩
    rw [op, map_sub, ← eq]
    exact best _ ((rank K B).mp ns)

end
end Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms2.Singular
