import Mathlib

/-! Definitions of the cluster `ring-lie-structure`, and the facts of linear algebra which its
proofs cite: the decomposition of an operator into a diagonalisable and a nilpotent part
(`lin.operator.jordan-chevalley`). -/
namespace Arche.Lessons.LieStructure.Shared
open Module Polynomial

section Operators
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An operator is diagonalisable: the space is the sum of its eigenspaces. -/
def Diag (T : End ℂ V) : Prop := ⨆ a : ℂ, T.eigenspace a = ⊤

variable [FiniteDimensional ℂ V]

lemma diag_iff (T : End ℂ V) : Diag T ↔ T.IsSemisimple := by
  constructor
  · intro h
    have fin : {a | T.HasEigenvalue a}.Finite := End.finite_hasEigenvalue T
    let P : ℂ[X] := ∏ a ∈ fin.toFinset, (X - C a)
    have sq : Squarefree P := by
      have := (separable_prod_X_sub_C_iff' (s := fin.toFinset) (f := fun a : ℂ => a)).mpr
        (fun _ _ _ _ e => e)
      exact this.squarefree
    refine End.isSemisimple_of_squarefree_aeval_eq_zero sq ?_
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← h, iSup_le_iff]
    intro a x hx
    rw [LinearMap.mem_ker]
    by_cases z : x = 0
    · rw [z, map_zero]
    have ev : T.HasEigenvector a x := ⟨hx, z⟩
    rw [End.aeval_apply_of_hasEigenvector ev]
    have : P.eval a = 0 := by
      rw [eval_prod]
      apply Finset.prod_eq_zero (i := a)
      · simpa using End.hasEigenvalue_of_hasEigenvector ev
      · simp
    rw [this, zero_smul]
  · exact fun h => h.iSup_eigenspace_eq_top

/-- A polynomial without constant term does for the diagonalisable part. -/
lemma noConstant {D S N : End ℂ V} (e : D = S + N) (hN : IsNilpotent N) {p : ℂ[X]}
    (hp : S = aeval D p) : ∃ P : ℂ[X], P.coeff 0 = 0 ∧ S = aeval D P := by
  by_cases inj : ∀ v, D v = 0 → v = 0
  · -- the minimal polynomial has a constant term
    have ne : (minpoly ℂ D).eval 0 ≠ 0 := by
      intro r
      have ev := End.hasEigenvalue_of_isRoot (f := D) (μ := 0) r
      obtain ⟨v, hv⟩ := ev.exists_hasEigenvector
      exact hv.2 (inj v (by simpa using hv.apply_eq_smul))
    refine ⟨p - C (p.eval 0 / (minpoly ℂ D).eval 0) * minpoly ℂ D, ?_, ?_⟩
    · rw [coeff_zero_eq_eval_zero]
      simp [ne]
    · simp [hp]
  · push Not at inj
    obtain ⟨v, hv, nv⟩ := inj
    refine ⟨p, ?_, hp⟩
    have sv : S v = p.eval 0 • v := by
      rw [hp]
      exact End.aeval_apply_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (by simpa using hv), nv⟩
    have nv' : N v = (-p.eval 0) • v := by
      have := LinearMap.congr_fun e v
      rw [hv, LinearMap.add_apply, sv] at this
      rw [neg_smul]; exact (neg_eq_of_add_eq_zero_right this.symm).symm
    have ev : N.HasEigenvalue (-p.eval 0) :=
      End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr nv', nv⟩
    have := ev.isNilpotent_of_isNilpotent hN
    rw [coeff_zero_eq_eval_zero]
    simpa using this.eq_zero

/-- `lin.operator.jordan-chevalley`, with polynomials without constant term. -/
lemma parts (D : End ℂ V) : ∃ (S N : End ℂ V) (P Q : ℂ[X]), Diag S ∧ IsNilpotent N ∧ D = S + N ∧
    Commute S N ∧ P.coeff 0 = 0 ∧ Q.coeff 0 = 0 ∧ S = aeval D P ∧ N = aeval D Q := by
  obtain ⟨N, -, S, hS, nil, ss, e⟩ := D.exists_isNilpotent_isSemisimple
  rw [add_comm] at e
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hS
  obtain ⟨p, hp⟩ := hS
  obtain ⟨P, hP, eP⟩ := noConstant e nil hp.symm
  have eN : N = aeval D (X - P) := by
    rw [map_sub, aeval_X, ← eP]; nth_rewrite 1 [e]; abel
  refine ⟨S, N, P, X - P, (diag_iff S).mpr ss, nil, e, ?_, hP, by simp [hP], eP, eN⟩
  rw [eP, eN]
  exact Commute.of_map (f := RingHom.id _) Function.injective_id
    ((commute_iff_eq _ _).mpr (by simp only [RingHom.id_apply, ← map_mul, mul_comm]))

lemma parts_unique {S N S' N' : End ℂ V} (h : S + N = S' + N') (hS : Diag S) (hN : IsNilpotent N)
    (c : Commute S N) (hS' : Diag S') (hN' : IsNilpotent N') (c' : Commute S' N') :
    S = S' ∧ N = N' := by
  rw [add_comm S, add_comm S'] at h
  exact (End.isNilpotent_isSemisimple_unique hN ((diag_iff S).mp hS) hN' ((diag_iff S').mp hS')
    c.symm c'.symm h).symm
end Operators

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- `s` is semisimple: `ad s` is diagonalisable. -/
def Semi (s : L) : Prop := Diag (LieAlgebra.ad ℂ L s)
/-- `n` is nilpotent: `ad n` is nilpotent. -/
def Nil (n : L) : Prop := IsNilpotent (LieAlgebra.ad ℂ L n)

end Arche.Lessons.LieStructure.Shared
