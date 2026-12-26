import Mathlib
import TauCeti.LinearAlgebra.End.JordanChain.Basic

namespace Arche.Lessons.Astra.TreatisesNew.Planes
open Module Module.End LinearMap
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def part (f : End ℂ V) (z : ℂ) : End ℂ (f.maxGenEigenspace z) :=
  (f - z • 1).restrict (by exact mapsTo_genEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f z) z ⊤)

omit [FiniteDimensional ℂ V] in
lemma nullity (f : End ℂ V) (z : ℂ) (k : ℕ) :
    finrank ℂ (ker (part f z ^ k)) = finrank ℂ (ker ((f - z • 1) ^ k)) := by
  let S := f.maxGenEigenspace z
  have h : ker ((f - z • 1) ^ k) ≤ S := fun _ hx => mem_genEigenspace_top.mpr ⟨k, hx⟩
  unfold part
  erw [Module.End.pow_restrict, ker_restrict]
  have e := (Submodule.equivMapOfInjective S.subtype S.subtype_injective
    ((ker ((f - z • 1) ^ k)).comap S.subtype)).finrank_eq
  rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr h] at e
  exact e

set_option maxHeartbeats 1000000
open DirectSum in
theorem criterion (f g : End ℂ V) :
    (∃ e : V ≃ₗ[ℂ] V, e.conj f = g) ↔
      ∀ (z : ℂ) (k : ℕ), finrank ℂ (range ((f - z • 1) ^ k)) =
        finrank ℂ (range ((g - z • 1) ^ k)) := by
  classical
  have rn (a : End ℂ V) := a.finrank_range_add_finrank_ker
  constructor
  · rintro ⟨e, rfl⟩ z k
    have hc : e.conj (f - z • 1) = e.conj f - z • 1 := by ext; simp
    have he := e.finrank_ker_conj ((f - z • 1) ^ k)
    rw [LinearEquiv.conj_pow, hc] at he
    have a := rn ((e.conj f - z • 1) ^ k)
    rw [he] at a
    exact Nat.add_right_cancel ((rn ((f - z • 1) ^ k)).trans a.symm)
  intro h
  have localEq (z : ℂ) : ∃ e : f.maxGenEigenspace z ≃ₗ[ℂ] g.maxGenEigenspace z,
      e.conj (part f z) = part g z := by
    apply (exists_linearEquiv_conj_eq_iff (f.isNilpotent_restrict_genEigenspace_top z)
      (g.isNilpotent_restrict_genEigenspace_top z)).mpr
    intro k
    change finrank ℂ (ker (part f z ^ k)) = finrank ℂ (ker (part g z ^ k))
    rw [nullity, nullity]
    have a := rn ((f - z • 1) ^ k)
    rw [h z k] at a
    exact Nat.add_left_cancel (a.trans (rn ((g - z • 1) ^ k)).symm)
  choose u hu using localEq
  let decomp (a : End ℂ V) := LinearEquiv.ofBijective (coeLinearMap a.maxGenEigenspace)
    (isInternal_submodule_of_iSupIndep_of_iSup_eq_top a.independent_maxGenEigenspace
      a.iSup_maxGenEigenspace_eq_top)
  let e := (decomp f).symm.trans ((congrLinearEquiv u).trans (decomp g))
  have agree (z : ℂ) (x : f.maxGenEigenspace z) : e x = u z x := by
    have ev (a : End ℂ V) (y : a.maxGenEigenspace z) :
        decomp a (lof ℂ ℂ (fun j => ↥(a.maxGenEigenspace j)) z y) = y :=
      coeLinearMap_lof _ _ _
    change decomp g (congrLinearEquiv u ((decomp f).symm x)) = _
    rw [← ev f x, LinearEquiv.symm_apply_apply, coe_congrLinearEquiv, lmap_lof]
    exact ev g _
  have top : ⊤ ≤ ker (e.toLinearMap.comp f - g.comp e.toLinearMap) := by
    rw [← f.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro z x hx
    let y : f.maxGenEigenspace z := ⟨x, hx⟩
    have a := congrArg (fun p : End ℂ (g.maxGenEigenspace z) => p (u z y)) (hu z)
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at a
    have b := agree z (part f z y)
    rw [a] at b
    change e (f x - z • x) = g (u z y) - z • (u z y : V) at b
    rw [map_sub, map_smul, ← agree z y] at b
    exact mem_ker.mpr (sub_eq_zero.mpr (sub_left_inj.mp b))
  refine ⟨e, ?_⟩
  apply LinearMap.ext
  intro x
  have a := sub_eq_zero.mp (mem_ker.mp (top (show e.symm x ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)))
  simpa using a

theorem matrices {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), e.conj A.toLin' = B.toLin') ↔
      ∀ (z : ℂ) (k : ℕ), ((A - z • 1) ^ k).rank = ((B - z • 1) ^ k).rank := by
  rw [criterion]
  have r (M : Matrix (Fin n) (Fin n) ℂ) : M.rank = finrank ℂ (range M.toLin') := by
    rw [M.rank_eq_finrank_range_toLin (Pi.basisFun ℂ _) (Pi.basisFun ℂ _), Matrix.toLin_eq_toLin']
  have ident (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (k : ℕ) :
      ((M - z • 1) ^ k).toLin' = (M.toLin' - z • 1) ^ k := by
    change ((M - z • 1) ^ k).mulVecLin = _
    rw [Matrix.mulVecLin_pow]
    congr 1
    apply LinearMap.ext
    intro x
    change (M - z • 1).mulVec x = M.mulVec x - z • x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have R (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (k : ℕ) :
      ((M - z • 1) ^ k).rank = finrank ℂ (range ((M.toLin' - z • 1) ^ k)) := by
    rw [r, ident M z k]
  exact forall_congr' fun z => forall_congr' fun k => by rw [R A z k, R B z k]

end
end Arche.Lessons.Astra.TreatisesNew.Planes
