import Arche.Lessons.Linear.SU2CoversSO3

namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Lines
open Matrix hiding vec
open Arche.Lessons.Linear.SU2CoversSO3 Module
open scoped Quaternion ComplexConjugate
noncomputable section

abbrev Axis := {u : Fin 3 → ℝ // u ⬝ᵥ u = 1}
abbrev Space := Fin 2 → ℂ
abbrev Line := {L : Submodule ℂ Space // finrank ℂ L = 1}
abbrev SU := specialUnitaryGroup (Fin 2) ℂ

def eig (u : Axis) := Module.End.eigenspace (psi (vec u.val)).mulVecLin Complex.I

lemma mem (u : Axis) (v : Space) :
    v ∈ eig u ↔ psi (vec u.val) *ᵥ v = Complex.I • v :=
  Module.End.mem_eigenspace_iff

lemma rank (u : Axis) : finrank ℂ (eig u) = 1 := by
  let A := psi (vec u.val) - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have det : A.det = 0 := by
    have d := psi_det (vec u.val)
    rw [norm_vec, u.property, Complex.ofReal_one] at d
    have tr : psi (vec u.val) 0 0 + psi (vec u.val) 1 1 = 0 := by
      apply Complex.ext <;> simp [psi, vec]
    rw [det_fin_two] at d
    simp [A, det_fin_two]
    linear_combination d - Complex.I * tr + Complex.I_sq
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  have pos : 0 < finrank ℂ (eig u) := by
    apply Submodule.finrank_pos.mpr
    intro he
    have hmem : v ∈ eig u := by
      rw [mem]
      simpa [A, sub_mulVec, smul_mulVec, sub_eq_zero] using h
    exact hv (by simpa [he] using hmem)
  have lt : eig u < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have eq (i : Fin 2) := (mem u (Pi.single i 1)).mp (by simp [he])
    have e0 := congrFun (eq 0) 0
    have e1 := congrFun (eq 1) 1
    simp [mulVec_single, psi, vec] at e0 e1
    have a := congrArg Complex.im e0
    have b := congrArg Complex.im e1
    simp at a b
    linarith
  have less := Submodule.finrank_lt_finrank_of_lt lt
  simp [Space] at less
  omega

#check Submodule.exists_mem_ne_zero_of_ne_bot
#check Matrix.eq_zero_of_mulVec_eq_zero
#check Matrix.mulVec_mulVec
#check Submodule.finrank_span_singleton
#check unitary.coe_inv
