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
    apply Nat.pos_of_ne_zero
    rw [ne_eq, Submodule.finrank_eq_zero]
    intro he
    have hmem : v ∈ eig u := by
      rw [mem]
      simpa only [A, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] using h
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
  simp at less
  omega

def line (u : Axis) : Line := ⟨eig u, rank u⟩

lemma witness (L : Line) : ∃ v ∈ L.val, v ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro h
  have : finrank ℂ L.val = 1 := L.property
  exact Nat.one_ne_zero (this.symm.trans (Submodule.finrank_eq_zero.mpr h))

lemma inj : Function.Injective line := by
  intro u w he
  obtain ⟨v,hv,ne⟩ := witness (line u)
  have a := (mem u v).mp hv
  rw [he] at hv
  have b := (mem w v).mp hv
  have z : vec u.val - vec w.val = 0 := by
    by_contra hn
    apply ne
    apply Matrix.eq_zero_of_mulVec_eq_zero (M := psi (vec u.val - vec w.val))
    · rw [psi_det]
      exact_mod_cast Quaternion.normSq_ne_zero.mpr hn
    rw [map_sub, sub_mulVec, a, b, sub_self]
  exact Subtype.ext (by simpa only [part_vec] using congrArg part (sub_eq_zero.mp z))

def rotate (q : Q) (u : Axis) : Axis := ⟨mat q *ᵥ u.val, ((pureStep q).2.1 _).trans u.property⟩

lemma equivariant (q : Q) (u : Axis) (v : Space) :
    psi q.val *ᵥ v ∈ eig (rotate q u) ↔ v ∈ eig u := by
  have d : (psi q.val).det ≠ 0 := by rw [psi_det, norm_one]; simp
  rw [mem, mem, ← Matrix.mulVec_injective_of_det_ne_zero d |>.eq_iff (a := psi (vec u.val) *ᵥ v)]
  change psi (vec (mat q *ᵥ u.val)) *ᵥ _ = _ ↔ _
  rw [(pureStep q).1, mulVec_mulVec, ← psi_mul, mul_assoc (q.val * _),
    (Unitary.mem_iff.mp q.property).1, mul_one, psi_mul, ← mulVec_mulVec, mulVec_smul]

def north : Axis := ⟨![1,0,0], by simp [dotProduct, Fin.sum_univ_succ]⟩
def e : Space := ![1,0]

lemma north_mem : e ∈ eig north := by
  rw [mem]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [e, north, psi, vec, mulVec, dotProduct, Fin.sum_univ_succ]

def lift (v : Space) : Quaternion ℝ :=
  ⟨(v 0).re, (v 0).im, -(v 1).re, (v 1).im⟩

lemma col (v : Space) : psi (lift v) *ᵥ e = v := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [e, lift, psi, mulVec, dotProduct, Fin.sum_univ_succ]

lemma ontoLine : Function.Surjective line := by
  intro L
  obtain ⟨v,hv,ne⟩ := witness L
  have hn : lift v ≠ 0 := by
    intro hz
    apply ne
    rw [← col v, hz, map_zero, zero_mulVec]
  have pos : 0 < Quaternion.normSq (lift v) :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hn).symm
  let r := (Real.sqrt (Quaternion.normSq (lift v)))⁻¹
  have hr : r ≠ 0 := by unfold r; positivity
  let q : Q := ⟨r • lift v, (unit_iff _).mpr (by
    rw [Quaternion.normSq_smul, show r^2 = (Quaternion.normSq (lift v))⁻¹ by
      unfold r; rw [inv_pow, Real.sq_sqrt pos.le], inv_mul_cancel₀ pos.ne'])⟩
  have hw := (equivariant q north e).mpr north_mem
  change psi (r • lift v) *ᵥ e ∈ _ at hw
  rw [map_smul, smul_mulVec, col] at hw
  have hv' : v ∈ eig (rotate q north) := by
    rw [mem] at hw ⊢
    rw [mulVec_smul, smul_comm Complex.I r] at hw
    exact (smul_right_injective Space hr) hw
  refine ⟨rotate q north, Subtype.ext ?_⟩
  have eq (S : Line) (hs : v ∈ S.val) : ℂ ∙ v = S.val :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem ..).mpr hs)
      ((finrank_span_singleton ne).trans S.property.symm)
  exact (eq (line _) hv').symm.trans (eq L hv)

lemma polar_eig (u : Axis) (a : ℝ) (ha : 0 < a) (hb : a < Real.pi) (v : Space) :
    v ∈ eig u ↔ (su2 (polar u.val u.property a)).val *ᵥ v =
      Complex.exp (a * Complex.I) • v := by
  change _ ↔ psi (Real.cos a • (1 : Quaternion ℝ) + Real.sin a • vec u.val) *ᵥ v = _
  rw [mem, map_add, map_smul, map_smul, psi_one, add_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, add_right_inj]
  exact (smul_right_injective Space (Real.sin_pos_of_pos_of_lt_pi ha hb).ne').eq_iff.symm

theorem certificate :
    ∃ B : Axis ≃ Line,
      (∀ (M : SU) (u : Axis) (v : Space),
        M.val *ᵥ v ∈ (B (rotate (su2.symm M) u)).val ↔ v ∈ (B u).val) ∧
      (∀ (u : Axis) (a : ℝ), 0 < a → a < Real.pi → ∀ v : Space,
        v ∈ (B u).val ↔ (su2 (polar u.val u.property a)).val *ᵥ v =
          Complex.exp (a * Complex.I) • v) := by
  refine ⟨Equiv.ofBijective line ⟨inj, ontoLine⟩, ?_, polar_eig⟩
  intro M u v
  obtain ⟨q,rfl⟩ := su2.surjective M
  rw [su2.symm_apply_apply]
  exact equivariant q u v

end
end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Lines
