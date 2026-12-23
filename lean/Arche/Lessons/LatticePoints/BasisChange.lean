import Mathlib
open MeasureTheory MeasureTheory.Measure Module Matrix Set Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Arche.Lessons.LatticePoints.BasisChange

variable {n : ℕ}
abbrev M (d : ℕ) (R : Type) := Matrix (Fin d) (Fin d) R
abbrev ι := Int.castRingHom ℝ
def lattice (V : M n ℝ) := range fun x : Fin n → ℤ => V *ᵥ (ι ∘ x)

lemma columns {W V : M n ℝ} (h : lattice W ⊆ lattice V) :
    ∃ U : M n ℤ, W = V * ι.mapMatrix U := by
  have oneCol (j : Fin n) : W.col j ∈ lattice V := by
    apply h
    refine ⟨Pi.single j 1, ?_⟩
    change W *ᵥ _ = _
    rw [show ι ∘ (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) by
      ext i; simp [Pi.single_apply, ι, apply_ite], mulVec_single_one]
  choose u hu using oneCol
  refine ⟨of (fun i j => u j i), ?_⟩
  ext i j
  exact (congrFun (hu j) i).symm

lemma inclusion (V : M n ℝ) (U : M n ℤ) :
    lattice (V * ι.mapMatrix U) ⊆ lattice V := by
  rintro _ ⟨x,rfl⟩
  refine ⟨U *ᵥ x, ?_⟩
  change V *ᵥ _ = (V * _) *ᵥ _
  rw [← mulVec_mulVec]
  exact congrArg (V *ᵥ ·) (funext (ι.map_mulVec U x))

lemma forward (V W : M n ℝ) (hv : V.det ≠ 0) (h : lattice W = lattice V) :
    ∃ U : M n ℤ, W = V * ι.mapMatrix U ∧ (U.det = 1 ∨ U.det = -1) := by
  obtain ⟨U,hu⟩ := columns h.le
  obtain ⟨D,hd⟩ := columns h.ge
  have eq : V * ι.mapMatrix (U * D) = V := by
    rw [map_mul, ← mul_assoc, ← hu, ← hd]
  have inv : ι.mapMatrix (U * D) = 1 := by
    have hh := congrArg (V⁻¹ * ·) eq
    simpa [← mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv)] using hh
  have prod : U.det * D.det = 1 := by
    have hi := congrArg Matrix.det inv
    rw [← RingHom.map_det, det_mul, det_one] at hi
    exact_mod_cast (show ((U.det * D.det : ℤ) : ℝ) = 1 from hi)
  exact ⟨U,hu,Int.eq_one_or_neg_one_of_mul_eq_one prod⟩

lemma backward (V : M n ℝ) (U : M n ℤ) (h : U.det = 1 ∨ U.det = -1) :
    lattice (V * ι.mapMatrix U) = lattice V ∧ |(V * ι.mapMatrix U).det| = |V.det| := by
  let D := U.det • U.adjugate
  have inv : U * D = 1 := by
    unfold D
    rw [ Matrix.mul_smul, mul_adjugate, smul_smul]
    rcases h with e|e <;> simp [e]
  constructor
  · refine Subset.antisymm (inclusion V U) ?_
    have back := inclusion (V * ι.mapMatrix U) D
    rw [mul_assoc, ← map_mul, inv, map_one, mul_one] at back
    exact back
  · rw [det_mul, ← RingHom.map_det, abs_mul]
    rcases h with e|e <;> simp [e]

/-- geo.lattice.basis-change.proof. Both directions, covolume and the half-open box. -/
theorem cert (V W : M n ℝ) (hv : V.det ≠ 0) :
    ((W.det ≠ 0 ∧ lattice W = lattice V) ↔
      ∃ U : M n ℤ, W = V * ι.mapMatrix U ∧ (U.det = 1 ∨ U.det = -1)) ∧
    (lattice W = lattice V → |W.det| = |V.det|) ∧
    volume (V.toLin' '' (univ.pi fun _ => Ico (0 : ℝ) 1)) = ENNReal.ofReal |V.det| := by
  refine ⟨⟨fun h => forward V W hv h.2, ?_⟩, ?_, ?_⟩
  · rintro ⟨U,rfl,h⟩
    have hh := backward V U h
    exact ⟨fun e => hv (abs_eq_zero.mp (hh.2.symm.trans (by rw [e, abs_zero]))), hh.1⟩
  · intro h
    obtain ⟨U,rfl,hu⟩ := forward V W hv h
    exact (backward V U hu).2
  · rw [addHaar_image_linearMap, LinearMap.det_toLin']
    simp [volume_pi, Measure.pi_pi]
end Arche.Lessons.LatticePoints.BasisChange
