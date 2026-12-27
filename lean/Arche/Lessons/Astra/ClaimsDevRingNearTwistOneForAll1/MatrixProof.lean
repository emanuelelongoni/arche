import Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll1.IdealProof
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll1.MatrixProof
open Matrix
abbrev R := Zsqrtd (-5)
abbrev M := Matrix (Fin 2) (Fin 2) R
def E : M := !![-2, ⟨1,-1⟩; ⟨-1,-1⟩,3]
def row (A : M) : Ideal R := Ideal.span {A 0 0,A 0 1}

lemma right (A B : M) : row (A*B) ≤ row A := by
  have a : A 0 0 ∈ row A := Ideal.subset_span (by simp)
  have b : A 0 1 ∈ row A := Ideal.subset_span (by simp)
  have m (j) : (A*B) 0 j ∈ row A := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ a) (Ideal.mul_mem_right _ _ b)
  apply Ideal.span_le.mpr
  rintro x (rfl|h)
  · exact m 0
  · exact (show x = _ from h) ▸ m 1

lemma eqrow : row E = (Ideal.span {2, ⟨1,1⟩} : Ideal R) := by
  change Ideal.span {(-2 : R),⟨1,-1⟩} = _
  rw [Ideal.span_pair_comm,Ideal.span_pair_neg,Ideal.span_pair_comm]
  change Ideal.span {(2 : R),-(⟨1,1⟩ : R)+2*1} = _
  rw [Ideal.span_pair_add_left_mul,Ideal.span_pair_neg]

theorem main (bad : ¬ (Ideal.span {2, ⟨1,1⟩} : Ideal R).IsPrincipal) :
    E^2 = E ∧ ¬ ∃ W : M, IsUnit W ∧ (W⁻¹ * E * W).IsDiag := by
  constructor
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
  rintro ⟨W,u,h⟩
  let D := W⁻¹ * E * W
  have a : D 0 1 = 0 := h (by decide)
  have b : D 1 0 = 0 := h (by decide)
  have dz : D 0 0 * D 1 1 = 0 := by
    have zero : det E = 0 := by rw [det_fin_two]; rfl
    have hd : det D = 0 := by unfold D; rw [det_mul,det_mul,zero,mul_zero,zero_mul]
    rwa [det_fin_two,a,zero_mul,sub_zero] at hd
  have wm := W.mul_nonsing_inv ((isUnit_iff_isUnit_det W).mp u)
  have e : row E = row (W * D) := by
    rw [show W * D = E * W by unfold D; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,wm,one_mul]]
    apply le_antisymm _ (right E W)
    simpa only [Matrix.mul_assoc,wm,mul_one] using right (E*W) W⁻¹
  apply bad
  rw [← eqrow,e,row,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two,a,b]
  have hd := (Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0) _).mpr dz
  rw [Zsqrtd.norm_mul,mul_eq_zero,Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0),
    Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0)] at hd
  rcases hd with t|t <;> simp only [t,mul_zero,zero_add,add_zero,Ideal.span_insert_zero,
    Ideal.span_pair_zero] <;> infer_instance
theorem certificate : E^2 = E ∧ ¬ ∃ W : M, IsUnit W ∧ (W⁻¹ * E * W).IsDiag :=
  main IdealProof.nonprincipal

end Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll1.MatrixProof
