import Mathlib

namespace Arche.Lessons.Astra.ClaimsRotations1.Index
noncomputable section

open Module MeasureTheory

def times (a : ℂ) (ha : a ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun x := a*x
  invFun y := a⁻¹*y
  left_inv x := by dsimp; rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  right_inv y := by dsimp; rw [← mul_assoc,mul_inv_cancel₀ ha,one_mul]
  map_add' x y := mul_add a x y
  map_smul' r x := by simp [Complex.real_smul,mul_left_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

lemma index (a : ℂ) (ha : a ≠ 0) (h : ∀ x ∈ L, a*x ∈ L) :
    (L.toAddSubgroup.relIndex
      (ZLattice.comap ℝ L (times a ha).toLinearMap).toAddSubgroup : ℝ) =
      Complex.normSq a := by
  let e := times a ha
  let M := ZLattice.comap ℝ L e.toLinearMap
  have le : L ≤ M := fun x hx => h x hx
  rw [← ZLattice.covolume_div_covolume_eq_relIndex' L M le]
  let b := Free.chooseBasis ℤ L
  let c := b.ofZLatticeComap ℝ L e.toLinearEquiv
  let b₀ := b.ofZLatticeBasis ℝ L
  rw [div_eq_iff (ZLattice.covolume_ne_zero M volume),
    ZLattice.covolume_eq_det_mul_measureReal L volume b b₀,
    ZLattice.covolume_eq_det_mul_measureReal M volume c b₀]

  have comp : ((↑) ∘ b : _ → ℂ) = (Algebra.lmul ℝ ℂ a) ∘ ((↑) ∘ c : _ → ℂ) := by
    funext i
    exact (e.apply_symm_apply (b i)).symm
  rw [comp, Basis.det_comp, ← Algebra.norm_apply, Algebra.norm_complex_apply,abs_mul,
    abs_of_nonneg (Complex.normSq_nonneg _),mul_assoc]


lemma quotient (a : ℂ) (ha : a ≠ 0) (h : ∀ x ∈ L, a*x ∈ L) :
    (({q : ℂ ⧸ L.toAddSubgroup | ∃ x : ℂ, ↑x = q ∧ a*x ∈ L} : Set _).ncard : ℝ) =
      Complex.normSq a := by
  let M := (ZLattice.comap ℝ L (times a ha).toLinearMap).toAddSubgroup
  have e := M.relIndex_ker (QuotientAddGroup.mk' L.toAddSubgroup)
  rw [QuotientAddGroup.ker_mk'] at e
  rw [← index L a ha h,e]
  congr 1
  rw [← Nat.card_coe_set_eq]
  apply congrArg Nat.card
  congr 1
  ext q
  change (∃ x : ℂ, ↑x = q ∧ a*x ∈ L) ↔ ∃ x : ℂ, a*x ∈ L ∧ ↑x = q
  simp only [and_comm]


lemma partition {ι α : Type} (s : Finset ι) (f : ι → Set α)
    (fin : ∀ i ∈ s, (f i).Finite)
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have sub := Finset.subset_insert a s
    have fs : ∀ i ∈ s, (f i).Finite := fun i hi => fin i (sub hi)
    have h : Disjoint (f a) (⋃ i ∈ s, f i) := by
      refine Set.disjoint_left.mpr fun x hx h => ?_
      obtain ⟨j,hj,he⟩ := Set.mem_iUnion₂.mp h
      exact Set.disjoint_left.mp (dis a (by simp) j (sub hj) (by rintro rfl; contradiction)) hx he
    rw [Finset.sum_insert ha, ← ih fs (fun i hi j hj => dis i (sub hi) j (sub hj))]
    simp only [Finset.mem_insert,Set.iUnion_iUnion_eq_or_left]
    exact Set.ncard_union_eq h (fin _ (by simp)) (s.finite_toSet.biUnion fs)

end
end Arche.Lessons.Astra.ClaimsRotations1.Index
