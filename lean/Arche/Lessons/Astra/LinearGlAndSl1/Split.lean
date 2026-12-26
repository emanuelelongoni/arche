import Mathlib
namespace Arche.Lessons.Astra.LinearGlAndSl1.Split
open Matrix Subgroup
noncomputable section

variable {F : Type*} [Field F] {n : ℕ}
    (B : Subgroup (Matrix.GeneralLinearGroup (Fin n) F))
    (hB : ∀ g, g ∈ B ↔ ∀ i j, j < i → g.val i j = 0)

include hB in
lemma nonzero (b : B) (i : Fin n) : b.val.val i i ≠ 0 := by
  have h := GeneralLinearGroup.det_ne_zero b.val
  rw [det_of_isUpperTriangular ((hB _).mp b.property)] at h
  exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)

include hB in
lemma entry (b c : B) (i : Fin n) :
    (b*c).val.val i i = b.val.val i i * c.val.val i i := by
  change (b.val.val * c.val.val) i i = _
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [(hB _).mp b.property i j lt,zero_mul]
    · rw [(hB _).mp c.property j i gt,mul_zero]
  · simp

def delta : B →* (Fin n → Fˣ) where
  toFun b i := Units.mk0 _ (nonzero B hB b i)
  map_one' := by
    funext i
    apply Units.ext
    change (1 : Matrix (Fin n) (Fin n) F) i i = 1
    simp
  map_mul' b c := funext fun i => Units.ext (entry B hB b c i)

def tau : (Fin n → Fˣ) →* B :=
  GeneralLinearGroup.diagonal.codRestrict B (fun t => (hB _).mpr (by
    intro i j lt
    rw [GeneralLinearGroup.coe_diagonal_apply_apply,ite_eq_right lt.ne']))

lemma diagonal (t : Fin n → Fˣ) (i j : Fin n) :
    (tau B hB t).val.val i j = if i = j then (t i).val else 0 := rfl

lemma section_eq (t : Fin n → Fˣ) : delta B hB (tau B hB t) = t := by
  funext i
  apply Units.ext
  change (tau B hB t).val.val i i = _
  rw [diagonal,ite_eq_left rfl]

lemma onto : Function.Surjective (delta B hB) := fun t => ⟨_,section_eq B hB t⟩

abbrev U := (delta B hB).ker
abbrev T := (tau B hB).range

lemma unitriangular (b : B) : b ∈ U B hB ↔ ∀ i, b.val.val i i = 1 := by
  rw [U,MonoidHom.mem_ker]
  exact ⟨fun h i => congrArg Units.val (congrFun h i),fun h => funext fun i => Units.ext (h i)⟩

lemma diagonal_iff (b : B) : b ∈ T B hB ↔ ∀ i j, i ≠ j → b.val.val i j = 0 := by
  constructor
  · rintro ⟨t,rfl⟩ i j ne
    rw [diagonal,ite_eq_right ne]
  · intro h
    refine ⟨delta B hB b,Subtype.ext (Units.ext (Matrix.ext ?_))⟩
    intro i j
    rw [diagonal]
    split
    · subst j; rfl
    · exact (h i j ‹i ≠ j›).symm

lemma complement : (U B hB).IsComplement' (T B hB) := by
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · apply Subgroup.disjoint_def.mpr
    rintro _ h ⟨t,rfl⟩
    change delta B hB (tau B hB t) = 1 at h
    rw [section_eq] at h
    rw [h,map_one]
  · apply Set.eq_univ_iff_forall.mpr
    intro b
    let t := tau B hB (delta B hB b)
    have mem : b*t⁻¹ ∈ U B hB := by
      rw [U,MonoidHom.mem_ker,map_mul,map_inv,show delta B hB t = _ from section_eq B hB _,
        mul_inv_cancel]
    exact ⟨b*t⁻¹,mem,t,⟨_,rfl⟩,inv_mul_cancel_right _ _⟩

theorem certificate :
    (∀ b i, (delta B hB b i).val = b.val.val i i) ∧
    Function.Surjective (delta B hB) ∧
    (∀ t, delta B hB (tau B hB t) = t) ∧
    (∀ b : B, b ∈ U B hB ↔ ∀ i, b.val.val i i = 1) ∧
    (∀ b : B, b ∈ T B hB ↔ ∀ i j, i ≠ j → b.val.val i j = 0) ∧
    (U B hB).Normal ∧
    (∃ e : (B ⧸ U B hB) ≃* (Fin n → Fˣ), ∀ b : B,
      e (QuotientGroup.mk b) = delta B hB b) ∧
    (U B hB).IsComplement' (T B hB) ∧
    (∀ b : B, ∃! p : U B hB × T B hB, p.1.val * p.2.val = b) ∧
    (∃ α : T B hB →* MulAut (U B hB), ∃ e : SemidirectProduct (U B hB) (T B hB) α ≃* B,
      ∀ u t, e ⟨u,t⟩ = u.val * t.val) := by
  have c := complement B hB
  exact ⟨fun _ _ => rfl,onto B hB,section_eq B hB,unitriangular B hB,diagonal_iff B hB,
    inferInstance,⟨QuotientGroup.quotientKerEquivOfSurjective _ (onto B hB),fun _ => rfl⟩,
    c,fun b => Function.Bijective.existsUnique c b,
    _,SemidirectProduct.mulEquivSubgroup c,fun _ _ => rfl⟩

end
end Arche.Lessons.Astra.LinearGlAndSl1.Split
