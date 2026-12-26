import Mathlib
namespace Arche.Lessons.Astra.LinearProjectiveSpace1.Duality
open Module Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization
noncomputable section
variable {n : ℕ} {F : Type*} [Field F]
abbrev Vec (n : ℕ) (F : Type*) := Fin n → F
abbrev Point (n : ℕ) (F : Type*) [Field F] := ℙ F (Vec n F)
abbrev Hyper (n : ℕ) (F : Type*) [Field F] :=
  {H : Submodule F (Vec n F) // finrank F H + 1 = n}

def twist : GL (Fin n) F ≃* GL (Fin n) F :=
  (MulEquiv.inv' _).trans (GeneralLinearGroup.transposeMulEquiv _).symm

lemma twist_val (g : GL (Fin n) F) : (twist g).val = (g⁻¹).valᵀ := rfl

lemma involutive : Function.Involutive (twist (n := n) (F := F)) := by
  intro g
  apply Units.ext
  rw [twist_val, ← map_inv, twist_val, inv_inv, transpose_transpose]

abbrev form (v : Vec n F) := dotProductEquiv F (Fin n) v

def kernel (v : Vec n F) (hv : v ≠ 0) : Hyper n F :=
  ⟨LinearMap.ker (form v), by
    have hf : form v ≠ 0 := (dotProductEquiv F (Fin n)).map_ne_zero_iff.mpr hv
    simpa [Vec] using Module.Dual.finrank_ker_add_one_of_ne_zero hf⟩

lemma exists_row (H : Hyper n F) : ∃ v : Vec n F, ∃ hv : v ≠ 0, kernel v hv = H := by
  have ht : H.val < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    have hp := H.property
    rw [e] at hp
    simp [Vec] at hp
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_lt ht
  obtain ⟨f, hf, hw1⟩ := LinearMap.exists_extend_of_notMem (0 : H.val →ₗ[F] F) hw 1
  obtain ⟨v,hv⟩ := (dotProductEquiv F (Fin n)).surjective f
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [← hv, map_zero, LinearMap.zero_apply] at hw1
    exact zero_ne_one hw1
  refine ⟨v,hv0,Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · intro x hx
    change form v x = 0
    rw [show form v = f from hv]
    exact DFunLike.congr_fun hf (⟨x,hx⟩ : H.val)
  · exact Nat.add_right_cancel (H.property.trans (kernel v hv0).property.symm)

lemma unique_row {v u : Vec n F} (hv : v ≠ 0) (hu : u ≠ 0) :
    kernel v hv = kernel u hu ↔ ∃ c : Fˣ, c • u = v := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := LinearMap.surjective_iff_ne_zero.mpr
      (show form u ≠ 0 from (dotProductEquiv F (Fin n)).map_ne_zero_iff.mpr hu) 1
    have he : form u w = 1 := hw
    have hs : form v w • u = v := by
      apply (dotProductEquiv F (Fin n)).injective
      rw [map_smul]
      apply LinearMap.ext
      intro x
      have hx : x - form u x • w ∈ (kernel u hu).val := by
        change form u _ = 0
        rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]
      rw [← h] at hx
      change form v (x - form u x • w) = 0 at hx
      rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hx
      change form v w * form u x = form v x
      rw [mul_comm,← hx]
    have nz : form v w ≠ 0 := by intro h0; rw [h0,zero_smul] at hs; exact hv hs.symm
    exact ⟨Units.mk0 _ nz,hs⟩
  · rintro ⟨c,rfl⟩
    apply Subtype.ext
    ext x
    change form (c.val • u) x = 0 ↔ form u x = 0
    simp [form,c.ne_zero]

def plane (x : Point n F) : Hyper n F := kernel x.rep x.rep_ne_zero

lemma plane_mk {v : Vec n F} (hv : v ≠ 0) :
    plane (Projectivization.mk F v hv) = kernel v hv := by
  apply (unique_row _ _).mpr
  exact (mk_eq_mk_iff F _ _ _ _).mp (mk_rep _)

def delta : Hyper n F ≃ Point n F := (Equiv.ofBijective plane (by
  constructor
  · intro x y h
    have e := (mk_eq_mk_iff F _ _ x.rep_ne_zero y.rep_ne_zero).mpr
      ((unique_row _ _).mp h)
    rwa [mk_rep,mk_rep] at e
  · intro H
    obtain ⟨v,hv,rfl⟩ := exists_row H
    exact ⟨_,plane_mk hv⟩)).symm

lemma delta_kernel {v : Vec n F} (hv : v ≠ 0) :
    delta (kernel v hv) = Projectivization.mk F v hv :=
  delta.eq_symm_apply.mp (plane_mk hv).symm

abbrev act (g : GL (Fin n) F) := (GeneralLinearGroup.toLin g).toLinearEquiv

def move (g : GL (Fin n) F) (H : Hyper n F) : Hyper n F :=
  ⟨H.val.map (act g).toLinearMap,by rw [LinearEquiv.finrank_map_eq,H.property]⟩

lemma vec (g : GL (Fin n) F) (v : Vec n F) : g • v = g.val *ᵥ v := rfl

lemma move_kernel (g : GL (Fin n) F) {v : Vec n F} (hv : v ≠ 0) :
    move g (kernel v hv) = kernel (twist g • v) ((smul_ne_zero_iff_ne _).mpr hv) := by
  apply Subtype.ext
  change Submodule.map (act g).toLinearMap _ = _
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  change v ⬝ᵥ ((g⁻¹).val *ᵥ x) = 0 ↔ ((twist g • v) ⬝ᵥ x) = 0
  rw [vec,twist_val,mulVec_transpose,dotProduct_mulVec]

lemma equivariant (g : GL (Fin n) F) (H : Hyper n F) :
    delta (move g H) = twist g • delta H := by
  obtain ⟨v,hv,rfl⟩ := exists_row H
  rw [move_kernel,delta_kernel,delta_kernel,smul_mk]

theorem duality (n : ℕ) (F : Type*) [Field F] :
    (∀ g : GL (Fin n) F, (twist g).val = (g⁻¹).valᵀ ∧ twist (twist g) = g) ∧
    (∀ H : Hyper n F, ∃ v : Vec n F, ∃ hv : v ≠ 0, kernel v hv = H) ∧
    (∀ (v u : Vec n F) (hv : v ≠ 0) (hu : u ≠ 0),
      kernel v hv = kernel u hu ↔ ∃ c : Fˣ, c • u = v) ∧
    (∀ (v : Vec n F) (hv : v ≠ 0), delta (kernel v hv) = Projectivization.mk F v hv) ∧
    (∀ (g : GL (Fin n) F) (H : Hyper n F), delta (move g H) = twist g • delta H) :=
  ⟨fun g => ⟨twist_val g,involutive g⟩, exists_row,fun _ _ => unique_row,
    fun _ => delta_kernel,equivariant⟩

end
end Arche.Lessons.Astra.LinearProjectiveSpace1.Duality
