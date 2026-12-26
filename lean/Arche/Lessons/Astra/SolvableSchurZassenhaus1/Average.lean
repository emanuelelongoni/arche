import Mathlib

namespace Arche.Lessons.Astra.SolvableSchurZassenhaus1.Average

open Subgroup
variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

lemma in_kernel {x : G} : x ∈ N ↔ QuotientGroup.mk' N x = 1 := by
  exact (SetLike.ext_iff.mp (QuotientGroup.ker_mk' N) _).symm.trans MonoidHom.mem_ker

-- The conjugation action on N does not depend on the representative.
lemma independent [IsMulCommutative N] {g h : G}
    (e : QuotientGroup.mk' N g = QuotientGroup.mk' N h) (n : N) :
    MulAut.conjNormal g n = MulAut.conjNormal h n := by
  let k : N := ⟨g⁻¹*h,in_kernel.mpr (by rw [map_mul,map_inv,e,inv_mul_cancel])⟩
  have he : h = g * k.val := (mul_inv_cancel_left g h).symm
  have hc : k.val*n.val = n.val*k.val := congrArg Subtype.val (mul_comm k n)
  apply Subtype.ext
  rw [MulAut.conjNormal_apply,MulAut.conjNormal_apply,he,mul_inv_rev,
    mul_assoc g k.val n.val,hc]
  group

variable [IsMulCommutative N]

-- Multiplication of representatives, measured in the kernel.
def defect (s : G ⧸ N → G) (hs : ∀ x, QuotientGroup.mk' N (s x) = x)
    (x y : G ⧸ N) : N :=
  ⟨s x * s y * (s (x*y))⁻¹,in_kernel.mpr (by rw [map_mul,map_inv,map_mul,hs,hs,hs,mul_inv_cancel])⟩

lemma cocycle (s : G ⧸ N → G) (hs : ∀ x, QuotientGroup.mk' N (s x) = x)
    (x y z : G ⧸ N) :
    defect s hs x y * defect s hs (x*y) z =
    MulAut.conjNormal (s x) (defect s hs y z) * defect s hs x (y*z) := by
  apply Subtype.ext
  simp only [coe_mul,MulAut.conjNormal_apply,defect,mul_assoc]
  group

section Products
variable [Fintype (G ⧸ N)]

lemma correct (co : (Nat.card N).Coprime (Fintype.card (G ⧸ N)))
    (s : G ⧸ N → G) (hs : ∀ x, QuotientGroup.mk' N (s x) = x) :
    ∃ t : G ⧸ N →* G, ∀ x, QuotientGroup.mk' N (t x) = x := by
  let d (x : G ⧸ N) := ∏ z, defect s hs x z
  let u (x : G ⧸ N) := (powCoprime co).symm (d x)
  have hu (x) : (u x) ^ Fintype.card (G ⧸ N) = d x := (powCoprime co).apply_symm_apply _
  have factor (x y) : defect s hs x y =
      MulAut.conjNormal (s x) (u y) * u x * (u (x*y))⁻¹ := by
    have e := Finset.prod_congr (s₁:=Finset.univ) rfl
      (fun z _ => cocycle s hs x y z)
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      ← map_prod] at e
    have re : (∏ z, defect s hs x (y*z)) = d x :=
      Equiv.prod_comp (Equiv.mulLeft y) (defect s hs x)
    rw [re] at e
    apply (powCoprime co).injective
    rw [powCoprime_apply,powCoprime_apply,mul_pow,mul_pow,inv_pow,← map_pow,hu,hu,hu]
    exact eq_mul_inv_iff_mul_eq.mpr e
  let t (x : G ⧸ N) := (u x).val⁻¹ * s x
  have ht (x y) : t (x*y) = t x * t y := by
    have e := congrArg Subtype.val (factor x y)
    simp only [defect,coe_mul,coe_inv,MulAut.conjNormal_apply] at e
    have h := eq_mul_inv_iff_mul_eq.mp e.symm
    unfold t
    rw [← h]
    group
  refine ⟨MonoidHom.mk' t ht,fun x => ?_⟩
  change QuotientGroup.mk' N ((u x).val⁻¹ * s x) = x
  rw [map_mul,map_inv,in_kernel.mp (u x).property,hs,inv_one,one_mul]

#check Finset.prod_congr
#check isComplement'_of_card_mul_and_disjoint
#check Subgroup.disjoint_def
#check Subgroup.index_eq_card
#check MonoidHom.card_range_of_injective
#check MonoidHom.ofInjective
#check QuotientGroup.mk'_surjective
#check Subgroup.IsComplement'.QuotientMulEquiv
#check QuotientGroup.mk_out
#check QuotientGroup.out_eq'
