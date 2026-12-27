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
  have hc : k.val*n.val = n.val*k.val := congrArg Subtype.val (IsMulCommutative.is_comm.comm k n)
  apply Subtype.ext
  rw [MulAut.conjNormal_apply,MulAut.conjNormal_apply,he,mul_inv_rev,
    mul_assoc g k.val n.val,hc]
  group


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
variable [IsMulCommutative N]
variable [Fintype (G ⧸ N)]

lemma correct (co : (Nat.card N).Coprime (Fintype.card (G ⧸ N)))
    (s : G ⧸ N → G) (hs : ∀ x, QuotientGroup.mk' N (s x) = x) :
    ∃ t : G ⧸ N →* G, ∀ x, QuotientGroup.mk' N (t x) = x := by
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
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
    rw [show s y = (s x)⁻¹ * (s x * (u y).val * (s x)⁻¹ * (u x).val * (u (x*y)).val⁻¹ * s (x*y)) by rw [h,inv_mul_cancel_left]]
    group
  refine ⟨MonoidHom.mk' t ht,fun x => ?_⟩
  change QuotientGroup.mk' N ((u x).val⁻¹ * s x) = x
  rw [map_mul,map_inv,in_kernel.mp (u x).property,hs,inv_one,one_mul]

lemma average_two (co : (Nat.card N).Coprime (Fintype.card (G ⧸ N)))
    (h k : G ⧸ N →* G) (hh : ∀ x, QuotientGroup.mk' N (h x) = x)
    (hk : ∀ x, QuotientGroup.mk' N (k x) = x) :
    ∃ v : N, ∀ x, k x = v.val * h x * v.val⁻¹ := by
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
  let c (x : G ⧸ N) : N := ⟨k x * (h x)⁻¹,
    in_kernel.mpr (by rw [map_mul,map_inv,hh,hk,mul_inv_cancel])⟩
  have hc (x y) : c (x*y) = c x * MulAut.conjNormal (h x) (c y) := by
    apply Subtype.ext
    simp only [c,coe_mul,MulAut.conjNormal_apply,map_mul]; group
  let w := ∏ y, c y
  let v := (powCoprime co).symm w
  have hv : v ^ Fintype.card (G ⧸ N) = w := (powCoprime co).apply_symm_apply _
  refine ⟨v,fun x => ?_⟩
  have hw : w = c x ^ Fintype.card (G ⧸ N) * MulAut.conjNormal (h x) w := by
    have e := Finset.prod_congr (s₁:=Finset.univ) rfl (fun y _ => hc x y)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← map_prod] at e
    exact (Equiv.prod_comp (Equiv.mulLeft x) c).symm.trans e
  have he : c x = v * (MulAut.conjNormal (h x) v)⁻¹ := by
    apply (powCoprime co).injective
    rw [powCoprime_apply,powCoprime_apply,mul_pow,inv_pow,← map_pow (MulAut.conjNormal (H:=N) (h x)),hv]
    exact eq_mul_inv_iff_mul_eq.mpr hw.symm
  have e := congrArg Subtype.val he
  simp only [c,coe_mul,coe_inv,MulAut.conjNormal_apply] at e
  rw [mul_inv_eq_iff_eq_mul.mp e]
  group

end Products

lemma from_section [Finite G] (t : G ⧸ N →* G) (ht : ∀ x, QuotientGroup.mk' N (t x) = x) :
    IsComplement' N t.range := by
  have inj : Function.Injective t := Function.LeftInverse.injective
    (show Function.LeftInverse (QuotientGroup.mk' N) t from ht)
  apply isComplement'_of_card_mul_and_disjoint
  · rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv,← N.index_eq_card,N.card_mul_index]
  · rw [Subgroup.disjoint_def]
    rintro _ hg ⟨x,rfl⟩
    rw [show x = 1 from (ht x).symm.trans (in_kernel.mp hg),map_one]

lemma to_section {H : Subgroup G} (h : N.IsComplement' H) :
    ∃ t : G ⧸ N →* G, (∀ x, QuotientGroup.mk' N (t x) = x) ∧ t.range = H := by
  let e := h.symm.QuotientMulEquiv
  refine ⟨H.subtype.comp e.toMonoidHom,fun x => e.symm_apply_apply x,?_⟩
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact (e x).property
  · intro hg
    exact ⟨e.symm ⟨g,hg⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem certificate [Finite G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (co : (Nat.card N).Coprime N.index) :
    (∃ H, N.IsComplement' H) ∧
    ∀ H K : Subgroup G, N.IsComplement' H → N.IsComplement' K →
      ∃ v : N, H.map (MulAut.conj v.val).toMonoidHom = K := by
  classical
  let _ := Fintype.ofFinite (G ⧸ N)
  rw [index_eq_card,Nat.card_eq_fintype_card (α:=G ⧸ N)] at co
  constructor
  · obtain ⟨t,ht⟩ := correct co Quotient.out QuotientGroup.out_eq'
    exact ⟨_,from_section t ht⟩
  · intro H K hH hK
    obtain ⟨h,hh,rfl⟩ := to_section hH
    obtain ⟨k,hk,rfl⟩ := to_section hK
    obtain ⟨v,hv⟩ := average_two co h k hh hk
    refine ⟨v,?_⟩
    ext g
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,hv x⟩
    · rintro ⟨x,rfl⟩
      exact ⟨h x,⟨x,rfl⟩,(hv x).symm⟩

end Arche.Lessons.Astra.SolvableSchurZassenhaus1.Average
