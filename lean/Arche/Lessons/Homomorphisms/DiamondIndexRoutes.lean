import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Basic

namespace Arche.Lessons.Homomorphisms.DiamondIndexRoutes
open scoped Pointwise
open QuotientGroup
variable {G : Type*} [Group G] (H K : Subgroup G)

private def transport {α : Type*} {s t : Set α} (e : s = t) : s ≃ t :=
  Equiv.cast (congrArg (fun u : Set α => ↥u) e)

private def meetEquiv : K.subgroupOf H ≃ ↥(H ⊓ K : Subgroup G) where
  toFun x := ⟨x.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- s1, s2: both directions of the same coset criterion.
private noncomputable def matchCosets :
    H ⧸ K.subgroupOf H ≃ (mk '' (H : Set G) : Set (G ⧸ K)) := by
  let f : H → (mk '' (H : Set G) : Set (G ⧸ K)) := fun h => ⟨h.val,h,h.property,rfl⟩
  have same (a b : H) : (a : H ⧸ K.subgroupOf H) = b ↔ f a = f b := by
    rw [Subtype.ext_iff,QuotientGroup.eq]
    exact (QuotientGroup.eq (s := K) (a := a.val) (b := b.val)).symm
  let g := Quotient.lift f (fun a b e => (same a b).mp (Quotient.sound e))
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro a b
    exact Quotient.inductionOn₂ a b (fun x y => (same x y).mpr)
  · rintro ⟨_,x,hx,rfl⟩
    exact ⟨mk (⟨x,hx⟩ : H),rfl⟩

theorem matching :
    (∃ e : H ⧸ K.subgroupOf H ≃ (mk '' (H : Set G) : Set (G ⧸ K)),
      ∀ a : H, (e (mk a)).val = mk a.val) ∧
    (H : Set G)*K = (mk : G → G ⧸ K) ⁻¹' (mk '' (H : Set G)) ∧
    Nonempty (↥((H : Set G)*K) ≃ K × (H ⧸ K.subgroupOf H)) ∧
    (Finite H → Finite K → Nat.card ↥((H : Set G)*K) =
      Nat.card H * Nat.card K / Nat.card ↥(H ⊓ K : Subgroup G)) ∧
    (∀ P : Subgroup G, (P : Set G) = (H : Set G)*K →
      Cardinal.mk (P ⧸ K.subgroupOf P) = Cardinal.mk (H ⧸ K.subgroupOf H)) := by
  -- s3: preimage is precisely the union of the meeting cosets.
  have union := preimage_image_mk_eq_mul K (H : Set G)
  let e := matchCosets H K
  -- s4: disjoint blocks, each a copy of K.
  let blocks := (transport union.symm).trans
    ((preimageMkEquivSubgroupProdSet K _).trans (Equiv.prodCongr (Equiv.refl _) e.symm))
  refine ⟨⟨e,fun _ => rfl⟩,union.symm,⟨blocks⟩,?_,?_⟩
  · intro fh fk
    let _ : Finite ↥(H ⊓ K : Subgroup G) := Finite.of_equiv _ (meetEquiv H K)
    have lag := Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf H)
    rw [Nat.card_congr (meetEquiv H K)] at lag
    rw [Nat.card_congr blocks,Nat.card_prod, mul_comm (Nat.card H),lag,← mul_assoc,
      Nat.mul_div_cancel _ Nat.card_pos]
  -- s5
  · intro P p
    have same : (mk : G → G ⧸ K) '' (P : Set G) = mk '' (H : Set G) := by
      rw [p,← union,Set.image_preimage_eq_of_subset]
      exact Set.image_subset_range _ _
    exact Cardinal.mk_congr (((matchCosets P K).trans (transport same)).trans e.symm)

theorem counting [Finite H] [Finite K] :
    Nat.card ↥((H : Set G)*K) = Nat.card H * Nat.card K / Nat.card ↥(H ⊓ K : Subgroup G) ∧
    ∀ P : Subgroup G, (P : Set G) = (H : Set G)*K →
      (K.subgroupOf P).index = (K.subgroupOf H).index := by
  classical
  -- s1: choose one pair over each product.
  let S := (H : Set G)*K
  let μ : H × K → S := fun p => ⟨p.1.val*p.2.val,_,p.1.property,_,p.2.property,rfl⟩
  have onto : Function.Surjective μ := by
    rintro ⟨_,a,ha,b,hb,rfl⟩
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩
  -- s2
  have fibre (x : S) : Nonempty (↥(H ⊓ K : Subgroup G) ≃ {p // μ p = x}) := by
    obtain ⟨⟨a,b⟩,rfl⟩ := onto x
    let F : ↥(H ⊓ K : Subgroup G) → {p // μ p = μ (a,b)} := fun y =>
      ⟨(⟨a.val*y.val,H.mul_mem a.property y.property.1⟩,
        ⟨y.val⁻¹*b.val,K.mul_mem (K.inv_mem y.property.2) b.property⟩),
        Subtype.ext (by simp [μ,mul_assoc])⟩
    refine ⟨Equiv.ofBijective F ⟨?_,?_⟩⟩
    · intro u v e
      have d : a.val*u.val = a.val*v.val := congrArg (fun p => p.val.1.val) e
      exact Subtype.ext (mul_left_cancel d)
    · rintro ⟨⟨c,d⟩,e⟩
      have eq : c.val*d.val = a.val*b.val := congrArg Subtype.val e
      have y : a.val⁻¹*c.val = b.val*d.val⁻¹ := by
        calc
          _ = a.val⁻¹*(c.val*d.val)*d.val⁻¹ := by simp [mul_assoc]
          _ = _ := by rw [eq]; simp
      refine ⟨⟨_,H.mul_mem (H.inv_mem a.property) c.property,
        y.symm ▸ K.mul_mem b.property (K.inv_mem d.property)⟩,
        Subtype.ext (Prod.ext (Subtype.ext (mul_inv_cancel_left _ _)) (Subtype.ext ?_))⟩
      change (a.val⁻¹*c.val)⁻¹*b.val = d.val
      rw [y]; simp [mul_assoc]
  -- s3
  let e := (Equiv.sigmaFiberEquiv μ).symm.trans
    ((Equiv.sigmaCongrRight fun x => (fibre x).some.symm).trans (Equiv.sigmaEquivProd _ _))
  have count : Nat.card H * Nat.card K = Nat.card S * Nat.card ↥(H ⊓ K : Subgroup G) := by
    simpa only [Nat.card_prod] using Nat.card_congr e
  let _ : Finite ↥(H ⊓ K : Subgroup G) := Finite.of_equiv _ (meetEquiv H K)
  refine ⟨by rw [count,Nat.mul_div_cancel _ Nat.card_pos],?_⟩
  -- s4: Lagrange and cancellation of positive orders.
  intro P p
  have inc : K ≤ P := by
    intro k hk
    change k ∈ (P : Set G)
    rw [p]
    exact ⟨1,H.one_mem,k,hk,one_mul _⟩
  have a := (K.subgroupOf P).index_mul_card
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inc).toEquiv] at a
  have b := (K.subgroupOf H).index_mul_card
  rw [Nat.card_congr (meetEquiv H K)] at b
  have c : Nat.card S = Nat.card P := Nat.card_congr (transport p.symm)
  rw [c,← a,← b,mul_assoc,mul_comm (Nat.card ↥(H ⊓ K : Subgroup G)),← mul_assoc] at count
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (Nat.eq_of_mul_eq_mul_right Nat.card_pos count.symm)

end Arche.Lessons.Homomorphisms.DiamondIndexRoutes
