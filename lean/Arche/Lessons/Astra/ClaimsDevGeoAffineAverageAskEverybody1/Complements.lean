import Mathlib.GroupTheory.Complement
import Mathlib.Tactic
namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Complements
open Subgroup

/-- Match the two sections of G/A. Their differences form a crossed
homomorphism. The unique N-th root of its product conjugates the sections. -/
theorem two_complements {G : Type*} [Group G] (A K : Subgroup G) [A.Normal]
    [IsMulCommutative A] [Finite K] (hK : K.IsComplement' A)
    (bij : Function.Bijective (fun a : A => a ^ Nat.card K))
    (L : Subgroup G) (hL : L.IsComplement' A) :
    ∃ a : A, L = K.map (MulAut.conj (a : G)).toMonoidHom := by
  classical
  let := Fintype.ofFinite K
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  let σ : K ≃* L := hK.QuotientMulEquiv.symm.trans hL.QuotientMulEquiv
  have mem (k : K) : (σ k : G) * (k : G)⁻¹ ∈ A := by
    have e : QuotientGroup.mk' A (σ k) = QuotientGroup.mk' A k :=
      hL.QuotientMulEquiv.symm_apply_apply (hK.QuotientMulEquiv.symm k)
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' A _ = 1
    rw [map_mul, map_inv, e, mul_inv_cancel]
  let d : K → A := fun k => ⟨_, mem k⟩
  have hd (k : K) : (d k : G) = (σ k : G) * (k : G)⁻¹ := rfl
  have cross (k j : K) : d (k*j) = d k * MulAut.conjNormal (k : G) (d j) := by
    apply Subtype.ext
    simp only [hd, map_mul, Subgroup.coe_mul, MulAut.conjNormal_apply]
    group
  obtain ⟨a, ha⟩ := bij.2 (∏ k : K, d k)
  change a ^ Nat.card K = ∏ k : K, d k at ha
  have eq (k : K) : a = d k * MulAut.conjNormal (k : G) a := by
    apply bij.1
    change a ^ Nat.card K = (d k * MulAut.conjNormal (k : G) a) ^ Nat.card K
    rw [mul_pow, ← map_pow, ha]
    calc
      _ = ∏ j : K, d (k*j) := (Equiv.prod_comp (Equiv.mulLeft k) d).symm
      _ = _ := by simp_rw [cross k]; rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Nat.card_eq_fintype_card, map_prod]
  have conj (k : K) : (σ k : G) = (MulAut.conj (a : G)) (k : G) := by
    have e := congrArg Subtype.val (eq k)
    simp only [Subgroup.coe_mul, hd, MulAut.conjNormal_apply] at e
    rw [MulAut.conj_apply]
    group at e
    rw [zpow_neg_one] at e
    calc
      _ = ((σ k : G) * a * (k : G)⁻¹) * k * (a : G)⁻¹ := by group
      _ = _ := by rw [← e]
  refine ⟨a, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := σ.surjective ⟨x,hx⟩
    exact ⟨k,k.property,(conj k).symm.trans (congrArg Subtype.val hk)⟩
  · rintro ⟨y,hy,rfl⟩
    exact (conj ⟨y,hy⟩) ▸ (σ ⟨y,hy⟩).property

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Complements
