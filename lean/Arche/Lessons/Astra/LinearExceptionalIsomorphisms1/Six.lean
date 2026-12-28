import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Involutions

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Six

open Arche.Lessons.Astra.LinearTransvections1
open Arche.Lessons.CertFour.LinBasics.Centre
open Module Matrix Subgroup Conjugate CountTrans Involutions
open scoped MatrixGroups

noncomputable section
variable {F : Type*} [Field F]

private lemma common (A B : Trans F) :
    ∃ v : V F, v ≠ 0 ∧ A.val.val *ᵥ v = v ∧ B.val.val *ᵥ v = v := by
  obtain ⟨u,f,hf,_,_,a⟩ := A.property
  obtain ⟨w,g,hg,_,_,b⟩ := B.property
  have d := Dual.finrank_ker_add_one_of_ne_zero hf
  have e := Dual.finrank_ker_add_one_of_ne_zero hg
  have s := Submodule.finrank_sup_add_finrank_inf_eq f.ker g.ker
  have l := (f.ker ⊔ g.ker).finrank_le
  have dim : finrank F (Fin 3 → F) = 3 := by simp
  have : Nontrivial ↥(f.ker ⊓ g.ker) :=
    Module.finrank_pos_iff.mp (by omega : 0 < finrank F ↥(f.ker ⊓ g.ker))
  obtain ⟨v,nv⟩ := exists_ne (0 : ↥(f.ker ⊓ g.ker))
  have h₁ : f v.val = 0 := v.property.1
  have h₂ : g v.val = 0 := v.property.2
  exact ⟨v.val,fun he => nv (Subtype.ext he),by simp [a,h₁],by simp [b,h₂]⟩

lemma separated : Function.Injective (fun A : Trans F => proj F A.val) := by
  intro A B e
  let z := A.val * B.val⁻¹
  have ez : proj F z = 1 := by
    change proj F A.val = proj F B.val at e
    simp [z,e]
  have cent : z ∈ center SL(3,F) := (QuotientGroup.eq_one_iff _).mp ez
  obtain ⟨c,_,hz⟩ := ((byTransvections F 3 (by decide)).2.1.1 z.val).mp ⟨z,cent,rfl⟩
  obtain ⟨v,nv,av,bv⟩ := common A B
  have eq : z * B.val = A.val := inv_mul_cancel_right _ _
  have h : z.val *ᵥ v = v := by
    calc
      _ = z.val *ᵥ (B.val.val *ᵥ v) := congrArg _ bv.symm
      _ = v := by
        rw [mulVec_mulVec]
        change (z * B.val).val *ᵥ v = v
        rw [eq,av]
  rw [hz,smul_mulVec,one_mulVec] at h
  have hc : c = 1 := smul_left_injective F nv (h.trans (one_smul F v).symm)
  have z₁ : z = 1 := Subtype.ext (by rw [hz,hc,one_smul]; rfl)
  rwa [z₁,one_mul,eq_comm,Subtype.val_inj] at eq

variable [Finite F]

lemma central (h : Nat.card F = 4) (x : PSL(3,F)) (hx : orderOf x = 2) :
    Nat.card (centralizer {x}) = 64 := by
  have eq : conjugatesOf x = {y : PSL(3,F) | orderOf y = 2} := by
    ext y
    change IsConj x y ↔ orderOf y = 2
    constructor
    · intro e
      obtain ⟨g,hg⟩ := isConj_iff.mp e
      exact (congrArg orderOf hg.symm).trans (((MulAut.conj g).orderOf_eq x).trans hx)
    · exact (projective h).2.2 x y hx
  have size := (centralizer ({x} : Set PSL(3,F))).index_mul_card
  rw [index_centralizer_eq_ncard,eq,Set.ncard_ofPred,(projective h).2.1,(sizes h).2.2] at size
  omega

lemma noSix (h : Nat.card F = 4) (x : PSL(3,F)) : orderOf x ≠ 6 := by
  intro hx
  have three : orderOf (x^2) = 3 := by
    rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) (by rw [hx]; decide),hx]
  have two : orderOf (x^3) = 2 := by
    rw [orderOf_pow_of_dvd (by decide : 3 ≠ 0) (by rw [hx]; decide),hx]
  have mem : x^2 ∈ centralizer {x^3} :=
    mem_centralizer_singleton_iff.mpr ((Commute.refl x).pow_pow 2 3)
  have bad := orderOf_dvd_natCard (⟨_,mem⟩ : centralizer {x^3})
  rw [Subgroup.orderOf_mk,three,central h _ two] at bad
  exact (by decide : ¬ 3 ∣ 64) bad

theorem orders (h : Nat.card F = 4) :
    (∃ x : Eight.A, orderOf x = 6) ∧ (∃ x : Eight.A, orderOf x = 15) ∧
    Nat.card (Pair F) = 945 ∧ Nat.card (Trans F) = 315 ∧
    Function.Injective (fun A : Trans F => proj F A.val) ∧
    (∀ x : PSL(3,F), orderOf x = 2 → Nat.card (centralizer {x}) = 64) ∧
    (∀ x : PSL(3,F), orderOf x ≠ 6) ∧ ¬ Nonempty (PSL(3,F) ≃* Eight.A) := by
  refine ⟨Eight.orders.1,Eight.orders.2,(count h).1,(count h).2,separated,central h,noSix h,?_⟩
  rintro ⟨φ⟩
  obtain ⟨x,hx⟩ := Eight.orders.1
  exact noSix h (φ.symm x) ((φ.symm.orderOf_eq x).trans hx)

end
end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Six
