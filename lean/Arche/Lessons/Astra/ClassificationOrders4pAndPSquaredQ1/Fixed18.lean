import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Split18

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Fixed18

open Models Models.Label Split18 Arche.Drills.Items.TwoRunsPSquaredQ

variable {P : Type*} [CommGroup P]

def plus (β : MulAut P) : Subgroup P := β.toMonoidHom.eqLocus (MonoidHom.id P)
def minus (β : MulAut P) : Subgroup P := β.toMonoidHom.eqLocus (MulEquiv.inv P).toMonoidHom

lemma parts (size : Nat.card P = 9) (β : MulAut P) (sqβ : ∀ v, β (β v) = v) :
    ∃ e : P ≃* plus β × minus β, ∀ v, e (β v) = ((e v).1,(e v).2⁻¹) := by
  let m : plus β × minus β →* P :=
    { toFun := fun x => x.1.val * x.2.val
      map_one' := one_mul _
      map_mul' := fun x y => mul_mul_mul_comm _ _ _ _ }
  have bij : Function.Bijective m := by
    constructor
    · apply (injective_iff_map_eq_one m).mpr
      rintro ⟨x,y⟩ h
      change x.val * y.val = 1 at h
      have ex : x.val = y.val⁻¹ := eq_inv_of_mul_eq_one_left h
      have hx : β x.val = x.val := x.property
      have hy : β y.val = y.val⁻¹ := y.property
      rw [ex,map_inv,hy,inv_inv] at hx
      have yy : y.val * y.val = 1 := inv_eq_iff_mul_eq_one.mp hx.symm
      have pow : y.val ^ 9 = 1 := by rw [← size]; exact pow_card_eq_one'
      rw [show (9 : ℕ) = 2 * 4 + 1 by decide,pow_succ,pow_mul,sq,yy,one_pow,one_mul] at pow
      exact Prod.ext (Subtype.ext (show x.val = 1 by rw [ex,pow,inv_one])) (Subtype.ext pow)
    · intro v
      let f : plus β := ⟨v * β v,show β (v * β v) = v * β v by rw [map_mul,sqβ,mul_comm]⟩
      let g : minus β := ⟨v * (β v)⁻¹,show β (v * (β v)⁻¹) = (v * (β v)⁻¹)⁻¹ by
        rw [map_mul,map_inv,sqβ,mul_inv_rev,inv_inv]⟩
      refine ⟨(f^5,g^5),?_⟩
      change (v * β v)^5 * (v * (β v)⁻¹)^5 = v
      have pow : v ^ 9 = 1 := by rw [← size]; exact pow_card_eq_one'
      rw [← mul_pow,mul_mul_mul_comm,mul_inv_cancel,mul_one,← sq,← pow_mul,
        show (2*5 : ℕ) = 9+1 by decide,pow_succ,pow,one_mul]
  let e := (MulEquiv.ofBijective m bij).symm
  refine ⟨e,fun v => ?_⟩
  apply e.symm.injective
  rw [e.symm_apply_apply]
  have z : (e v).1.val * (e v).2.val = v := e.symm_apply_apply v
  change β v = (e v).1.val * (e v).2.val⁻¹
  exact (congrArg β z.symm).trans ((map_mul β _ _).trans
    (congrArg₂ (· * ·) (show β (e v).1.val = (e v).1.val from (e v).1.property)
      (show β (e v).2.val = (e v).2.val⁻¹ from (e v).2.property)))

lemma solve (size : Nat.card P = 9) (β : MulAut P) (sqβ : ∀ v, β (β v) = v) : Fits β := by
  obtain ⟨e,h⟩ := parts size β sqβ
  have prod := Nat.card_congr e.toEquiv
  rw [size,Nat.card_prod] at prod
  have possibilities : Nat.card (minus β) = 1 ∨ Nat.card (plus β) = 1 ∨
      Nat.card (plus β) = 3 ∧ Nat.card (minus β) = 3 := by
    have d : Nat.card (minus β) ∣ 9 := ⟨Nat.card (plus β),prod.trans (mul_comm _ _)⟩
    obtain ⟨i,hi,t⟩ := (Nat.dvd_prime_pow Nat.prime_three (m := 2)).mp d
    interval_cases i <;> norm_num at t <;> norm_num [t] at prod ⊢ <;> omega
  rcases possibilities with a|a|⟨a,c⟩
  · have := (Nat.card_eq_one_iff_unique.mp a).1
    apply trivialCase size
    intro v
    exact e.injective ((h v).trans (Prod.ext rfl (Subsingleton.elim _ _)))
  · have := (Nat.card_eq_one_iff_unique.mp a).1
    apply inversionCase size
    intro v
    apply e.injective
    rw [h,map_inv]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  · obtain ⟨u⟩ := equiv_C Nat.prime_three a
    obtain ⟨w⟩ := equiv_C Nat.prime_three c
    refine ⟨mixed,e.trans (MulEquiv.prodCongr u w),fun v => ?_⟩
    change (u (e (β v)).1,w (e (β v)).2) = (u (e v).1,(w (e v).2)⁻¹)
    rw [h]; exact Prod.ext rfl (map_inv _ _)

theorem certificate {G : Type*} [Group G] (hG : Nat.card G = 18) : Result G :=
  classify solve hG

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Fixed18
