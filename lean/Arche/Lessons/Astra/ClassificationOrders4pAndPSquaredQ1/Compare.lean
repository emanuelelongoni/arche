import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.BasicRows
import Arche.Lessons.Products.OrderPQ

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Compare
open Distinct BasicRows Arche.Lessons.Products.OrderPQ
open Arche.Drills.Items.TwentyAndTwentyEight SemidirectProduct Subgroup Multiplicative
open scoped SemidirectProduct

noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] (i : (ZMod p)ˣ) (hi : orderOf i = 4)
abbrev F := C p ⋊[multiplierAction i hi.dvd] C 4
abbrev half : C 4 := ofAdd 2

lemma invert (x : C p) : multiplierAction i hi.dvd half x = x⁻¹ := by
  have sq : i.val^2 = -1 := by
    have e : (i.val^2)^2 = 1 := by
      rw [← pow_mul,← Units.val_pow_eq_pow_val,orderOf_dvd_iff_pow_eq_one.mp hi.dvd]
      rfl
    rcases sq_eq_one_iff.mp e with a | a
    · have h := orderOf_dvd_of_pow_eq_one (show i^2 = 1 from Units.ext a)
      omega
    · exact a
  rw [show half = ofAdd (1 : ZMod 4) ^ 2 by decide,map_pow,multiplierAction_generator,← map_pow]
  change ofAdd ((i^2).val * x.toAdd) = ofAdd (-x.toAdd)
  rw [Units.val_pow_eq_pow_val,sq,neg_one_mul]

lemma involution {g : F i hi} (h : g.right = half) : orderOf g = 2 := by
  apply orderOf_eq_prime
  · rw [sq]
    apply SemidirectProduct.ext
    · rw [mul_left,h,invert,one_left,mul_inv_cancel]
    · rw [mul_right,h,one_right]; decide
  · intro e
    rw [e,one_right] at h
    exact (by decide : (1 : C 4) ≠ half) h

lemma orders (odd : Odd p) (g : F i hi) :
    (orderOf g = 2 ↔ g.right = half) ∧ orderOf g ≠ 2*p := by
  have h3 : 3 ≤ p := by have := hp.out.two_le; obtain ⟨r,e⟩ := odd; omega
  by_cases h : g.right = half
  · rw [involution i hi h]; exact ⟨iff_of_true rfl h,by omega⟩
  by_cases h1 : g.right = 1
  · have eq : g = inl g.left := SemidirectProduct.ext rfl h1
    have hd := orderOf_dvd_natCard g.left
    rw [cardC] at hd
    rw [eq,orderOf_injective _ inl_injective,right_inl]
    have hn : (1 : C 4) ≠ half := by decide
    rcases (Nat.dvd_prime hp.out).mp hd with e | e <;> rw [e] <;> simp [hn] <;> omega
  have hg : (g^2).right = half := by
    rw [sq,mul_right]
    exact (by decide : ∀ x : C 4, x ≠ half → x ≠ 1 → x*x = half) _ h h1
  have ord : orderOf g = 4 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · intro e
      rw [show g^2 = 1 from e,one_right] at hg
      exact (by decide : (1 : C 4) ≠ half) hg
    · exact (pow_mul g 2 2).trans (orderOf_dvd_iff_pow_eq_one.mp (involution i hi hg).dvd)
  rw [ord]
  exact ⟨iff_of_false (by decide) h,by omega⟩

lemma trivialCentre (odd : Odd p) : center (F i hi) = ⊥ := by
  apply bot_unique
  intro g hg
  have comm := mem_center_iff.mp hg
  have left : g.left = 1 := by
    have t := congrArg SemidirectProduct.left (comm (inr half))
    simp only [mul_left,left_inr,right_inr,one_mul,map_one,mul_one,invert] at t
    by_contra hn
    have hd := orderOf_dvd_of_pow_eq_one (show g.left^2 = 1 by rw [sq,← t,inv_mul_cancel])
    rw [primeOrder _ hn] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.out.two_le
    obtain ⟨r,e⟩ := odd
    omega
  have right : g.right = 1 := by
    let j := g.right.toAdd
    have h : multiplierAction i hi.dvd g.right = 1 := by
      apply MulEquiv.ext
      intro x
      have t := congrArg SemidirectProduct.left (comm (inl x))
      simp only [mul_left,left_inl,right_inl,left,one_mul,map_one,mul_one] at t
      exact t.symm
    have hj : g.right = ofAdd (1 : ZMod 4) ^ j.val := by
      change ofAdd j = ofAdd (j.val • (1 : ZMod 4))
      rw [nsmul_one,ZMod.natCast_zmod_val]
    rw [hj,map_pow,multiplierAction_generator] at h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [(unitAut p).orderOf_eq,hi] at hd
    have z : j.val = 0 := by have := j.val_lt; omega
    rw [hj,z,pow_zero]
  exact mem_bot.mpr (SemidirectProduct.ext left right)

lemma faithful (odd : Odd p) : Row p (F i hi) true 1 p 0 := by
  refine row hp.out odd ?_ ?_ ?_ ?_ ?_
  · rw [SemidirectProduct.card,cardC,cardC,mul_comm]
  · rw [trivialCentre i hi odd,Subgroup.card_bot]
  · let e : {g : F i hi // orderOf g = 2} ≃ C p :=
      { toFun := fun g => g.val.left
        invFun := fun x => ⟨⟨x,half⟩,involution i hi rfl⟩
        left_inv := fun g => Subtype.ext (SemidirectProduct.ext rfl
          (((orders i hi odd g.val).1.mp g.property).symm))
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (cardC p)
  · have : IsEmpty {g : F i hi // orderOf g = 2*p} :=
      ⟨fun g => (orders i hi odd g.val).2 g.property⟩
    exact Nat.card_eq_zero_of_isEmpty
  · refine iff_of_true ⟨inr (ofAdd (1 : ZMod 4)),?_⟩ rfl
    rw [orderOf_injective _ inr_injective]
    exact ZMod.addOrderOf_one _

end
end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Compare
