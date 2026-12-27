import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrder1.Forms

open Subgroup
variable {G : Type*} [Group G]

abbrev Pair := Fin 4 × Bool

def word (a b : G) (x : Pair) : G := a ^ x.1.val * (if x.2 then b else 1)

-- Exponents reduced modulo four. The extra term w is the exponent of b².
def prod (w : ℕ) (x y : Pair) : Pair :=
  (⟨(x.1.val + (if x.2 then 4 - y.1.val else y.1.val) +
      (if x.2 && y.2 then w else 0)) % 4, Nat.mod_lt _ (by decide)⟩, xor x.2 y.2)

lemma unique (n : Nat.card G = 8) (a b : G) (ha : orderOf a = 4)
    (hb : b ∉ zpowers a) : Function.Bijective (word a b) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [n]; decide)
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Pair,n]⟩
  have inj (i k : Fin 4) (e : a^i.val = a^k.val) : i = k :=
    Fin.ext (pow_injOn_Iio_orderOf (x:=a) (by rw [Set.mem_Iio,ha]; exact i.isLt)
      (by rw [Set.mem_Iio,ha]; exact k.isLt) e)
  have diff (i k : Fin 4) (e : a^i.val * b = a^k.val) : False := by
    apply hb
    rw [eq_inv_mul_of_mul_eq e]
    exact (zpowers a).mul_mem ((zpowers a).inv_mem (npow_mem_zpowers _ _)) (npow_mem_zpowers _ _)
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  cases j <;> cases l <;> simp [word] at e ⊢
  · exact inj i k e
  · exact diff k i e.symm
  · exact diff i k e
  · exact inj i k e

lemma rule (a b : G) (ha : orderOf a = 4) (hi : b*a*b⁻¹ = a⁻¹)
    (w : ℕ) (hw : b^2 = a^w) (x y : Pair) :
    word a b (prod w x y) = word a b x * word a b y := by
  have move (k : Fin 4) : b * a^k.val = a^(4-k.val) * b := by
    have e : (MulAut.conj b) (a ^ k.val) = (a⁻¹)^k.val := by
      rw [map_pow, show MulAut.conj b a = a⁻¹ from hi]
    have en : a^(4-k.val) = (a⁻¹)^k.val := by
      rw [inv_pow, ← mul_eq_one_iff_eq_inv, ← pow_add, Nat.sub_add_cancel k.isLt.le,
        ← ha, pow_orderOf_eq_one]
    rw [en]
    exact (mul_inv_eq_iff_eq_mul.mp e)
  have red (m : ℕ) : a^(m%4) = a^m := by rw [← ha,pow_mod_orderOf]
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  cases j <;> cases l <;> simp [prod,word,red,pow_add,← hw,sq, mul_assoc]
  · exact (move k).symm
  · rw [← mul_assoc b,move,mul_assoc]

lemma compare {H : Type*} [Group H] (a b : G) (r s : H) (w : ℕ)
    (hG : Function.Bijective (word a b)) (hH : Function.Bijective (word r s))
    (p : ∀ x y, word a b (prod w x y) = word a b x * word a b y)
    (q : ∀ x y, word r s (prod w x y) = word r s x * word r s y) :
    Nonempty (G ≃* H) := by
  let e := (Equiv.ofBijective _ hG).symm.trans (Equiv.ofBijective _ hH)
  have he (x : Pair) : e (word a b x) = word r s x :=
    congrArg (word r s) ((Equiv.ofBijective _ hG).symm_apply_apply x)
  refine ⟨⟨e,?_⟩⟩
  intro g h
  obtain ⟨x,rfl⟩ := hG.2 g
  obtain ⟨y,rfl⟩ := hG.2 h
  change e _ = e _ * e _
  rw [← p,he,he,he,q]

theorem certificate (n : Nat.card G = 8) (a b : G) (ha : orderOf a = 4)
    (hb : b ∉ zpowers a) (hi : b*a*b⁻¹ = a⁻¹) :
    (b^2 = 1 → Nonempty (G ≃* DihedralGroup 4)) ∧
    (b^2 = a^2 → Nonempty (G ≃* QuaternionGroup 2)) := by
  have bij := unique n a b ha hb
  constructor
  · intro h
    refine compare a b (.r 1) (.sr 0) 0 bij ?_ (rule a b ha hi 0 (by simpa using h)) ?_
    · rw [Nat.bijective_iff_injective_and_card]
      exact ⟨by unfold Function.Injective; decide +kernel,
        by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,DihedralGroup.card]; decide⟩
    · decide +kernel
  · intro h
    refine compare a b (.a 1) (.xa 0) 2 bij ?_ (rule a b ha hi 2 h) ?_
    · rw [Nat.bijective_iff_injective_and_card]
      exact ⟨by unfold Function.Injective; decide +kernel,
        by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,QuaternionGroup.card]; decide⟩
    · decide +kernel

end Arche.Lessons.Astra.ClassificationOrder1.Forms
