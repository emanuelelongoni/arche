import Mathlib
import Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.Power

open Subgroup Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices

variable {G : Type*} [Group G] {c b : G}

lemma forms (card : Nat.card G = 12) (hc : orderOf c = 3) (hb : orderOf b = 4) :
    Function.Bijective (fun z : Fin 3 × Fin 4 => c ^ z.1.val * b ^ z.2.val) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have dis : Disjoint (zpowers c) (zpowers b) := by
    apply disjoint_of_coprime_natCard
    rw [Nat.card_zpowers,Nat.card_zpowers,hc,hb]
    decide
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,card]⟩
  let f (z : Fin 3 × Fin 4) : zpowers c × zpowers b :=
    (⟨c ^ z.1.val,pow_mem (mem_zpowers _) _⟩,⟨b ^ z.2.val,pow_mem (mem_zpowers _) _⟩)
  intro u v e
  have a : f u = f v := mul_injective_of_disjoint dis e
  apply Prod.ext
  · have eq : c ^ u.1.val = c ^ v.1.val := congrArg (fun z => z.1.val) a
    exact Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio,hc]; exact u.1.isLt)
      (by rw [Set.mem_Iio,hc]; exact v.1.isLt) eq)
  · have eq : b ^ u.2.val = b ^ v.2.val := congrArg (fun z => z.2.val) a
    exact Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio,hb]; exact u.2.isLt)
      (by rw [Set.mem_Iio,hb]; exact v.2.isLt) eq)

lemma move (h : b * c = c^2 * b) (j k : ℕ) :
    b^j * c^k = c^(2^j * k) * b^j := by
  have e : b^j * c * (b^j)⁻¹ = c^(2^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_inv_rev,mul_assoc,← mul_assoc (b^j),mul_assoc b (b^j*c),
        ← mul_assoc (b^j*c),ih,← conj_pow,mul_inv_eq_iff_eq_mul.mpr h,
        ← pow_mul,pow_succ' 2]
  rw [pow_mul,← e,conj_pow,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]

def geom (j m : ℕ) := ∑ t ∈ Finset.range m, 2^(t*j)

lemma formula (h : b * c = c^2 * b) (i j m : ℕ) :
    (c^i * b^j)^m = c^(i * geom j m) * b^(m*j) := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    have e : geom j (m+1) = geom j m + 2^(m*j) := Finset.sum_range_succ _ _
    rw [pow_succ,ih,e,mul_add,mul_comm i (2^(m*j)),pow_add,Nat.succ_mul,pow_add,
      mul_assoc,← mul_assoc (b^(m*j)),move h]
    simp only [mul_assoc]

lemma summed (j m : ℕ) : (geom j m : ZMod 3) =
    if Even j then (m : ZMod 3) else if Even m then 0 else 1 := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    have e : geom j (m+1) = geom j m + 2^(m*j) := Finset.sum_range_succ _ _
    rw [e,Nat.cast_add,ih,Nat.cast_pow,Nat.cast_ofNat,show (2 : ZMod 3) = -1 by decide,
      Nat.mul_comm m j,pow_mul,Nat.cast_succ,Nat.even_add_one]
    rcases Nat.even_or_odd j with hj|hj
    · simp [hj,hj.neg_one_pow]
    · rw [if_neg hj.not_even,if_neg hj.not_even,hj.neg_one_pow]
      rcases Nat.even_or_odd m with hm|hm
      · simp [hm,hm.neg_one_pow]
      · simp [hm.not_even,hm.neg_one_pow]

#check ZMod.natCast_eq_natCast_iff
#check pow_eq_pow_iff_modEq
#check Commute.orderOf_mul_of_coprime
#check orderOf_mul_eq_mul_orderOf_of_coprime
#check orderOf_pow_of_dvd
#check Commute.pow_left
end Arche.Lessons.Astra.ZooDicyclicGroups1.Power
