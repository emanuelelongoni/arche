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
      have e : b^(j+1) * c * (b^(j+1))⁻¹ = b * (b^j * c * (b^j)⁻¹) * b⁻¹ := by
        rw [pow_succ',mul_inv_rev]; simp only [mul_assoc]
      rw [e,ih,← conj_pow,mul_inv_eq_iff_eq_mul.mpr h,← pow_mul,pow_succ' 2]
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
      Nat.mul_comm m j,pow_mul,Nat.cast_succ]
    simp only [Nat.even_add_one]
    rcases Nat.even_or_odd j with hj|hj
    · simp [hj,hj.neg_one_pow]
    · simp only [ite_eq_right (Nat.not_even_iff_odd.mpr hj),hj.neg_one_pow]
      rcases Nat.even_or_odd m with hm|hm
      · simp [hm,hm.neg_one_pow]
      · simp [Nat.not_even_iff_odd.mpr hm,hm.neg_one_pow]

lemma reduced (hc : orderOf c = 3) (h : b * c = c^2 * b) (i j m : ℕ) :
    (c^i * b^j)^m =
      if Even j then c^(i*m) * b^(m*j)
      else if Even m then b^(m*j) else c^i * b^(m*j) := by
  let s : ℕ := if Even j then m else if Even m then 0 else 1
  have eq : c ^ (i * geom j m) = c ^ (i * s) := by
    rw [pow_eq_pow_iff_modEq,hc,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,summed]
    unfold s
    split_ifs <;> simp
  rw [formula h,eq]
  unfold s
  split_ifs <;> simp

lemma standard {a b : G} (d : IsDicyclic 3 a b) (i : ℤ) (m k : ℕ) :
    (a^i)^m = a^(i*m) ∧ (a^i*b)^(2*k) = a^(3*k) ∧
    (a^i*b)^(2*k+1) = a^(i+3*k) * b := by
  have inv : b * a^i = (a^i)⁻¹ * b := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← conj_zpow,d.invert,inv_zpow]
  have e : (a^i*b)^2 = a^3 := by
    rw [sq,mul_assoc,← mul_assoc b,inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
      ← sq,d.square (by decide)]
  have ev : (a^i*b)^(2*k) = a^(3*k) := by rw [pow_mul,e,← pow_mul]
  refine ⟨?_,ev,?_⟩
  · rw [zpow_mul,zpow_natCast]
  · rw [pow_succ,ev,← mul_assoc,zpow_add,← zpow_natCast a (3*k),Nat.cast_mul,Nat.cast_ofNat]
    exact congrArg (· * b) (Commute.zpow_zpow (Commute.refl a) _ _).eq

lemma dictionary (card : Nat.card G = 12) (hc : orderOf c = 3) (hb : orderOf b = 4)
    (h : b * c = c^2 * b) : (c^2*b^2)^2 = c ∧ IsDicyclic 3 (c^2*b^2) b := by
  have c4 : c^4 = c := by
    calc c^4 = c^3*c := pow_succ _ _
         _ = c := by rw [← hc,pow_orderOf_eq_one,one_mul]
  have b4 : b^4 = 1 := by rw [← hb,pow_orderOf_eq_one]
  have comm : Commute (c^2) (b^2) := by
    have e : Commute (b^2) c := by simpa [c4,commute_iff_eq] using move h 2 1
    exact e.symm.pow_left _
  have sqr : (c^2*b^2)^2 = c := by
    rw [comm.mul_pow,← pow_mul,← pow_mul,c4,b4,mul_one]
  refine ⟨sqr,card,?_,?_,hb,?_⟩
  · let S := Subgroup.closure {c^2*b^2,b}
    have a : c^2*b^2 ∈ S := subset_closure (by simp)
    have bb : b ∈ S := subset_closure (by simp)
    have cc : c ∈ S := sqr ▸ pow_mem a 2
    apply (eq_top_iff' _).mpr
    intro g
    obtain ⟨z,rfl⟩ := (forms card hc hb).2 g
    exact mul_mem (pow_mem cc _) (pow_mem bb _)
  · have oc : orderOf (c^2) = 3 := by
      rw [orderOf_pow' _ (by decide : (2 : ℕ) ≠ 0),hc]; decide
    have ob : orderOf (b^2) = 2 := by
      rw [orderOf_pow' _ (by decide : (2 : ℕ) ≠ 0),hb]; decide
    rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [oc,ob]; decide),oc,ob]
  · have e : b * c^2 = c * b := by simpa [c4] using move h 1 2
    have f : b^2 * b^2 = 1 := by rw [← pow_add,b4]
    rw [← mul_assoc,e,mul_assoc c b,((Commute.refl b).pow_right 2).eq,← mul_assoc,
      mul_inv_cancel_right]
    apply mul_eq_one_iff_eq_inv.mp
    have cb : Commute (b^2) (c^2) := comm.symm
    rw [mul_assoc,← mul_assoc (b^2),cb.eq,mul_assoc (c^2),f,mul_one,← pow_succ',
      show (2 : ℕ) + 1 = 3 from rfl,← hc,pow_orderOf_eq_one]

theorem certificate (card : Nat.card G = 12) (hc : orderOf c = 3) (hb : orderOf b = 4)
    (h : b * c = c^2 * b) :
    Function.Bijective (fun z : Fin 3 × Fin 4 => c ^ z.1.val * b ^ z.2.val) ∧
    (∀ i j m : ℕ, (c^i * b^j)^m = c^(i * geom j m) * b^(m*j)) ∧
    (∀ i j : ℕ, c^(i%3) * b^(j%4) = c^i * b^j) ∧
    (∀ i j m : ℕ, (c^i * b^j)^m =
      if Even j then c^(i*m) * b^(m*j)
      else if Even m then b^(m*j) else c^i * b^(m*j)) ∧
    ((c^2*b^2)^2 = c ∧ IsDicyclic 3 (c^2*b^2) b) ∧
    (∀ a b : G, IsDicyclic 3 a b → ∀ (i : ℤ) (m k : ℕ),
      (a^i)^m = a^(i*m) ∧ (a^i*b)^(2*k) = a^(3*k) ∧
      (a^i*b)^(2*k+1) = a^(i+3*k) * b) :=
  ⟨forms card hc hb,formula h,
    fun i j => by rw [← hc,← hb,pow_mod_orderOf,pow_mod_orderOf],reduced hc h,dictionary card hc hb h,fun _ _ d => standard d⟩

end Arche.Lessons.Astra.ZooDicyclicGroups1.Power
