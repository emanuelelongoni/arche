import Mathlib
namespace Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Repeat
open Subgroup
noncomputable section

variable {G : Type*} [Group G] {a b : G} {t : ℤ} {m n p q : ℕ}

/-- Part 1. Conjugation preserves powers with arbitrary integer exponents. -/
lemma iterated (h : b*a*b⁻¹ = a^t) (k : ℕ) (i : ℤ) :
    b^k * a^i * (b^k)⁻¹ = a^(i*t^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' b,show b*b^k * a^i * (b*b^k)⁻¹ =
        b * (b^k * a^i * (b^k)⁻¹) * b⁻¹ by group,ih,←conj_zpow,h,←zpow_mul]
    congr 1
    ring

/-- Part 2. A period of b is a period of its action on the generator. -/
lemma congruence (ha : orderOf a = m) (h : b*a*b⁻¹ = a^t) (hn : 0 < n) (hb : b^n = 1) :
    t^n ≡ 1 [ZMOD (m:ℤ)] ∧ Int.gcd t m = 1 := by
  have e := iterated h n 1
  rw [hb,one_mul,one_mul,inv_one,mul_one] at e
  have c := zpow_eq_zpow_iff_modEq.mp e.symm
  rw [ha] at c
  refine ⟨c,?_⟩
  have v := (Int.gcd_dvd_right t m).trans (Int.modEq_iff_dvd.mp c.symm)
  have w := (Int.gcd_dvd_left t m).trans (dvd_pow_self t hn.ne')
  have f := dvd_sub w v
  rw [sub_sub_cancel] at f
  exact_mod_cast Int.eq_one_of_dvd_one (by positivity) f

/-- Part 3. No finiteness of b or of the ambient group is needed. -/
lemma normal (ha : orderOf a = m) (hm : 0 < m) (h : (zpowers a).Normal) (b : G) :
    ∃ t : ℤ, b*a*b⁻¹ = a^t ∧ Int.gcd t m = 1 ∧
      ∀ u : ℤ, b*a*b⁻¹ = a^u ↔ t ≡ u [ZMOD (m:ℤ)] := by
  obtain ⟨t,ht⟩ := mem_zpowers_iff.mp (h.conj_mem a (mem_zpowers a) b)
  refine ⟨t,ht.symm,?_,fun u => by rw [←ht,zpow_eq_zpow_iff_modEq,ha]⟩
  have fin : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m,hm,ha ▸ pow_orderOf_eq_one a⟩
  have ord : orderOf (a^t) = m := by
    rw [ht]
    exact ((MulAut.conj b).orderOf_eq a).trans ha
  rw [←orderOf_pow_natAbs,fin.orderOf_pow,ha] at ord
  have pos := Nat.gcd_pos_of_pos_left t.natAbs hm
  have one : Nat.gcd m t.natAbs = 1 := by
    by_contra ne
    exact (Nat.div_lt_self hm (by omega : 1 < Nat.gcd m t.natAbs)).ne ord
  simpa [Int.gcd,Nat.gcd_comm] using one

def roots (p q : ℕ) : Subgroup (ZMod q)ˣ := (powMonoidHom p).ker

lemma residues (hp : p.Prime) (hq : q.Prime) :
    Nat.card {x : ZMod q // x^p = 1} = Nat.card (roots p q) := by
  have : Fact q.Prime := ⟨hq⟩
  let f : roots p q → {x : ZMod q // x^p = 1} := fun x =>
    ⟨x.val,by
      have h : x.val^p = 1 := x.property
      rw [←Units.val_pow_eq_pow_val,h,Units.val_one]⟩
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · intro x y he
    exact Subtype.ext (Units.ext (congrArg Subtype.val he))
  · rintro ⟨x,hx⟩
    have ne : x ≠ 0 := by
      intro h
      rw [h,zero_pow hp.ne_zero] at hx
      exact zero_ne_one hx
    refine ⟨⟨Units.mk0 x ne,?_⟩,rfl⟩
    change (Units.mk0 x ne)^p = 1
    exact Units.ext (by simpa using hx)
#check Int.dvd_of_mul_dvd_mul_right
#check mul_dvd_mul_iff_right
#check Int.mul_dvd_mul_iff_right
#check orderOf_eq_prime
#check Subgroup.card_dvd_of_le
#check Subgroup.orderOf_mem_dvd_card
#check Subgroup.mem_zpowers
#check Nat.div_mul_cancel

end
end Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Repeat
