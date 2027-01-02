import Arche.Lessons.Astra.ClassificationOrder2.Shared
namespace Arche.Lessons.Astra.ClassificationOrder2.Twists
open Arche.Lessons.Astra.ClassificationOrder2.Shared

open Subgroup Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1
variable {G H : Type*} [Group G] [Group H] {a b : G} {m t : ℕ}
lemma outside (ho : Odd m) (ha : orderOf a = m) (hb : orderOf b = 2) :
    b ∉ zpowers a := by
  intro h
  have o := Odd.of_dvd_nat ho (((zpowers a).orderOf_dvd_natCard h).trans
    ((Nat.card_zpowers a).trans ha).dvd)
  rw [hb] at o
  exact Nat.not_even_iff_odd.mpr o even_two

lemma acts (ho : Odd m) (h : Twist G m t) {x y : G} (hx : orderOf x = m)
    (hy : y ∉ zpowers x) : y*x*y⁻¹ = x^t := by
  obtain ⟨hg,ht,a,b,ha,hb,hc⟩ := h
  obtain ⟨K,_,_,_,_,uniq,_⟩ := Regular.regular hg ho
  have eq : zpowers x = zpowers a :=
    (uniq _ ((Nat.card_zpowers x).trans hx)).trans (uniq _ ((Nat.card_zpowers a).trans ha)).symm
  rw [eq] at hy
  have xm : x ∈ zpowers a := eq ▸ mem_zpowers x
  obtain ⟨z,rfl⟩ := mem_zpowers_iff.mp xm
  obtain ⟨⟨i,j⟩,e⟩ := (Normal.normal_form ho.pos (by decide : 0 < 2)
    (hg.trans (mul_comm _ _)) ha hb (disj ho ha hb)).2 y
  change a ^ i.val * b ^ j.val = y at e
  subst y
  fin_cases j
  · exact (hy (by simp)).elim
  · change a ^ i.val * b ^ 1 * a ^ z * (a ^ i.val * b ^ 1)⁻¹ = _
    rw [pow_one,← conj_zpow,show a ^ i.val * b * a * (a ^ i.val * b)⁻¹ =
      a ^ i.val * (b*a*b⁻¹) * (a ^ i.val)⁻¹ by group,hc,
      ((Commute.refl a).pow_pow i.val t).eq,mul_inv_cancel_right]
    simp only [← zpow_natCast,← zpow_mul,mul_comm (t : ℤ)]

lemma hasTwist (ho : Odd m) (hg : Nat.card G = 2*m) (ha : orderOf a = m) :
    (zpowers a).Normal ∧ ∃! t, Twist G m t := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hg]; exact mul_ne_zero two_ne_zero ho.pos.ne')
  let := Fact.mk Nat.prime_two
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hg ▸ dvd_mul_right 2 m)
  obtain ⟨K,hn,_,_,_,uniq,_⟩ := Regular.regular hg ho
  have n : (zpowers a).Normal := by rw [uniq _ ((Nat.card_zpowers a).trans ha)]; exact hn
  obtain ⟨u,hu,_,_⟩ := Repeat.normal ha ho.pos n b
  let t := (u % (m : ℤ)).toNat
  have ht : t < m := by
    have hm := ho.pos
    have := Int.emod_lt_of_pos u (by omega : (0 : ℤ) < m)
    omega
  have hc : b*a*b⁻¹ = a^t := by
    rw [hu,← zpow_natCast,zpow_eq_zpow_iff_modEq,ha,Int.toNat_of_nonneg
      (Int.emod_nonneg u (by exact_mod_cast ho.pos.ne'))]
    exact (Int.mod_modEq _ _).symm
  refine ⟨n,t,⟨hg,ht,a,b,ha,hb,hc⟩,fun s hs => ?_⟩
  have e := pow_eq_pow_iff_modEq.mp ((acts ho hs ha (outside ho ha hb)).symm.trans hc)
  rw [ha] at e
  exact e.eq_of_lt_of_lt hs.2.1 ht

end Arche.Lessons.Astra.ClassificationOrder2.Twists
