import Arche.Lessons.PGroups.CentralQuotientPSquared
import Arche.Lessons.PGroups.CyclicMaximalSubgroup
import Mathlib.GroupTheory.Exponent

namespace Arche.Lessons.Astra.PgroupsOrderPCubed1.Omega

open Subgroup Arche.Lessons.PGroups
variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]

theorem center_card (card : Nat.card G = p ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = p := by
  obtain ⟨k,hk,hz⟩ := IsPGroup.card_center_eq_prime_pow card (by decide)
  suffices k = 1 by rw [hz,this,pow_one]
  by_contra hn
  have div : Nat.card (G ⧸ center G) ∣ p := by
    apply (mul_dvd_mul_iff_right (pow_ne_zero 2 hp.out.ne_zero)).mp
    rw [show p * p^2 = p^3 by ring, ← card,
      (center G).card_eq_card_quotient_mul_card_subgroup,hz]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow p (by omega))
  let := isCyclic_of_card_dvd_prime div
  exact nab (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm

theorem center_index (card : Nat.card G = p ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a) :
    (center G).index = p^2 := by
  have e := (center G).index_mul_card
  rw [center_card card nab,card] at e
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos (e.trans (pow_succ p 2))

theorem center_pow (card : Nat.card G = p ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a)
    (x : G) (hx : x ∈ center G) : x ^ p = 1 := by
  have h := center_card card nab
  have : Finite (center G) := Nat.finite_of_card_ne_zero (h.trans_ne hp.out.ne_zero)
  rw [← h]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,hx⟩ : center G)))

def power (odd : p ≠ 2) (card : Nat.card G = p ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a) :
    G →* center G := by
  have idx := center_index card nab
  have cen := CentralQuotientPSquared.derived_le idx
  exact (CyclicMaximalSubgroup.powHom odd cen (fun c hc => center_pow card nab c (cen hc))).codRestrict
    (center G) (CentralQuotientPSquared.pow_mem idx)

theorem power_apply (odd : p ≠ 2) (card : Nat.card G = p ^ 3)
    (nab : ¬ ∀ a b : G, a * b = b * a) (g : G) :
    (power odd card nab g : G) = g ^ p := rfl

theorem power_ker (odd : p ≠ 2) (card : Nat.card G = p ^ 3)
    (nab : ¬ ∀ a b : G, a * b = b * a) (g : G) :
    g ∈ (power odd card nab).ker ↔ g ^ p = 1 :=
  ⟨fun h => congrArg Subtype.val (show power odd card nab g = 1 from h), fun h => Subtype.ext h⟩

theorem pow_square (card : Nat.card G = p ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a)
    (x : G) : x ^ (p^2) = 1 := by
  rw [sq,pow_mul]
  exact center_pow card nab _ (CentralQuotientPSquared.pow_mem (center_index card nab) x)

theorem certificate (odd : p ≠ 2) (card : Nat.card G = p ^ 3)
    (nab : ¬ ∀ a b : G, a * b = b * a) :
    let π := power odd card nab
    let K := π.ker
    (∀ g, (π g : G) = g ^ p) ∧ (∀ g, g ∈ K ↔ g ^ p = 1) ∧
    K.Normal ∧ center G ≤ K ∧
    ((Nat.card K = p ^ 3 ∧ Monoid.exponent G = p) ∨
     (Nat.card K = p ^ 2 ∧
      Nonempty (K ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∧
      Monoid.exponent G = p ^ 2 ∧ ∃ x : G, x ∉ K ∧ orderOf x = p ^ 2)) := by
  intro π K
  have : Finite G := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.out.ne_zero))
  have hk : ∀ g, g ∈ K ↔ g ^ p = 1 := power_ker odd card nab
  refine ⟨power_apply odd card nab,hk,inferInstance,fun g hg =>
    (hk g).mpr (center_pow card nab g hg),?_⟩
  have e : Nat.card K * Nat.card π.range = p ^ 3 := by
    rw [← index_ker]
    exact π.ker.card_mul_index.trans card
  have div := π.range.card_subgroup_dvd_card
  rw [center_card card nab] at div
  rcases (Nat.dvd_prime hp.out).mp div with h|h
  · rw [h,mul_one] at e
    refine Or.inl ⟨e,?_⟩
    have top := K.eq_top_of_card_eq (e.trans card.symm)
    have d : Monoid.exponent G ∣ p :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun g => (hk g).mp (K.eq_top_iff'.mp top g)
    apply ((Nat.dvd_prime hp.out).mp d).resolve_left
    intro he
    have := Monoid.exp_eq_one_iff.mp he
    exact nab (fun _ _ => Subsingleton.elim _ _)
  · rw [h] at e
    have size : Nat.card K = p ^ 2 :=
      Nat.eq_of_mul_eq_mul_right hp.out.pos (e.trans (pow_succ p 2))
    have outside : ∃ x : G, x ∉ K := by
      by_contra! hK
      rw [K.eq_top_iff'.mpr hK,card_top,card] at size
      exact (by decide : (3 : ℕ) ≠ 2) (Nat.pow_right_injective hp.out.two_le size)
    obtain ⟨x,hx⟩ := outside
    have ox : orderOf x = p ^ 2 :=
      orderOf_eq_prime_pow (n := 1) (p := p) (by rw [pow_one]; exact mt (hk x).mpr hx)
        (pow_square card nab x)
    refine Or.inr ⟨size,?_,?_,x,hx,ox⟩
    · let _ : CommGroup K := { (inferInstance : Group K) with
        mul_comm := (IsPGroup.isMulCommutative_of_card_eq_prime_sq size).is_comm.comm }
      exact CentralQuotientPSquared.plane size fun a => Subtype.ext ((hk a).mp a.property)
    · apply Nat.dvd_antisymm
      · exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (pow_square card nab)
      · rw [← ox]
        exact Monoid.order_dvd_exponent x

end Arche.Lessons.Astra.PgroupsOrderPCubed1.Omega
