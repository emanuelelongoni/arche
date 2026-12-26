import Arche.Lessons.Astra.PgroupsOrderPCubed1.Omega
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Shared

namespace Arche.Lessons.Astra.PgroupsOrderPCubed1.Kernel

open Subgroup Arche.Lessons.PGroups CyclicIndexNormalForm
open scoped commutatorElement

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]

theorem intersection (K : Subgroup G) (hk : ∀ g, g ∈ K ↔ g ^ p = 1)
    {x : G} (hx : orderOf x = p ^ 2) :
    K ⊓ zpowers x = zpowers (x ^ p) ∧ Nat.card (K ⊓ zpowers x : Subgroup G) = p := by
  have eq : K ⊓ zpowers x = zpowers (x ^ p) := by
    apply le_antisymm
    · intro a ha
      have hfin : IsOfFinOrder x := orderOf_pos_iff.mp (by rw [hx]; exact pow_pos hp.out.pos _)
      obtain ⟨r,rfl⟩ := hfin.mem_powers_iff_mem_zpowers.mpr ha.2
      have e := (hk _).mp ha.1
      rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one,hx,sq] at e
      obtain ⟨m,rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hp.out.pos e
      change x ^ (p * m) ∈ zpowers (x ^ p)
      rw [pow_mul]
      exact pow_mem (mem_zpowers _) _
    · apply zpowers_le.mpr
      refine ⟨(hk _).mpr ?_,pow_mem (mem_zpowers _) _⟩
      rw [← pow_mul,← sq,← hx,pow_orderOf_eq_one]
  refine ⟨eq,?_⟩
  rw [eq,Nat.card_zpowers,orderOf_pow_of_dvd hp.out.ne_zero (by rw [hx,sq]; exact dvd_mul_right _ _),
    hx,sq,Nat.mul_div_cancel _ hp.out.pos]

theorem certificate (odd : p ≠ 2) (card : Nat.card G = p ^ 3)
    (nab : ¬ ∀ a b : G, a * b = b * a) : Shared.OddResult p G := by
  apply Shared.separate odd
  let K := (Omega.power odd card nab).ker
  obtain ⟨_,hk,_,_,cases⟩ := Omega.certificate odd card nab
  rcases cases with ⟨_,exp⟩ | ⟨size,_,_,x,_,hx⟩
  · left
    have idx := Omega.center_index card nab
    obtain ⟨x,y,hne⟩ := CentralQuotientPSquared.exists_noncommuting idx
    have central := ClassTwoCommutators.central (CentralQuotientPSquared.derived_le idx) x y
    have all (g : G) : g ^ p = 1 := by rw [← exp, Monoid.pow_exponent_eq_one]
    obtain ⟨e,_⟩ := (HeisenbergRecognition.normal_form card (z := ⁅x,y⁆) rfl hne
      (central x) (central y) (all x) (all y) (all _)).2.2.2
    exact ⟨e⟩
  · right
    have cap := (intersection K hk hx).2
    have outside : ∃ y ∈ K, y ∉ zpowers x := by
      by_contra! h
      rw [inf_eq_left.mpr (show K ≤ zpowers x from fun a ha => h a ha)] at cap
      have bad : p^2 = p := size.symm.trans cap
      nlinarith [hp.out.two_le]
    obtain ⟨y,hy,hyout⟩ := outside
    have oy : orderOf y = p := orderOf_eq_prime ((hk y).mp hy)
      (fun e => hyout (e ▸ (zpowers x).one_mem))
    obtain ⟨r,s,h⟩ := exists_data (by decide) card hx hyout
    obtain ⟨j,hj⟩ := CyclicMaximalSubgroup.odd_normalise odd (by decide) card nab h
    have ord : orderOf (y ^ j) = p := by
      apply orderOf_eq_prime
      · rw [← pow_mul,mul_comm j,pow_mul,← oy,pow_orderOf_eq_one,one_pow]
      · intro e
        exact hj.out (e ▸ (zpowers x).one_mem)
    have act : y ^ j * x * (y ^ j)⁻¹ = x ^ (1 + p) := by
      rw [hj.act,← zpow_natCast]
      norm_num
    obtain ⟨e,_⟩ := (PSquaredByPRecognition.recognition card hx ord act).2.2
    exact ⟨e⟩

end Arche.Lessons.Astra.PgroupsOrderPCubed1.Kernel
