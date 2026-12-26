import Arche.Lessons.CertFour.PermSmall.SubgroupsA5
import Arche.Lessons.CertFour.PermSmall.A4NoSix
import Arche.Drills.Items.TwentyEightGroups

namespace Arche.Lessons.Astra.ZooA5AndS51.Subgroups
open Arche.Lessons.CertFour.PermSmall Shared
open Equiv Equiv.Perm Subgroup
open scoped Pointwise

abbrev G := A 5
abbrev S := Subgroup G
def row (m : ℕ) := {H : S | Nat.card H = m}
def N (H : S) := normalizer (H : Set G)
def Related (H K : S) := ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K

open A5Census SubgroupsA5
variable {H K P Q : S} {p : ℕ}

lemma divs (H : S) : Nat.card H ∈ ({1,2,3,4,5,6,10,12,60} : Finset ℕ) := by
  by_cases h : H = ⊤
  · rw [h,card_top,card_A5]; decide
  · exact (by
      have := (subgroupsOfA5.1 _).mp ⟨H,h,rfl⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at *
      tauto)

lemma two : (row 2).ncard = 15 := by
  have e := share_out (G:=G) Nat.prime_two
  rw [count2] at e
  exact (by simpa [row] using e.symm)

lemma twelve_count : (row 12).ncard = 5 := by
  have he : row 12 = Set.range fixing := by
    ext H
    exact (subgroupsOfA5.2.1 H).trans (by simp [Set.mem_range,eq_comm])
  rw [he,Set.ncard_range_of_injective fixing_injective,Nat.card_fin]

lemma generator (hp : p.Prime) (hH : Nat.card H = p) :
    ∃ x : G, orderOf x = p ∧ H = zpowers x := by
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [hH]; exact hp.one_lt)
  obtain ⟨x,hx⟩ := exists_ne (1 : H)
  have he := order_of_ne_one hp hH x.property (fun e => hx (Subtype.ext e))
  exact ⟨x,he,zpowers_of_mem hH x.property he⟩

lemma sylow_related (hp : p.Prime)
    (hH : Nat.card H = p ^ (Nat.card G).factorization p)
    (hK : Nat.card K = p ^ (Nat.card G).factorization p) : Related H K := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G (Sylow.ofCard H hH) (Sylow.ofCard K hK)
  exact ⟨g,congrArg Sylow.toSubgroup hg⟩

lemma fct (hp : p = 3 ∨ p = 5) : p ^ (Nat.card G).factorization p = p := by
  rw [card_A5]
  rcases hp with rfl|rfl <;> decide +kernel

lemma pr (hp : p = 3 ∨ p = 5) : p.Prime := by rcases hp with rfl|rfl <;> decide

lemma ncard (hp : p = 3 ∨ p = 5) (hP : Nat.card P = p) : Nat.card (N P) = 2*p := by
  letI : Fact p.Prime := ⟨pr hp⟩
  let e : Sylow p G ≃ ↥(row p) :=
    ⟨fun T => ⟨T.toSubgroup,T.card_eq_multiplicity.trans (fct hp)⟩,
      fun T => Sylow.ofCard T.val ((show Nat.card T.val = p from T.property).trans (fct hp).symm),
      fun T => Sylow.ext rfl,fun T => rfl⟩
  let T := Sylow.ofCard P (hP.trans (fct hp).symm)
  have hc : (N P).index = (row p).ncard :=
    (Sylow.card_eq_index_normalizer T).symm.trans (Nat.card_congr e)
  have he := (N P).index_mul_card
  rw [hc,card_A5] at he
  rcases hp with rfl|rfl
  · rw [show (row 3).ncard = 10 from number3] at he; omega
  · rw [show (row 5).ncard = 6 from number5] at he; omega

lemma half (hp : p = 3 ∨ p = 5) (hH : Nat.card H = 2*p) :
    ∃ P : S, Nat.card P = p ∧ H = N P := by
  classical
  letI : Fact p.Prime := ⟨pr hp⟩
  letI := Fintype.ofFinite H
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G:=H) p
    (by rw [← Nat.card_eq_fintype_card,hH]; exact dvd_mul_left _ _)
  let P := zpowers (x : G)
  have hP : Nat.card P = p := by unfold P; rw [Nat.card_zpowers,orderOf_coe,hx]
  have sub : P ≤ H := zpowers_le.mpr x.property
  have hi := (P.subgroupOf H).index_mul_card
  rw [Nat.card_congr (subgroupOfEquivOfLe sub).toEquiv,hP,hH] at hi
  have h2 := Nat.eq_of_mul_eq_mul_right (pr hp).pos hi
  exact ⟨P,hP,eq_of_le_of_card_ge ((normal_subgroupOf_iff_le_normalizer sub).mp
    (normal_of_index_eq_two h2)) (by rw [ncard hp hP,hH])⟩

lemma normal_bij (hp : p = 3 ∨ p = 5) : Set.BijOn N (row p) (row (2*p)) := by
  refine ⟨fun _ h => ncard hp h,?_,?_⟩
  · intro P hP Q hQ eq
    change Nat.card P = p at hP
    change Nat.card Q = p at hQ
    by_contra ne
    have d : P ⊓ Q = ⊥ := trivial_meet (by rcases hp with rfl|rfl <;> simp [hP])
      (by rcases hp with rfl|rfl <;> simp [hQ]) ne
    have sub : Q ≤ N P := by rw [eq]; exact le_normalizer
    let f : P × Q → N P := fun u => ⟨u.1.val*u.2.val,
      (N P).mul_mem (P.le_normalizer u.1.property) (sub u.2.property)⟩
    have inj : Function.Injective f := by
      rintro ⟨x,y⟩ ⟨z,w⟩ e
      have he : x.val*y.val = z.val*w.val := congrArg Subtype.val e
      have hm : z.val⁻¹*x.val = w.val*y.val⁻¹ := by
        rw [← mul_eq_iff_eq_mul_inv,mul_assoc,he,inv_mul_cancel_left]
      have h : z.val⁻¹*x.val ∈ P ⊓ Q := ⟨P.mul_mem (P.inv_mem z.property) x.property,
        by rw [hm]; exact Q.mul_mem w.property (Q.inv_mem y.property)⟩
      rw [d,mem_bot,inv_mul_eq_one] at h
      rw [h] at he
      exact Prod.ext (Subtype.ext h.symm) (Subtype.ext (mul_left_cancel he))
    have hc := Nat.card_le_card_of_injective f inj
    rw [Nat.card_prod,hP,hQ,ncard hp hP] at hc
    rcases hp with rfl|rfl <;> omega
  · intro H hH
    obtain ⟨P,hP,e⟩ := half hp hH
    exact ⟨P,hP,e.symm⟩
#check MulEquiv.subgroupMap
#check Fin.succAbove
#check finSuccAboveEquiv
#check Equiv.Perm.extendDomainHom_injective
#check Nat.card_le_card_of_injective
#check MonoidHom.rangeRestrict
#check Set.BijOn.ncard_eq
#check Set.ncard_range_of_injective
#check Nat.card_zpowers
#check Subgroup.map_zpowers
#check MonoidHom.map_zpowers
#check Subgroup.zpowers_inv
#check MulAction.exists_smul_eq
