import Mathlib
import Arche.Lessons.Characters.PrimePowerClass

noncomputable section
namespace Arche.Lessons.Characters.Paqb
open Representation Finset Module
open scoped Classical
open PrimePowerClass (classSize primePowerClass)

variable {G : Type*} [Group G] [Fintype G]

section Solvability
open Group Subgroup
universe w

-- Strong induction implements the reduction on a divisor-closed family of orders.
lemma reduction (n : ℕ)
    (simple : ∀ (H : Type w) [Group H] [Finite H] [IsSimpleGroup H],
      Nat.card H ∣ n → Group.IsSolvable H)
    (H : Type w) [Group H] [Finite H] (hd : Nat.card H ∣ n) : Group.IsSolvable H := by
  generalize he : Nat.card H = m at hd
  induction m using Nat.strong_induction_on generalizing H with
  | ind m ih =>
    subst m
    rcases subsingleton_or_nontrivial H with hs | hs
    · infer_instance
    by_cases h : IsSimpleGroup H
    · exact simple H hd
    have ex : ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_contra! e
      exact h ⟨fun N hN => or_iff_not_imp_left.mpr (e N hN)⟩
    obtain ⟨N,hN,hb,ht⟩ := ex
    have hl := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr ht)
    rw [Subgroup.card_top] at hl
    have hq : Nat.card (H ⧸ N) < Nat.card H := by
      have hh := Nat.mul_lt_mul_of_pos_left ((N.one_lt_card_iff_ne_bot).mpr hb) N.index_pos
      rwa [mul_one,N.index_mul_card,N.index_eq_card] at hh
    have : Group.IsSolvable N := ih _ hl N rfl (N.card_subgroup_dvd_card.trans hd)
    have : Group.IsSolvable (H ⧸ N) := ih _ hq (H ⧸ N) rfl (N.index_dvd_card.trans hd)
    exact Group.isSolvable_of_subgroup_quotient N

lemma simpleCase {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (H : Type*) [Group H] [Finite H] [IsSimpleGroup H]
    (hd : Nat.card H ∣ p^a*q^b) : Group.IsSolvable H := by
  let _ := Fintype.ofFinite H
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  by_contra h
  have centerBot : center H = ⊥ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center H)).resolve_right fun he => h ?_
    exact Group.isSolvable_of_comm fun x y => mem_center_iff.mp (show y ∈ center H by rw [he]; trivial) x
  have noPower (r : ℕ) [Fact r.Prime] (hr : IsPGroup r H) : False := by
    have := hr.center_nontrivial
    exact ((center H).nontrivial_iff_ne_bot.mp this) centerBot
  have qdvd : q ∣ Nat.card H := by
    by_contra he
    exact noPower p (IsPGroup.of_card_dvd_pow
      ((hq.coprime_pow_of_not_dvd he).dvd_of_dvd_mul_right hd))
  have distinct : p ≠ q := by
    rintro rfl
    rw [← pow_add] at hd
    exact noPower p (IsPGroup.of_card_dvd_pow hd)
  have pdvd : p ∣ Nat.card H := by
    by_contra he
    exact noPower q (IsPGroup.of_card_dvd_pow
      ((hp.coprime_pow_of_not_dvd he).dvd_of_dvd_mul_left hd))
  let Q : Sylow q H := Classical.arbitrary _
  have : Nontrivial Q := Q.toSubgroup.nontrivial_iff_ne_bot.mpr (Q.ne_bot_of_dvd_card qdvd)
  have := Q.isPGroup.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : center Q)
  let c : H := z.val.val
  have le : Q.toSubgroup ≤ centralizer {c} := by
    intro x hx
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (mem_center_iff.mp z.property (⟨x,hx⟩ : Q)))
  have div : Q.toSubgroup.index ∣ p^a :=
    (hq.coprime_pow_of_not_dvd Q.not_dvd_index).dvd_of_dvd_mul_right
      (Q.toSubgroup.index_dvd_card.trans hd)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp ((index_dvd_of_le le).trans div)
  have pos : 0 < k := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero,index_eq_one] at hk
    have hm : c ∈ center H := mem_center_iff.mpr fun g =>
      (mem_centralizer_singleton_iff.mp (show g ∈ centralizer {c} by rw [hk]; trivial)).eq
    rw [centerBot,mem_bot] at hm
    exact hz (Subtype.ext (Subtype.ext hm))
  exact primePowerClass hp pos c ((classSize c).trans hk) inferInstance

/-- grp.solvable.burnside-paqb.proof. Includes equal primes and zero exponents. -/
theorem paqb {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (H : Type w) [Group H] (h : Nat.card H = p^a*q^b) : Group.IsSolvable H := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [h]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
  exact reduction (p^a*q^b) (fun K _ _ _ => simpleCase hp hq K) H h.dvd

end Solvability
