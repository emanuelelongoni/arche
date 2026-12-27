import Arche.Lessons.Astra.SolvableDerivedSeries1.FiniteSeries
import Arche.Lessons.Astra.SolvableDerivedSeries1.Length
import Mathlib.GroupTheory.Nilpotent

namespace Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.PGroups

open GroupSeries GroupSeries.Defs GroupSeries.Tools GroupSeries.UnrefinableSeries
open SolvableDerivedSeries1
universe u
variable {G : Type u} [Group G] {p n : ℕ} [hp : Fact p.Prime]

def Result (p n : ℕ) (G : Type u) [Group G] : Prop :=
  Group.IsSolvable G ∧
  (∃ S : Series G, S.length = n ∧ S.Strict ∧ S.FactorsHave fun Q _ => Nat.card Q = p) ∧
  ∀ S : Series G, S.IsComposition → S.length = n ∧ S.FactorsHave fun Q _ => Nat.card Q = p

lemma allFactors (card : Nat.card G = p ^ n) (S : Series G) (hs : S.IsComposition) :
    S.length = n ∧ S.FactorsHave fun Q _ => Nat.card Q = p := by
  have : Finite G := Nat.finite_of_card_ne_zero (card.symm ▸ (pow_pos hp.out.pos n).ne')
  have hP := IsPGroup.of_card card
  have factors : S.FactorsHave fun Q _ => Nat.card Q = p := by
    intro i
    obtain ⟨hn,hsimp⟩ := hs i
    exact ⟨hn,((hP.to_subgroup _).to_quotient _).isSimpleGroup_iff_card_eq.mp hsimp⟩
  have count (i : ℕ) (hi : i ≤ S.length) :
      p ^ i * Nat.card (tm S i) = Nat.card G := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨hn,hc⟩ := factorsHave_iff.mp factors i hi
      have le : tm S (i+1) ≤ tm S i := tm_antitone S i.le_succ
      have step := ((tm S (i+1)).subgroupOf (tm S i)).card_eq_card_quotient_mul_card_subgroup
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv,hc] at step
      rw [pow_succ,mul_assoc,← step]
      exact ih (by omega)
  have last := count S.length le_rfl
  rw [tm_length,Subgroup.card_bot,mul_one,card] at last
  exact ⟨Nat.pow_right_injective hp.out.one_lt last, factors⟩

lemma finish (card : Nat.card G = p ^ n) (sol : Group.IsSolvable G)
    (S : Series G) (hs : S.IsComposition) : Result p n G := by
  obtain ⟨hl,hf⟩ := allFactors card S hs
  exact ⟨sol,⟨S,hl,strict_of_isComposition hs,hf⟩, allFactors card⟩

lemma byCenter (card : Nat.card G = p ^ n) : Group.IsSolvable G := by
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    have : Finite G := Nat.finite_of_card_ne_zero (card.symm ▸ (pow_pos hp.out.pos n).ne')
    rcases subsingleton_or_nontrivial G with ht|ht
    · infer_instance
    have hP := IsPGroup.of_card card
    have := hP.center_nontrivial
    obtain ⟨m,hm⟩ := (hP.to_quotient (Subgroup.center G)).exists_card_eq
    have lt : m < n := by
      by_contra! le
      apply (not_lt_of_ge (Nat.pow_le_pow_right hp.out.pos le))
      rw [← hm,← card,(Subgroup.center G).card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
    have hq := ih m lt hm
    exact (Group.isSolvable_iff_subgroup_quotient (Subgroup.center G)).mpr ⟨inferInstance,hq⟩

theorem centre (card : Nat.card G = p ^ n) : Result p n G := by
  have : Finite G := Nat.finite_of_card_ne_zero (card.symm ▸ (pow_pos hp.out.pos n).ne')
  have sol := byCenter card
  obtain ⟨k,s,h⟩ := (Length.length G).1.mp sol.1
  let S := mkSeries k s h.1 h.2.1 (fun i hi => (h.2.2 i hi).1)
  have hab : S.FactorsHave FiniteSeries.AbelianFactor := by
    intro i
    exact (h.2.2 i i.isLt).2
  obtain ⟨T,ht,_⟩ := (FiniteSeries.equivalence G).1.mp ⟨S,hab⟩
  exact finish card sol T ht

lemma descend (card : Nat.card G = p ^ n) : ∃ S : Series G, S.IsComposition := by
  induction n generalizing G with
  | zero =>
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using card)).1
    exact ⟨trivialSeries G,fun i => i.elim0⟩
  | succ n ih =>
    have : Finite G := Nat.finite_of_card_ne_zero (card.symm ▸ (pow_pos hp.out.pos _).ne')
    have : Group.IsNilpotent G := (IsPGroup.of_card card).isNilpotent
    have d : p ^ n ∣ Nat.card G := by rw [card,pow_succ]; exact dvd_mul_right _ _
    obtain ⟨H,hH,normal⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card d
    obtain ⟨T,ht⟩ := ih hH
    have size : Nat.card (G ⧸ H) = p := by
      have step := H.card_mul_index
      rw [Subgroup.index_eq_card,card,hH,pow_succ] at step
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) step
    refine ⟨addTop T,addTop_isComposition ⟨inferInstance,?_⟩ ht⟩
    obtain ⟨e⟩ := factor_top_equiv H
    exact isSimpleGroup_of_prime_card ((Nat.card_congr e.toEquiv).trans size)

theorem chain (card : Nat.card G = p ^ n) : Result p n G := by
  obtain ⟨S,hs⟩ := descend card
  have hf := (allFactors card S hs).2
  have prime : S.FactorsHave FiniteSeries.PrimeOrder := by
    intro i
    obtain ⟨hn,hc⟩ := hf i
    exact ⟨hn,by unfold FiniteSeries.PrimeOrder; rw [hc]; exact hp.out⟩
  have ab := FiniteSeries.abelian prime
  have series : Length.AbelianSeries (tm S) S.length :=
    ⟨tm_zero S,tm_length S, fun i hi => ⟨tm_antitone S i.le_succ,factorsHave_iff.mp ab i hi⟩⟩
  exact finish card ⟨S.length,Length.abelian_terminates series⟩ S hs

end Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.PGroups
