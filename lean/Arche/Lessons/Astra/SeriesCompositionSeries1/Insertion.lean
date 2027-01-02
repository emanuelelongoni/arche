import Arche.Lessons.Astra.SeriesCompositionSeries1.Shared
namespace Arche.Lessons.Astra.SeriesCompositionSeries1.Insertion
open Arche.Lessons.Astra.SeriesCompositionSeries1.Shared
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries
universe u
variable {G : Type u} [Group G]

lemma longer (S : Series G) (hS : S.IsSubnormal) (hs : S.Strict) (hc : ¬S.IsComposition) :
    ∃ T : Series G, T.IsSubnormal ∧ T.Strict ∧ T.Refines S ∧ T.length = S.length + 1 := by
  by_contra nope
  apply hc
  refine factorsHave_iff.2 fun i hi => ?_
  refine (factorHas_isSimpleGroup_iff (tm_antitone S i.le_succ)).2
    ⟨isSubnormal_iff.1 hS i hi,lt_of_le_of_ne (tm_antitone S i.le_succ)
      (strict_iff.1 hs i hi),fun K h h' hn => ?_⟩
  by_contra hK
  rw [not_or] at hK
  refine nope ⟨insertTerm S i hi K h h',insert_isSubnormal hS hn,strict_iff.2 ?_,insert_refines,rfl⟩
  intro p hp
  change p < S.length + 1 at hp
  rcases lt_trichotomy p i with hpi | rfl | hpi
  · rw [tm_insert_low hpi.le,tm_insert_low hpi]
    exact strict_iff.mp hs p (by omega)
  · rw [tm_insert_low le_rfl,tm_insert_mid]
    exact hK.2
  · obtain ⟨p,rfl⟩ : ∃ r, p = r+1 := ⟨p-1,by omega⟩
    rcases (Nat.le_of_lt_succ hpi).eq_or_lt with rfl|hpi
    · rw [tm_insert_mid,tm_insert_high le_rfl hi]
      exact Ne.symm hK.1
    · rw [tm_insert_high (by omega) (by omega),tm_insert_high (by omega) (by omega)]
      exact strict_iff.mp hs p (by omega)

theorem certificate (G : Type u) [Group G] [Finite G] : Claim G := by
  apply complete
  intro S h hs
  have maxLen (T : Series G) (ht : T.Strict) : T.length ≤ Nat.log 2 (Nat.card G) :=
    Nat.le_log_of_pow_le (by decide) (two_pow_length_le ht)
  induction fuel : Nat.log 2 (Nat.card G) - S.length using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hc : S.IsComposition
    · exact ⟨S,hc,refines_refl S⟩
    obtain ⟨T,ht,st,r,e⟩ := longer S h hs hc
    have bound := maxLen T st
    obtain ⟨U,hu,ru⟩ := ih (Nat.log 2 (Nat.card G) - T.length) (by omega) T ht st rfl
    exact ⟨U,hu,refines_trans r ru⟩

end Arche.Lessons.Astra.SeriesCompositionSeries1.Insertion
