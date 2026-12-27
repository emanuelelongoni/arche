import Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1.Game

namespace Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement2.Ten
open Ideal

-- The ring, the ideal and the criterion are those of the reading's claim.
open Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1.Game (R u I game)

lemma criterion (x y : ℤ) :
    span {(10:R),⟨x,y⟩} = I ↔ Odd x ∧ Odd y ∧ ¬ 5 ∣ x := game.2 x y

def w : R := ⟨0,1⟩

theorem answers_to_ten :
    (∀ x y : ℤ, span {(10:R),⟨x,y⟩} = I ↔ Odd x ∧ Odd y ∧ ¬ 5 ∣ x) ∧
    span {(10:R),⟨1,1⟩} = I ∧
    span {(10:R),⟨5,1⟩} ≠ I ∧
    span {(10:R),⟨3,1⟩} = I ∧
    span {(10:R),⟨2,2⟩} ≠ I ∧
    span {(10:R),⟨1,3⟩} = I ∧
    (w ∣ 10 ∧ w ∣ (⟨5,1⟩ : R) ∧ ¬ w ∣ 2) ∧
    ((2 : R) ∣ 10 ∧ (2 : R) ∣ (⟨2,2⟩ : R) ∧ ¬ (2 : R) ∣ u) := by
  refine ⟨criterion, ?_, ?_, ?_, ?_, ?_,
    ⟨⟨⟨0,-2⟩,by decide⟩,⟨⟨1,-1⟩,by decide⟩,?_⟩,
    ⟨⟨5,by decide⟩,⟨u,by decide⟩,?_⟩⟩
  · norm_num [criterion, Int.odd_iff]
  · simp [Ne,criterion]
  · norm_num [criterion, Int.odd_iff]
  · norm_num [Ne,criterion,Int.odd_iff]
  · norm_num [criterion, Int.odd_iff]
  all_goals
    rintro ⟨a,ha⟩
    have h := congrArg Zsqrtd.re ha
    norm_num [w,u] at h
    omega

end Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement2.Ten
