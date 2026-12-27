import Arche.Lessons.Astra.ClaimsDevCatCancelIsoCriteriaWhatDecides1.Shared
import Arche.Lessons.Astra.ClaimsDevCatCancelIsoCriteriaWhatDecides1.Powers

open Arche.Lessons.Category.FunctionCategories Arche.Developments.WhatDecides.Claim1
namespace Arche.Lessons.Astra.ClaimsDevCatCancelIsoCriteriaWhatDecides1.Determine
open Shared

lemma trivialData {T : Set PosRat} (ht : ∀ q ∈ T, ∃ i j, q = point i j)
    (hz : ∀ i j, point i j ∈ T → i = 0 ∧ j = 0)
    (a b : ℤ) (h : Decides T (point a b)) : point a b = 1 := by
  have zero (r s : ℤ) : a*r+b*s = 0 := by
    refine constrain h r s ?_ ht
    intro i j hij
    simp [(hz i j hij).1, (hz i j hij).2]
  have ha : a = 0 := by simpa using zero 1 0
  have hb : b = 0 := by simpa using zero 0 1
  simp [ha, hb, point]

private lemma onePowered (T : Set PosRat) : Powered T 1 :=
  ⟨1, le_rfl, by simp⟩

theorem certificate (T : Set PosRat) (ht : ∀ q ∈ T, ∃ i j, q = point i j) :
    (∀ a b, Decides T (point a b) ↔ Powered T (point a b)) ∧
    (∀ i j k l, point i j ∈ T → point k l ∈ T → i*l - j*k ≠ 0 →
      ∀ a b, Decides T (point a b) ∧ Powered T (point a b)) ∧
    (∀ a b, Decides ∅ (point a b) ↔ point a b = 1) := by
  refine ⟨fun a b => ⟨?_, sufficient⟩, ?_, ?_⟩
  · intro h
    by_cases hz : ∀ i j, point i j ∈ T → i = 0 ∧ j = 0
    · rw [trivialData ht hz a b h]
      exact onePowered T
    push Not at hz
    obtain ⟨i,j,hij,hn⟩ := hz
    by_cases full : ∃ k l, point k l ∈ T ∧ i*l - j*k ≠ 0
    · obtain ⟨k,l,hm,hd⟩ := full
      exact Powers.independent (x := whole 2) (y := whole 3) hij hm hd a b
    push Not at full
    have e := constrain h (-j) i (fun k l hkl => by
      linear_combination full k l hkl) ht
    apply Powers.parallel (x := whole 2) (y := whole 3) hij (by omega) a b
    linear_combination e
  · intro i j k l hij hkl hd a b
    have e := Powers.independent (x := whole 2) (y := whole 3) hij hkl hd a b
    exact ⟨sufficient e, e⟩
  · intro a b
    refine ⟨trivialData (by simp) (by simp) a b, fun h => ?_⟩
    rw [h]
    exact sufficient (onePowered _)

end Arche.Lessons.Astra.ClaimsDevCatCancelIsoCriteriaWhatDecides1.Determine
