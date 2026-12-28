import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Seven cards modelled by seven positions, with the lines given cyclically.
Names of cards are 0 through 6. The announcement is an unordered collection. -/
namespace Arche.Lessons.Astra.ClaimsShareSecret1.CardsPlane
open Finset
abbrev Card := Fin 7
abbrev Hand := Finset Card
abbrev Layout := Equiv.Perm Card
abbrev Plane := Finset Hand

def line (i : Card) : Hand := {i,i+1,i+3}
def onLine (p : Layout) (i : Card) := (line i).map p.toEmbedding
def announcement (p : Layout) : Plane := univ.image (onLine p)

lemma line_size : ∀ i, (line i).card = 3 := by decide
lemma line_pair : ∀ i j, i ≠ j → ((line i) ∩ (line j)).card = 1 := by decide
lemma avoid_count : ∀ c : Card, (univ.filter fun i => c ∉ line i).card = 4 := by decide
lemma other_count : ∀ c x : Card, c ≠ x →
    (univ.filter fun i => c ∉ line i ∧ x ∈ line i).card = 2 := by decide

lemma mem_onLine (p : Layout) (i x : Card) : x ∈ onLine p i ↔ p.symm x ∈ line i := by
  simp [onLine, Equiv.eq_symm_apply]

lemma size (p : Layout) (i : Card) : (onLine p i).card = 3 := by
  rw [onLine, card_map,line_size]

lemma meet {i j : Card} (h : i ≠ j) (p : Layout) :
    (onLine p i ∩ onLine p j).card = 1 := by
  rw [onLine,onLine,← map_inter,card_map,line_pair i j h]

lemma inj (p : Layout) : Function.Injective (onLine p) := by
  intro i j h
  by_contra ne
  have t := meet ne p
  rw [h,inter_self,size] at t
  contradiction

lemma count (p : Layout) : (announcement p).card = 7 := by
  rw [announcement,card_image_of_injective _ (inj p),card_univ]
  rfl

lemma announced (p : Layout) (s : Hand) :
    s ∈ announcement p ↔ ∃ i, onLine p i = s := by simp [announcement]

def options (L : Plane) (c : Card) := L.filter fun s => c ∉ s

theorem four (p : Layout) (c : Card) : (options (announcement p) c).card = 4 := by
  have eq : options (announcement p) c =
      (univ.filter fun i => p.symm c ∉ line i).image (onLine p) := by
    ext s
    simp [options,announcement]
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩
      exact ⟨i,(mem_onLine _ _ _).not.mp h,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨⟨i,rfl⟩,(mem_onLine _ _ _).not.mpr h⟩
  rw [eq,card_image_of_injective _ (inj p),avoid_count]

theorem two (p : Layout) (c x : Card) (h : c ≠ x) :
    ((options (announcement p) c).filter fun s => x ∈ s).card = 2 := by
  have eq : ((options (announcement p) c).filter fun s => x ∈ s) =
      (univ.filter fun i => p.symm c ∉ line i ∧ p.symm x ∈ line i).image (onLine p) := by
    ext s
    simp [options,announcement]
    constructor
    · rintro ⟨⟨⟨i,rfl⟩,hc⟩,hx⟩
      exact ⟨i,⟨(mem_onLine _ _ _).not.mp hc,(mem_onLine _ _ _).mp hx⟩,rfl⟩
    · rintro ⟨i,⟨hc,hx⟩,rfl⟩
      exact ⟨⟨⟨i,rfl⟩,(mem_onLine _ _ _).not.mpr hc⟩,(mem_onLine _ _ _).mpr hx⟩
  rw [eq,card_image_of_injective _ (inj p),other_count _ _ (p.symm.injective.ne h)]
