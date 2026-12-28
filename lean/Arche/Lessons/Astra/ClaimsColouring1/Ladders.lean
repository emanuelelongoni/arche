import Arche.Lessons.DiscreteGeometry.Tucker
import Mathlib.Algebra.BigOperators.ModEq

namespace Arche.Lessons.Astra.ClaimsColouring1.Ladders

open Finset Arche.Lessons.DiscreteGeometry.Tucker

/-- Only the nonzero positions are stored. True denotes plus and false denotes minus. -/
abbrev Word := Finset (ℕ × Bool)

/-- A nonzero word is a nonempty part of a full assignment of signs to 0,…,n−1. -/
def valid (n : ℕ) (w : Word) : Prop := w.Nonempty ∧ ∃ ε : ℕ → Bool, w ⊆ face n ε

def opposite (w : Word) := w.image Arche.Lessons.DiscreteGeometry.Tucker.flip

/-- Inclusion records growth. A chain of n distinct nonempty words has a unique order,
with one word of each size, so there is no ordering multiplicity in this count. -/
def ladders (n : ℕ) := sd (cross n)

theorem mem_ladders {n : ℕ} (hn : 1 ≤ n) {C : Finset Word} :
    C ∈ ladders n ↔ #C = n ∧ (∀ w ∈ C, valid n w) ∧
      ∀ u ∈ C, ∀ w ∈ C, u ⊆ w ∨ w ⊆ u := by
  rw [ladders, mem_sd, mem_cross]
  constructor
  · rintro ⟨⟨ε,he⟩,chain,h0,hc⟩
    refine ⟨by rw [hc,he,card_face], ?_,chain⟩
    intro w hw
    refine ⟨ne_empty_iff_nonempty.mp (fun h => h0 (h ▸ hw)), ε, ?_⟩
    rw [← he]
    exact le_sup (f := id) hw
  · rintro ⟨hc,words,chain⟩
    have nonempty : ∅ ∉ C := fun h => (words _ h).1.ne_empty rfl
    have htop := chain_card_sup chain nonempty hc (by
      intro w hw
      obtain ⟨ε, hε⟩ := (words w hw).2
      exact (card_le_card hε).trans_eq (card_face n ε))
    obtain ⟨ε, hε⟩ := (words _ (chain_sup_mem chain (card_pos.mp (by omega)))).2
    exact ⟨⟨ε, eq_of_subset_of_card_le hε (by rw [htop,card_face])⟩, chain, nonempty,
      hc.trans htop.symm⟩

private lemma reverseTwice : Function.Involutive opposite := by
  intro w
  rw [opposite, opposite, image_image, flip_flip.comp_self, image_id]

variable (l : Word → ℤ)

private def sound (C : Finset Word) : Prop :=
  (∀ w ∈ C, l (opposite w) = -l w ∧ l w ≠ 0) ∧
  ∀ u ∈ C, ∀ w ∈ C, l u + l w ≠ 0

/-- Count incidences with positive faces modulo two. For a fixed ladder its contribution
is the sum of the two alternating indicators. -/
private lemma byLadder {n : ℕ} (C : Finset Word) (size : #C = n+1) (h : sound l C) :
    #{R ∈ C.powersetCard n | Pos l R} ≡
      (if Pos l C then 1 else 0) + (if Neg l C then 1 else 0) [MOD 2] := by
  rw [card_sides l size]
  have hc : C.Nonempty := card_pos.mp (by omega)
  by_cases mixed : Pos l C ∨ Neg l C
  · obtain ⟨w, hw⟩ := hc
    have excl : ¬ (Pos l C ∧ Neg l C) := fun ⟨p,q⟩ => by
      have := p.2 w hw
      have := q.2 w hw
      tauto
    rw [sides_alternating hc mixed]
    split_ifs <;> first | decide | tauto
  · rw [if_neg (not_or.mp mixed).1, if_neg (not_or.mp mixed).2]
    rcases sides_not_alternating h.2 mixed with hh|hh <;> rw [hh] <;> decide

/-- The two halves contribute the plus and minus counts from the first half. -/
private lemma halves (P : Finset (Finset Word)) (hd : Disjoint P (P.image (image opposite)))
    (hs : ∀ C ∈ P, sound l C) :
    #{C ∈ P ∪ P.image (image opposite) | Pos l C} =
      ∑ C ∈ P, ((if Pos l C then 1 else 0) + (if Neg l C then 1 else 0)) := by
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd),
    filter_image, card_image_of_injective _ (image_injective reverseTwice.injective),
    sum_add_distrib, ← card_filter, ← card_filter]
  congr 2
  exact filter_congr fun C hc => pos_image reverseTwice.injective
    (fun w hw => ((hs C hc).1 w hw).1) (fun w hw => ((hs C hc).1 w hw).2)
