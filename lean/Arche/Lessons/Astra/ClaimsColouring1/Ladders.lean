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
  · obtain ⟨w, hw⟩ := show C.Nonempty from hc
    have excl : ¬ (Pos l C ∧ Neg l C) := fun ⟨p,q⟩ => by
      have := p.2 w hw
      have := q.2 w hw
      tauto
    rw [sides_alternating ⟨w, hw⟩ mixed]
    split_ifs <;> first | decide | tauto
  · rw [ite_eq_right (not_or.mp mixed).1, ite_eq_right (not_or.mp mixed).2]
    rcases sides_not_alternating h.2 mixed with hh|hh <;> rw [hh]; decide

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

/-- Use the incidence data for the half and its equator. Summing first over the
completions of each rest cancels all contributions off the equator. -/
private lemma parity {n : ℕ} {F : Finset (Finset Word)}
    (geometry : Sphere opposite n F) (labels : ∀ C ∈ F, sound l C) :
    #{C ∈ F | Pos l C} ≡ 1 [MOD 2] := by
  induction n generalizing F with
  | zero =>
    rw [Sphere] at geometry
    have pe : Pos l ∅ := ⟨by simp, by simp⟩
    rw [geometry, filter_singleton, ite_eq_left pe, card_singleton]
  | succ n ih =>
    obtain ⟨P,G,hg,rfl,disj,sizes,once,paired⟩ := geometry
    have hp : ∀ C ∈ P, sound l C := fun C hc => labels C (mem_union_left _ hc)
    have smaller := ih hg (by
      intro R hr
      obtain ⟨C,hc⟩ := card_pos.mp ((once R hr).symm ▸ Nat.zero_lt_one :
        0 < #{C ∈ P | R ⊆ C})
      obtain ⟨hC,sub⟩ := mem_filter.mp hc
      exact ⟨fun w hw => (hp C hC).1 w (sub hw),
        fun u hu w hw => (hp C hC).2 u (sub hu) w (sub hw)⟩)
    let T := G ∪ P.biUnion (powersetCard n)
    have sizesT (R) (hr : R ∈ T) : #R = n := by
      rcases mem_union.mp hr with h|h
      · exact hg.card reverseTwice.injective R h
      · obtain ⟨C,_,h⟩ := mem_biUnion.mp h
        exact (mem_powersetCard.mp h).2
    have inc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := P) (t := T) (fun C R => R ⊆ C ∧ Pos l R)
    simp only [bipartiteAbove, bipartiteBelow] at inc
    rw [halves l P disj hp]
    refine Nat.ModEq.trans (b := ∑ C ∈ P, #{R ∈ T | R ⊆ C ∧ Pos l R}) ?_ ?_
    · apply Nat.ModEq.sum
      intro C hc
      have rests : {R ∈ T | R ⊆ C ∧ Pos l R} = {R ∈ C.powersetCard n | Pos l R} := by
        ext R
        rw [mem_filter, mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨⟨h.2.1,sizesT R h.1⟩,h.2.2⟩,
          fun h => ⟨mem_union_right _ (mem_biUnion.mpr ⟨C,hc,mem_powersetCard.mpr h.1⟩),
            h.1.1,h.2⟩⟩
      rw [rests]
      exact (byLadder l C (sizes C hc) (hp C hc)).symm
    · rw [inc]
      refine Nat.ModEq.trans ?_ smaller
      have extend : {R ∈ G | Pos l R} = {R ∈ T | R ∈ G ∧ Pos l R} := by
        ext R
        simp [T]
        tauto
      rw [extend, card_filter]
      apply Nat.ModEq.sum
      intro R hr
      by_cases good : Pos l R
      · simp only [good, and_true]
        by_cases boundary : R ∈ G
        · rw [ite_eq_left boundary, once R boundary]
        · rw [ite_eq_right boundary]
          rcases paired R (sizesT R hr) boundary with h|h <;> rw [h] <;> decide
      · simp [good, Nat.ModEq]

theorem certificate (n m : ℕ) (hn : 1 ≤ n)
    (bounds : ∀ u, valid n u → l u ≠ 0 ∧ |l u| ≤ m)
    (anti : ∀ u, valid n u → l (opposite u) = -l u)
    (grow : ∀ u w, valid n u → valid n w → u ⊂ w → l u ≠ -l w) :
    Odd (#{C ∈ ladders n | Pos l C}) ∧ n ≤ m := by
  have compatible (u w) (hu : valid n u) (hw : valid n w) (sub : u ⊆ w) :
      l u + l w ≠ 0 := by
    rcases eq_or_ssubset_of_subset sub with rfl|hs
    · have := (bounds u hu).1
      omega
    · have := grow u w hu hw hs
      omega
  have odd : Odd (#{C ∈ ladders n | Pos l C}) := by
    rw [Nat.odd_iff]
    apply parity l (n := n) ((sphere_cross n).sd flip_flip)
    intro C hc
    obtain ⟨_,words,chain⟩ := (mem_ladders hn).mp hc
    refine ⟨fun u hu => ⟨anti u (words u hu),(bounds u (words u hu)).1⟩, ?_⟩
    intro u hu w hw
    rcases chain u hu w hw with h | h
    · exact compatible u w (words u hu) (words w hw) h
    · rw [add_comm]
      exact compatible w u (words w hw) (words u hu) h
  refine ⟨odd, ?_⟩
  obtain ⟨C,hc⟩ := card_pos.mp odd.pos
  obtain ⟨hc,alt⟩ := mem_filter.mp hc
  obtain ⟨size,words,_⟩ := (mem_ladders hn).mp hc
  have sub : C.image (fun w => |l w|) ⊆ Icc (1 : ℤ) m := by
    intro k hk
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
    obtain ⟨nz,le⟩ := bounds w (words w hw)
    exact mem_Icc.mpr ⟨Int.one_le_abs nz, le⟩
  have rooms := card_le_card sub
  rw [card_image_of_injOn alt.1, size, Int.card_Icc] at rooms
  simpa using rooms

end Arche.Lessons.Astra.ClaimsColouring1.Ladders
