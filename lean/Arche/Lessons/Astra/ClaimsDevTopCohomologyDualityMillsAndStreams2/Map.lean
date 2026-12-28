import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams2.Map

open Finset

variable {V : Type*} [DecidableEq V]

/-- At each corner restrict both incidences to the star of that corner. -/
def star (S : Finset (Finset V)) (v : V) := S.filter (v ∈ ·)

/-- The stream crossing an edge is the pair of triangles containing it. -/
def stream (T : Finset (Finset V)) (e : Finset V) := T.filter (e ⊆ ·)

/-- A dual face, specified by its boundary in the dual map. -/
def lake (E T : Finset (Finset V)) (v : V) := (star E v).image (stream T)

lemma flag_count (E : Finset (Finset V)) (v : V) (t : Finset V) (hv : v ∈ t)
    (ht : t.card = 3) (edges : ∀ e ⊆ t, e.card = 2 ↔ e ∈ E) :
    ((star E v).filter (· ⊆ t)).card = 2 := by
  have eq : (star E v).filter (· ⊆ t) = (t.erase v).image (fun w => ({v,w} : Finset V)) := by
    ext e
    simp only [star, mem_filter, mem_image, mem_erase]
    constructor
    · rintro ⟨⟨he,hv'⟩, h⟩
      have c := (edges e h).mpr he
      obtain ⟨w, hw⟩ := card_eq_one.mp (show (e.erase v).card = 1 by
        rw [card_erase_of_mem hv', c])
      have hw' := mem_erase.mp (show w ∈ e.erase v by simp [hw])
      exact ⟨w, ⟨hw'.1, h hw'.2⟩, by rw [← hw, insert_erase hv']⟩
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      have h : ({v,w} : Finset V) ⊆ t := by simp [hv,hw']
      exact ⟨⟨(edges _ h).mp (card_pair hw.symm), by simp⟩, h⟩
  rw [eq, card_image_of_injOn, card_erase_of_mem hv, ht]
  · intro a ha b hb h
    have := (mem_erase.mp (mem_coe.mp ha)).1
    have hin : a ∈ ({v,b} : Finset V) := h ▸ (by simp : a ∈ ({v,a} : Finset V))
    simpa [this] using hin

/-- Two distinct triangles cannot share two different edges. -/
lemma unique_stream (E T : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = 2)
    (hT : ∀ t ∈ T, t.card = 3) (closed : ∀ e ∈ E, (stream T e).card = 2) :
    Set.InjOn (stream T) E := by
  intro e he f hf eq
  obtain ⟨t,u,ne,h⟩ := card_eq_two.mp (closed e he)
  have he' : t ∈ stream T e ∧ u ∈ stream T e := by simp [h]
  have hf' : t ∈ stream T f ∧ u ∈ stream T f := by rw [← eq]; exact he'
  simp only [stream, mem_filter] at he' hf'
  have bound : (t ∩ u).card < t.card := by
    apply card_lt_card
    refine ⟨inter_subset_left, fun g => ne ?_⟩
    exact eq_of_subset_of_card_le (g.trans inter_subset_right)
      (by rw [hT t he'.1.1, hT u he'.2.1])
  rw [hT t he'.1.1] at bound
  exact (eq_of_subset_of_card_le (subset_inter he'.1.2 he'.2.2)
    (by rw [hE e he]; omega)).trans
    (eq_of_subset_of_card_le (subset_inter hf'.1.2 hf'.2.2) (by rw [hE f hf]; omega)).symm

