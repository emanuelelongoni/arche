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
      have h : ({v,w} : Finset V) ⊆ t := insert_subset hv (singleton_subset_iff.mpr hw')
      exact ⟨⟨(edges _ h).mp (card_pair hw.symm), by simp⟩, h⟩
  rw [eq, card_image_of_injOn, card_erase_of_mem hv, ht]
  · intro a ha b hb h
    have := (mem_erase.mp (mem_coe.mp ha)).1
    change ({v,a} : Finset V) = {v,b} at h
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


/-- Count the dual regions as distinct polygonal boundaries, and the dual
edges as distinct pairs of adjacent triangles. Each incident triangle and
each incident edge contributes two flags at a fixed vertex. -/
theorem certificate [Fintype V] (E T : Finset (Finset V))
    (vertices : Fintype.card V = 12) (roads : E.card = 30) (fields : T.card = 20)
    (hE : ∀ e ∈ E, e.card = 2) (hT : ∀ t ∈ T, t.card = 3)
    (faces : ∀ t ∈ T, ∀ e ⊆ t, e.card = 2 → e ∈ E)
    (closed : ∀ e ∈ E, (stream T e).card = 2) (five : ∀ v, (star T v).card = 5) :
    (univ.image (lake E T)).card = 12 ∧
    (∀ L ∈ univ.image (lake E T), L.card = 5) ∧
    T.card = 20 ∧ (E.image (stream T)).card = 30 := by
  have inj := unique_stream E T hE hT closed
  have count (v : V) : (star E v).card = 5 := by
    have d := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := star E v) (t := star T v) (fun e t => e ⊆ t)
    have l (e) (he : e ∈ star E v) :
        ((star T v).filter (e ⊆ ·)).card = 2 := by
      obtain ⟨he,hv⟩ := mem_filter.mp he
      convert closed e he using 2
      ext t
      simp only [star, stream, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2 hv⟩,h.2⟩⟩
    have r (t) (ht : t ∈ star T v) :
        ((star E v).filter (· ⊆ t)).card = 2 := by
      obtain ⟨ht,hv⟩ := mem_filter.mp ht
      exact flag_count E v t hv (hT t ht) (fun e he => ⟨faces t ht e he,hE e⟩)
    simp only [bipartiteAbove, bipartiteBelow] at d
    rw [sum_congr rfl l, sum_congr rfl r, sum_const, sum_const, five, smul_eq_mul,
      smul_eq_mul] at d
    omega
  have sub (v : V) : star E v ⊆ E := filter_subset _ _
  have unique : Function.Injective (lake E T) := by
    intro v w h
    have same := (image_eq_image_iff_of_injOn inj (sub v) (sub w)).mp h
    by_contra ne
    have one : star E v ⊆ {({v,w} : Finset V)} := by
      intro e he
      obtain ⟨he',hv⟩ := mem_filter.mp he
      have hw : w ∈ e := (mem_filter.mp (same ▸ he : e ∈ star E w)).2
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hv (singleton_subset_iff.mpr hw))
        (by rw [hE e he', card_pair ne])).symm
    have := card_le_card one
    rw [count, card_singleton] at this
    omega
  refine ⟨by rw [card_image_of_injective _ unique, card_univ, vertices], ?_, fields,
    by rw [card_image_of_injOn inj, roads]⟩
  intro L h
  obtain ⟨v, _, rfl⟩ := mem_image.mp h
  rw [lake, card_image_of_injOn (inj.mono (show (star E v : Set (Finset V)) ⊆ E from sub v)),
    count]

end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams2.Map
