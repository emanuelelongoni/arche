import Arche.Lessons.CombSecondProofs.CupsCapsSharp

open Finset
namespace Arche.Lessons.CombSecondProofs.SixPoints
open Arche.Lessons.CombSecondProofs.CupsCaps Arche.Lessons.CombSecondProofs.CupsCapsSharp
open scoped Classical

/-- The first three points. -/
noncomputable def first : Finset Plane := {(0,0), (1,1), (2,0)}

/-- The last three points. -/
noncomputable def last : Finset Plane := {(3,6), (4,5), (5,6)}

/-- The six points. -/
noncomputable def six : Finset Plane := {(0,0), (1,1), (2,0), (3,6), (4,5), (5,6)}

/-- The corners of the parallelogram. -/
noncomputable def corners : Finset Plane := {(0,0), (2,0), (5,6), (3,6)}

lemma six_eq : six = first ∪ last := by
  ext; simp only [six, first, last, mem_union, mem_insert, mem_singleton]; tauto

lemma mem_first {p : Plane} : p ∈ first ↔ p = (0,0) ∨ p = (1,1) ∨ p = (2,0) := by simp [first]
lemma mem_last {p : Plane} : p ∈ last ↔ p = (3,6) ∨ p = (4,5) ∨ p = (5,6) := by simp [last]

lemma card_first : first.card = 3 := by
  rw [first, card_insert_of_notMem (by simp), card_pair (by simp)]

lemma card_last : last.card = 3 := by
  rw [last, card_insert_of_notMem (by simp), card_pair (by simp)]

/-- Every line from one of the first three to one of the last three has a slope of at least 6/5,
and the smallest one belongs to `(0,0)` and `(5,6)`. -/
lemma steep {a b : Plane} (ha : a ∈ first) (hb : b ∈ last) :
    6/5 ≤ slopeOf a b ∧ (slopeOf a b = 6/5 ↔ a = (0,0) ∧ b = (5,6)) := by
  rcases mem_first.mp ha with rfl | rfl | rfl <;> rcases mem_last.mp hb with rfl | rfl | rfl <;>
    norm_num [slopeOf]

lemma flat_first {a b : Plane} (ha : a ∈ first) (hb : b ∈ first) (l : a.1 < b.1) :
    slopeOf a b ≤ 1 := by
  rcases mem_first.mp ha with rfl | rfl | rfl <;> rcases mem_first.mp hb with rfl | rfl | rfl <;>
    first | (norm_num at l; done) | norm_num [slopeOf]

lemma flat_last {a b : Plane} (ha : a ∈ last) (hb : b ∈ last) (l : a.1 < b.1) :
    slopeOf a b ≤ 1 := by
  rcases mem_last.mp ha with rfl | rfl | rfl <;> rcases mem_last.mp hb with rfl | rfl | rfl <;>
    first | (norm_num at l; done) | norm_num [slopeOf]

lemma far : FarAbove first last := by
  refine ⟨fun a ha b hb => ?_, fun a ha b hb => ⟨fun c hc d hd l => ?_, fun c hc d hd l => ?_⟩⟩
  · rcases mem_first.mp ha with rfl | rfl | rfl <;> rcases mem_last.mp hb with rfl | rfl | rfl <;>
      norm_num
  · linarith [(steep ha hb).1, flat_first hc hd l]
  · linarith [(steep ha hb).1, flat_last hc hd l]

/-- Three of the first points from left to right have the slopes 1 and -1. -/
lemma triple_first {a b c : Plane} (ha : a ∈ first) (hb : b ∈ first) (hc : c ∈ first)
    (ab : a.1 < b.1) (bc : b.1 < c.1) : slopeOf a b = 1 ∧ slopeOf b c = -1 := by
  rcases mem_first.mp ha with rfl | rfl | rfl <;> rcases mem_first.mp hb with rfl | rfl | rfl <;>
    norm_num at ab <;> rcases mem_first.mp hc with rfl | rfl | rfl <;>
    first | (norm_num at bc; done) | norm_num [slopeOf]

/-- Three of the last points from left to right have the slopes -1 and 1. -/
lemma triple_last {a b c : Plane} (ha : a ∈ last) (hb : b ∈ last) (hc : c ∈ last)
    (ab : a.1 < b.1) (bc : b.1 < c.1) : slopeOf a b = -1 ∧ slopeOf b c = 1 := by
  rcases mem_last.mp ha with rfl | rfl | rfl <;> rcases mem_last.mp hb with rfl | rfl | rfl <;>
    norm_num at ab <;> rcases mem_last.mp hc with rfl | rfl | rfl <;>
    first | (norm_num at bc; done) | norm_num [slopeOf]

lemma spread_first : Spread first := by
  intro a ha b hb e
  rcases mem_first.mp ha with rfl | rfl | rfl <;> rcases mem_first.mp hb with rfl | rfl | rfl <;>
    first | rfl | norm_num at e

lemma spread_last : Spread last := by
  intro a ha b hb e
  rcases mem_last.mp ha with rfl | rfl | rfl <;> rcases mem_last.mp hb with rfl | rfl | rfl <;>
    first | rfl | norm_num at e

lemma general_six : General six := by
  rw [six_eq]
  apply general_union spread_first spread_last _ _ far
  · apply general_of_sorted spread_first
    intro a ha b hb c hc ab bc
    obtain ⟨u, v⟩ := triple_first ha hb hc ab bc
    norm_num [u, v]
  · apply general_of_sorted spread_last
    intro a ha b hb c hc ab bc
    obtain ⟨u, v⟩ := triple_last ha hb hc ab bc
    norm_num [u, v]

/-- A chain is not longer than the set. -/
lemma short {P : Finset Plane} {r : ℕ} {p : ℕ → Plane}
    (h : ∀ i, i + 1 < r → (p i).1 < (p (i+1)).1) (m : ∀ i < r, p i ∈ P) : r ≤ P.card := by
  simpa using card_le_card_of_injOn (s := range r) p (fun i hi => m i (mem_range.mp hi))
    (chain_injOn h)

lemma no_cup_first : ¬ HasCup first 3 := by
  rintro ⟨p, hp, m⟩
  obtain ⟨u, v⟩ := triple_first (m 0 (by omega)) (m 1 (by omega)) (m 2 (by omega))
    (hp.1 0 (by omega)) (hp.1 1 (by omega))
  have s := hp.2 0 (by omega)
  norm_num [u, v] at s

lemma no_cap_last : ¬ HasCap last 3 := by
  rintro ⟨p, hp, m⟩
  obtain ⟨u, v⟩ := triple_last (m 0 (by omega)) (m 1 (by omega)) (m 2 (by omega))
    (hp.1 0 (by omega)) (hp.1 1 (by omega))
  have s := hp.2 0 (by omega)
  norm_num [u, v] at s

lemma no_cup_six : ¬ HasCup six 4 := by
  rw [six_eq]
  refine no_cup far no_cup_first ?_
  rintro ⟨p, hp, m⟩
  have := short hp.1 m
  rw [card_last] at this
  omega

lemma no_cap_six : ¬ HasCap six 4 := by
  rw [six_eq]
  refine no_cap far ?_ no_cap_last
  rintro ⟨p, hp, m⟩
  have := short hp.1 m
  rw [card_first] at this
  omega

lemma not_both {q : Plane} (x : q ∈ first) (y : q ∈ last) : False := lt_irrefl _ (far.1 q x q y)

/-- A cup has at most two of the first three points; if it has also one of the last three, it
ends there; so it has at most three points. -/
lemma cup_shape {r : ℕ} {p : ℕ → Plane} (hp : IsCup r p) (m : ∀ i < r, p i ∈ six) :
    ((range r).filter fun i => p i ∈ first).card ≤ 2 ∧
    (∀ i < r, ∀ j < r, p i ∈ first → p j ∈ last → j + 1 = r) ∧ r ≤ 3 := by
  have m' : ∀ i < r, p i ∈ first ∪ last := by rwa [six_eq] at m
  refine ⟨?_, fun i hi j hj x y => ?_, ?_⟩
  · have sub : ((range r).filter fun i => p i ∈ first) ⊆ range 2 := by
      intro i hi
      obtain ⟨hi, x⟩ := mem_filter.mp hi
      have hi := mem_range.mp hi
      rw [mem_range]
      by_contra big
      exact no_cup_first ⟨p, ⟨fun j hj => hp.1 j (by omega), fun j hj => hp.2 j (by omega)⟩,
        fun j hj => initial far hp.1 m' hi x j (by omega)⟩
    simpa using card_le_card sub
  · obtain ⟨h, hh, xh, yh⟩ := crossing m' (initial far hp.1 m' hi x 0 (by omega)) hj
      (fun z => not_both z y)
    have := cup_crossing far hp m' (by omega) xh yh
    omega
  · by_contra big
    exact no_cup_six ⟨p, ⟨fun j hj => hp.1 j (by omega), fun j hj => hp.2 j (by omega)⟩,
      fun j hj => m j (by omega)⟩

/-- A cap has at most two of the last three points, and only its first point can be one of the
first three if it has one of the last. -/
lemma cap_shape {r : ℕ} {p : ℕ → Plane} (hp : IsCap r p) (m : ∀ i < r, p i ∈ six) :
    ((range r).filter fun i => p i ∈ last).card ≤ 2 ∧
    (∀ i < r, ∀ j < r, p i ∈ first → p j ∈ last → i = 0) ∧ r ≤ 3 := by
  have m' : ∀ i < r, p i ∈ first ∪ last := by rwa [six_eq] at m
  refine ⟨?_, fun i hi j hj x y => ?_, ?_⟩
  · have sub : ((range r).filter fun i => p i ∈ last) ⊆ Ico (r-2) r := by
      intro i hi
      obtain ⟨hi, y⟩ := mem_filter.mp hi
      have hi := mem_range.mp hi
      rw [mem_Ico]
      refine ⟨?_, hi⟩
      by_contra big
      refine no_cap_last ⟨fun j => p (i+j), ⟨fun j hj => hp.1 (i+j) (by omega),
        fun j hj => hp.2 (i+j) (by omega)⟩, fun j hj => ?_⟩
      exact (mem_union.mp (m' (i+j) (by omega))).resolve_left fun x =>
        not_both (initial far hp.1 m' (by omega) x i (by omega)) y
    refine (card_le_card sub).trans ?_
    rw [Nat.card_Ico]
    omega
  · obtain ⟨h, hh, xh, yh⟩ := crossing m' (initial far hp.1 m' hi x 0 (by omega)) hj
      (fun z => not_both z y)
    obtain rfl := cap_crossing far hp m' (by omega) xh yh
    by_contra ne
    exact not_both (initial far hp.1 m' hi x (0+1) (by omega)) yh
  · by_contra big
    exact no_cap_six ⟨p, ⟨fun j hj => hp.1 j (by omega), fun j hj => hp.2 j (by omega)⟩,
      fun j hj => m j (by omega)⟩

/-- The three points of a list as a chain. -/
def three (a b c : Plane) : ℕ → Plane
  | 0 => a
  | 1 => b
  | _ => c

lemma cap_first : IsCap 3 (three (0,0) (1,1) (2,0)) := by
  constructor
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals norm_num [three]
  · intro i hi
    obtain rfl : i = 0 := by omega
    norm_num [three, slopeOf]

lemma cup_last : IsCup 3 (three (3,6) (4,5) (5,6)) := by
  constructor
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals norm_num [three]
  · intro i hi
    obtain rfl : i = 0 := by omega
    norm_num [three, slopeOf]

lemma corners_sub : corners ⊆ six := by
  intro p hp
  simp only [corners, six, mem_insert, mem_singleton] at hp ⊢
  tauto

lemma corners_position : Position corners := by
  intro x hx
  have hx' : x = (0,0) ∨ x = (2,0) ∨ x = (5,6) ∨ x = (3,6) := by simpa [corners] using hx
  have mem {y : Plane} (hy : y ∈ corners) : y = (0,0) ∨ y = (2,0) ∨ y = (5,6) ∨ y = (3,6) := by
    simpa [corners] using hy
  rcases hx' with rfl | rfl | rfl | rfl
  · apply one_side 1 1
    intro y hy ne
    rcases mem hy with rfl | rfl | rfl | rfl <;> first | exact absurd rfl ne | norm_num
  · apply one_side (-1) 1
    intro y hy ne
    rcases mem hy with rfl | rfl | rfl | rfl <;> first | exact absurd rfl ne | norm_num
  · apply one_side (-1) (-1)
    intro y hy ne
    rcases mem hy with rfl | rfl | rfl | rfl <;> first | exact absurd rfl ne | norm_num
  · apply one_side 1 (-1)
    intro y hy ne
    rcases mem hy with rfl | rfl | rfl | rfl <;> first | exact absurd rfl ne | norm_num

/-- comb.second-proofs.eg-six-points. All claims of the example about the six points. -/
theorem six_points :
    -- the bound for `k = l = 4`, the number of points, the general position
    ((4+4-4).choose (4-2) + 1 = 7 ∧ six.card = 6 ∧ Spread six ∧ General six) ∧
    -- no cup and no cap with four points
    (¬ HasCup six 4 ∧ ¬ HasCap six 4) ∧
    -- the first three points form a cap and the last three a cup, with the slopes named
    (IsCap 3 (three (0,0) (1,1) (2,0)) ∧ slopeOf (0,0) (1,1) = 1 ∧ slopeOf (1,1) (2,0) = -1) ∧
    (IsCup 3 (three (3,6) (4,5) (5,6)) ∧ slopeOf (3,6) (4,5) = -1 ∧ slopeOf (4,5) (5,6) = 1) ∧
    -- the lines between the two halves
    (∀ a ∈ first, ∀ b ∈ last, 6/5 ≤ slopeOf a b ∧ (slopeOf a b = 6/5 ↔ a = (0,0) ∧ b = (5,6))) ∧
    -- the shape of all cups and caps
    (∀ r p, IsCup r p → (∀ i < r, p i ∈ six) →
      ((range r).filter fun i => p i ∈ first).card ≤ 2 ∧
      (∀ i < r, ∀ j < r, p i ∈ first → p j ∈ last → j + 1 = r) ∧ r ≤ 3) ∧
    (∀ r p, IsCap r p → (∀ i < r, p i ∈ six) →
      ((range r).filter fun i => p i ∈ last).card ≤ 2 ∧
      (∀ i < r, ∀ j < r, p i ∈ first → p j ∈ last → i = 0) ∧ r ≤ 3) ∧
    -- the parallelogram
    (corners ⊆ six ∧ corners.card = 4 ∧ Position corners ∧
      ((2,0) : Plane) - (0,0) = (5,6) - (3,6) ∧ ¬ HasCup corners 4 ∧ ¬ HasCap corners 4) := by
  refine ⟨⟨by decide, ?_, ?_, general_six⟩, ⟨no_cup_six, no_cap_six⟩,
    ⟨cap_first, by norm_num [slopeOf], by norm_num [slopeOf]⟩,
    ⟨cup_last, by norm_num [slopeOf], by norm_num [slopeOf]⟩,
    fun a ha b hb => steep ha hb, fun r p => cup_shape, fun r p => cap_shape,
    corners_sub, ?_, corners_position, by norm_num, ?_, ?_⟩
  · rw [six_eq, card_union_of_disjoint (disjoint_left.mpr fun _ => not_both), card_first, card_last]
  · rw [six_eq]; exact spread_union spread_first spread_last far
  · rw [corners, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
      card_pair (by simp)]
  · exact fun ⟨p, hp, m⟩ => no_cup_six ⟨p, hp, fun i hi => corners_sub (m i hi)⟩
  · exact fun ⟨p, hp, m⟩ => no_cap_six ⟨p, hp, fun i hi => corners_sub (m i hi)⟩

end Arche.Lessons.CombSecondProofs.SixPoints
