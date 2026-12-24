import Arche.Lessons.Graphs.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.ZMod.Basic

/-! x.comb.topological.odd-cycle.solution: the stable sets with `k` of `2k + 1` numbers on a
circle form a cycle. The numbers are residues modulo `2k + 1`. -/

open Finset
namespace Arche.Lessons.TopologicalCombinatorics.OddCycle

variable {k : ℕ}

/-- `k` numbers on the circle without two neighbours. -/
def Stable (k : ℕ) (A : Finset (ZMod (2*k+1))) : Prop := A.card = k ∧ ∀ a ∈ A, a+1 ∉ A

/-- The set `A_j = {j, j+2, …, j+2k-2}`. -/
def arc (k : ℕ) (j : ZMod (2*k+1)) : Finset (ZMod (2*k+1)) :=
  (range k).image fun m : ℕ => j + ((2*m : ℕ) : ZMod (2*k+1))

lemma cast_inj {a b : ℕ} (ha : a ≤ 2*k) (hb : b ≤ 2*k)
    (h : (a : ZMod (2*k+1)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact h

lemma around : ((2*k : ℕ) : ZMod (2*k+1)) = -1 := by
  have := ZMod.natCast_self (2*k+1)
  rw [Nat.cast_add, Nat.cast_one] at this
  exact eq_neg_of_add_eq_zero_left this

lemma mem_arc {j x : ZMod (2*k+1)} : x ∈ arc k j ↔ ∃ m < k, x = j + ((2*m : ℕ) : ZMod _) := by
  simp [arc, eq_comm]

/-- Each number is `j + r` with `r ≤ 2k`. -/
lemma offset (j x : ZMod (2*k+1)) : ∃ r ≤ 2*k, x = j + ((r : ℕ) : ZMod (2*k+1)) :=
  ⟨(x-j).val, Nat.lt_succ_iff.mp (ZMod.val_lt _), by rw [ZMod.natCast_zmod_val]; ring⟩

lemma offset_mem {j : ZMod (2*k+1)} {r : ℕ} (hr : r ≤ 2*k) :
    j + (r : ZMod (2*k+1)) ∈ arc k j ↔ r % 2 = 0 ∧ r < 2*k := by
  rw [mem_arc]
  constructor
  · rintro ⟨m,hm,e⟩
    have := cast_inj hr (by omega) (add_left_cancel e)
    omega
  · rintro ⟨h,l⟩
    exact ⟨r/2, by omega, by rw [show 2*(r/2) = r by omega]⟩

lemma arc_stable (j : ZMod (2*k+1)) : Stable k (arc k j) := by
  constructor
  · rw [arc, card_image_of_injOn, card_range]
    intro a ha b hb e
    have ha := mem_range.mp ha
    have hb := mem_range.mp hb
    have := cast_inj (k := k) (by omega) (by omega) (add_left_cancel e)
    omega
  · intro a ha h
    obtain ⟨m,hm,rfl⟩ := mem_arc.mp ha
    rw [add_assoc, ← Nat.cast_add_one, offset_mem (by omega)] at h
    omega

/-- Step 1. Each stable set with `k` elements is one of the sets `A_j`: exactly one gap has two
numbers, and `j` is the element after it. -/
lemma eq_arc {A : Finset (ZMod (2*k+1))} (hA : Stable k A) : ∃ j, A = arc k j := by
  classical
  -- the numbers outside `A`, and those directly after an element
  let N := A.image fun a => a+1
  have cN : N.card = k := by rw [card_image_of_injective _ (add_left_injective 1), hA.1]
  have sub : N ⊆ Aᶜ := fun x hx => by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_compl.mpr (hA.2 a ha)
  have one : (Aᶜ \ N).card = 1 := by
    rw [card_sdiff_of_subset sub, card_compl, ZMod.card, hA.1, cN]; omega
  obtain ⟨g,hg⟩ := card_eq_one.mp one
  have gm : g ∈ Aᶜ \ N := by rw [hg]; exact mem_singleton_self g
  have gA : g ∉ A := mem_compl.mp (mem_sdiff.mp gm).1
  have only (x) (hx : x+1 ∉ A) (ne : x+1 ≠ g) : x ∈ A := by
    by_contra n
    refine ne (mem_singleton.mp (hg ▸ mem_sdiff.mpr ⟨mem_compl.mpr hx, fun h => n ?_⟩))
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    exact add_right_cancel e ▸ ha
  refine ⟨g+1, (eq_of_subset_of_card_le ?_ (by rw [hA.1, (arc_stable _).1])).symm⟩
  suffices h : ∀ m < k, g+1 + ((2*m : ℕ) : ZMod (2*k+1)) ∈ A by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_arc.mp hx
    exact h m hm
  -- after an element comes a gap, and the next gap with two numbers is at `g`
  have step (r : ℕ) (hr : r+1 ≤ 2*k) (h : g + (r : ZMod (2*k+1)) ∉ A) :
      g + ((r+1 : ℕ) : ZMod (2*k+1)) ∈ A := by
    by_contra n
    have ne : g + ((r+1 : ℕ) : ZMod (2*k+1)) ≠ g := by
      intro e
      have : ((r+1 : ℕ) : ZMod (2*k+1)) = ((0:ℕ) : ZMod _) := by
        rw [Nat.cast_zero]; exact add_left_cancel (e.trans (add_zero g).symm)
      have := cast_inj hr (by omega) this
      omega
    rw [Nat.cast_add_one, ← add_assoc] at n ne
    exact h (only _ n ne)
  intro m
  induction m with
  | zero =>
    intro hm
    simpa using step 0 (by omega) (by simpa using gA)
  | succ m ih =>
    intro hm
    have a := hA.2 _ (ih (by omega))
    have := step (2*m+2) (by omega) (by
      convert a using 2
      push_cast; ring)
    convert this using 1
    push_cast; ring

/-- Step 1, second part. The sets `A_j` are different. -/
lemma arc_injective : Function.Injective (arc k) := by
  intro i j e
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · exact Subsingleton.elim (α := Fin 1) i j
  have hi : i ∈ arc k j := by
    rw [← e]; exact mem_arc.mpr ⟨0, hk, by simp⟩
  obtain ⟨m,hm,rfl⟩ := mem_arc.mp hi
  rcases m with _|m
  · simp
  -- otherwise the number two places before `i` is in `A_j`, but it is in the gap of `A_i`
  exfalso
  have a : j + ((2*m : ℕ) : ZMod (2*k+1)) ∈ arc k j := mem_arc.mpr ⟨m, by omega, rfl⟩
  rw [← e] at a
  have b : j + ((2*m : ℕ) : ZMod (2*k+1)) =
      j + ((2*(m+1) : ℕ) : ZMod (2*k+1)) + ((2*k-1 : ℕ) : ZMod (2*k+1)) := by
    rw [Nat.cast_sub (by omega), around]; push_cast; ring
  rw [b, offset_mem (by omega)] at a
  omega

lemma shift (j : ZMod (2*k+1)) (n : ℕ) :
    j + 1 + (n : ZMod (2*k+1)) = j + ((n+1 : ℕ) : ZMod (2*k+1)) := by
  push_cast; ring

/-- The numbers outside `A_j` are those of `A_{j+1}` and `j - 1`. -/
lemma outside {j x : ZMod (2*k+1)} : x ∉ arc k j ↔ x ∈ arc k (j+1) ∨ x = j-1 := by
  obtain ⟨r,hr,rfl⟩ := offset j x
  have last : j + (r : ZMod (2*k+1)) = j-1 ↔ r = 2*k := by
    rw [sub_eq_add_neg, ← around, add_right_inj]
    exact ⟨cast_inj hr le_rfl, fun h => by rw [h]⟩
  rw [offset_mem hr, last, mem_arc]
  constructor
  · intro h
    by_cases l : r = 2*k
    · exact Or.inr l
    refine Or.inl ⟨r/2, by omega, ?_⟩
    rw [shift, show 2*(r/2)+1 = r by omega]
  · rintro (⟨m,hm,e⟩|h)
    · rw [shift] at e
      have := cast_inj hr (by omega) (add_left_cancel e)
      omega
    · omega

/-- Step 2. The stable sets disjoint from `A_j` are `A_{j+1}` and `A_{j-1}`. -/
lemma neighbours (hk : 1 ≤ k) {j : ZMod (2*k+1)} {B : Finset (ZMod (2*k+1))} (hB : Stable k B) :
    Disjoint (arc k j) B ↔ B = arc k (j+1) ∨ B = arc k (j-1) := by
  constructor
  · intro dis
    have out {x} (hx : x ∈ B) : x ∈ arc k (j+1) ∨ x = j-1 :=
      outside.mp (disjoint_right.mp dis hx)
    by_cases h : j-1 ∈ B
    · -- then `j - 2` is omitted
      have h2 : j-2 ∉ B := fun a => hB.2 _ a (by convert h using 1; ring)
      refine Or.inr (eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hB.1, (arc_stable _).1]))
      rcases out hx with a|rfl
      · obtain ⟨m,hm,rfl⟩ := mem_arc.mp a
        have ne : m ≠ k-1 := by
          rintro rfl
          apply h2
          convert hx using 1
          rw [show 2*(k-1) = 2*k-2 by omega, Nat.cast_sub (by omega), around]
          push_cast; ring
        exact mem_arc.mpr ⟨m+1, by omega, by push_cast; ring⟩
      · exact mem_arc.mpr ⟨0, hk, by simp⟩
    · refine Or.inl (eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hB.1, (arc_stable _).1]))
      rcases out hx with a|rfl
      · exact a
      · exact absurd hx h
  · have next (i : ZMod (2*k+1)) : Disjoint (arc k i) (arc k (i+1)) :=
      disjoint_right.mpr fun x hx => outside.mpr (Or.inl hx)
    rintro (rfl|rfl)
    · exact next j
    · have := next (j-1)
      rw [sub_add_cancel] at this
      exact this.symm

/-- The graph of the stable sets, joined if they are disjoint. -/
def graph (k : ℕ) : SimpleGraph {A // Stable k A} where
  Adj A B := A ≠ B ∧ Disjoint A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `j ↦ A_j` is an isomorphism from the cycle with `2k + 1` places. -/
noncomputable def cycle (hk : 1 ≤ k) : SimpleGraph.cycleGraph (2*k+1) ≃g graph k where
  toEquiv := Equiv.ofBijective (fun j : ZMod (2*k+1) => ⟨arc k j, arc_stable j⟩)
    ⟨fun i j e => arc_injective (congrArg Subtype.val e), fun A => by
      obtain ⟨j,hj⟩ := eq_arc A.2
      exact ⟨j, Subtype.ext hj.symm⟩⟩
  map_rel_iff' := by
    intro i j
    change ZMod (2*k+1) at i j
    have : Fact (1 < 2*k+1) := ⟨by omega⟩
    have val (x : ZMod (2*k+1)) : x.val = 1 ↔ x = 1 :=
      ⟨fun h => ZMod.val_injective _ (h.trans (ZMod.val_one _).symm), fun h => h ▸ ZMod.val_one _⟩
    have right : (SimpleGraph.cycleGraph (2*k+1)).Adj i j ↔ i-j = 1 ∨ j-i = 1 := by
      rw [← val, ← val]
      exact SimpleGraph.cycleGraph_adj'
    rw [right]
    change ((⟨arc k i,_⟩ : {A // Stable k A}) ≠ ⟨arc k j,_⟩ ∧ Disjoint (arc k i) (arc k j)) ↔ _
    rw [neighbours hk (arc_stable j), arc_injective.eq_iff, arc_injective.eq_iff]
    constructor
    · rintro ⟨_,rfl|rfl⟩
      · right; ring
      · left; ring
    · intro h
      have h' : j = i+1 ∨ j = i-1 := by
        rcases h with h|h
        · right; rw [← h]; ring
        · left; rw [← h]; ring
      refine ⟨fun e => ?_, h'⟩
      have e := arc_injective (congrArg Subtype.val e)
      subst e
      simp at h

/-- Step 3. Three colours are needed and enough for a cycle of odd length. -/
lemma three (m : ℕ) : (SimpleGraph.cycleGraph (2*m+3)).chromaticNumber = 3 := by
  refine SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (n := 2).mpr ⟨?_,?_⟩
  · -- alternately, and the last one gets the third colour
    let c (x : Fin (2*m+3)) : Fin 3 := if x.val = 2*m+2 then 2 else if x.val % 2 = 0 then 0 else 1
    have key (u v : Fin (2*m+3)) (h : (u-v).val = 1) : c u ≠ c v := by
      have hu := u.2
      have hv := v.2
      have : u.val = v.val+1 ∨ (v.val = 2*m+2 ∧ u.val = 0) := by
        rw [Fin.val_sub] at h
        by_cases l : 2*m+3 - v.val + u.val < 2*m+3
        · rw [Nat.mod_eq_of_lt l] at h; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      simp only [c]
      split_ifs <;> first | (exfalso; omega) | decide
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} h => ?_⟩
    rcases SimpleGraph.cycleGraph_adj'.mp h with h|h
    · exact key u v h
    · exact (key v u h).symm
  · rintro ⟨c⟩
    have even := Graphs.Bipartite.coloring.mp
      ⟨fun x => decide (c x = 0), fun x y h e => c.valid h (by
        have : c x = 0 ↔ c y = 0 := by simpa using e
        revert this
        generalize c x = a; generalize c y = b
        revert a b; decide)⟩ _ _ (SimpleGraph.cycleGraph.isCycle_cycle (n := 2*m))
    rw [SimpleGraph.cycleGraph.length_cycle, Nat.even_iff] at even
    omega

/-- x.comb.topological.odd-cycle.solution: for `k ≥ 2` the graph is a cycle of length `2k + 1`,
and the least number of colours is three. -/
theorem solution (hk : 2 ≤ k) :
    Nonempty (graph k ≃g SimpleGraph.cycleGraph (2*k+1)) ∧ (graph k).chromaticNumber = 3 := by
  have e := cycle (k := k) (by omega)
  refine ⟨⟨e.symm⟩, ?_⟩
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  rw [← SimpleGraph.chromaticNumber_congr e]
  exact three m

end Arche.Lessons.TopologicalCombinatorics.OddCycle
