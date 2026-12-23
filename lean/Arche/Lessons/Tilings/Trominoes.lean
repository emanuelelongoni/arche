import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# A board with one missing square is covered by corner pieces

A square of the board is named by its lower left corner in `ℤ × ℤ`.
-/

namespace Arche.Lessons.Tilings.Trominoes

abbrev Cell := ℤ × ℤ

/-- The `2 × 2` block with lower left square `(x, y)`. -/
def block (x y : ℤ) : Finset Cell := {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)}

/-- A corner piece: three of the four squares of a `2 × 2` block. -/
def IsCorner (p : Finset Cell) : Prop := ∃ x y, ∃ m ∈ block x y, p = (block x y).erase m

/-- `R` is covered without overlap by corner pieces: they are pairwise disjoint with union `R`. -/
def Covered (R : Finset Cell) : Prop :=
  ∃ T : Finset (Finset Cell), (∀ p ∈ T, IsCorner p) ∧
    (T : Set (Finset Cell)).PairwiseDisjoint id ∧ T.biUnion id = R

/-- The `2ⁿ × 2ⁿ` board with lower left square `(x, y)`. -/
def board (n : ℕ) (x y : ℤ) : Finset Cell :=
  Finset.Ico x (x + 2 ^ n) ×ˢ Finset.Ico y (y + 2 ^ n)

lemma Covered.union {A B : Finset Cell} (hA : Covered A) (hB : Covered B)
    (h : Disjoint A B) : Covered (A ∪ B) := by
  obtain ⟨S, hS, dS, rfl⟩ := hA
  obtain ⟨T, hT, dT, rfl⟩ := hB
  refine ⟨S ∪ T, ?_, ?_, Finset.union_biUnion⟩
  · intro p hp
    exact (Finset.mem_union.1 hp).elim (hS p) (hT p)
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    refine ⟨dS, dT, fun p hp q hq _ => h.mono ?_ ?_⟩
    · exact Finset.subset_biUnion_of_mem id hp
    · exact Finset.subset_biUnion_of_mem id hq

lemma covered_corner {x y : ℤ} {m : Cell} (hm : m ∈ block x y) :
    Covered ((block x y).erase m) :=
  ⟨{(block x y).erase m}, by simpa using ⟨x, y, m, hm, rfl⟩, by simp, by simp⟩

/-- Four quarters with one missing square each, and a corner piece, disjoint from each other. -/
lemma assemble {A B C D E R : Finset Cell} (hA : Covered A) (hB : Covered B) (hC : Covered C)
    (hD : Covered D) (hE : Covered E) (h1 : Disjoint A B) (h2 : Disjoint (A ∪ B) C)
    (h3 : Disjoint (A ∪ B ∪ C) D) (h4 : Disjoint (A ∪ B ∪ C ∪ D) E)
    (h : A ∪ B ∪ C ∪ D ∪ E = R) : Covered R :=
  h ▸ (((hA.union hB h1).union hC h2).union hD h3).union hE h4

set_option maxHeartbeats 800000 in
/-- Step 1. If the claim holds for `n`, it holds for `n + 1`. -/
lemma step (n : ℕ) (ih : ∀ x y, ∀ m ∈ board n x y, Covered ((board n x y).erase m))
    (x y : ℤ) (m : Cell) (hm : m ∈ board (n + 1) x y) :
    Covered ((board (n + 1) x y).erase m) := by
  obtain ⟨u, v⟩ := m
  have pos : (0 : ℤ) < 2 ^ n := by positivity
  have two : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
  -- the side of a quarter; the central block has the lower left square `(x+s-1, y+s-1)`
  generalize hs : (2 : ℤ) ^ n = s at *
  simp only [board, two, hs, Finset.mem_product, Finset.mem_Ico] at ih hm
  -- in the quarter with the missing square use that square, in the others the central one
  by_cases hu : u < x + s <;> by_cases hv : v < y + s
  · refine assemble (ih x y (u, v) (by simp; omega))
      (ih (x + s) y (x + s, y + s - 1) (by simp; omega))
      (ih x (y + s) (x + s - 1, y + s) (by simp; omega))
      (ih (x + s) (y + s) (x + s, y + s) (by simp; omega))
      (covered_corner (x := x + s - 1) (y := y + s - 1) (m := (x + s - 1, y + s - 1))
        (by simp [block])) ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [Finset.disjoint_left]; rintro ⟨p, q⟩; simp [block]; omega)
      | (ext ⟨p, q⟩; simp [board, two, block]; omega)
  · refine assemble (ih x y (x + s - 1, y + s - 1) (by simp; omega))
      (ih (x + s) y (x + s, y + s - 1) (by simp; omega))
      (ih x (y + s) (u, v) (by simp; omega))
      (ih (x + s) (y + s) (x + s, y + s) (by simp; omega))
      (covered_corner (x := x + s - 1) (y := y + s - 1) (m := (x + s - 1, y + s))
        (by simp [block])) ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [Finset.disjoint_left]; rintro ⟨p, q⟩; simp [block]; omega)
      | (ext ⟨p, q⟩; simp [board, two, block]; omega)
  · refine assemble (ih x y (x + s - 1, y + s - 1) (by simp; omega))
      (ih (x + s) y (u, v) (by simp; omega))
      (ih x (y + s) (x + s - 1, y + s) (by simp; omega))
      (ih (x + s) (y + s) (x + s, y + s) (by simp; omega))
      (covered_corner (x := x + s - 1) (y := y + s - 1) (m := (x + s, y + s - 1))
        (by simp [block])) ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [Finset.disjoint_left]; rintro ⟨p, q⟩; simp [block]; omega)
      | (ext ⟨p, q⟩; simp [board, two, block]; omega)
  · refine assemble (ih x y (x + s - 1, y + s - 1) (by simp; omega))
      (ih (x + s) y (x + s, y + s - 1) (by simp; omega))
      (ih x (y + s) (x + s - 1, y + s) (by simp; omega))
      (ih (x + s) (y + s) (u, v) (by simp; omega))
      (covered_corner (x := x + s - 1) (y := y + s - 1) (m := (x + s, y + s))
        (by simp [block])) ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [Finset.disjoint_left]; rintro ⟨p, q⟩; simp [block]; omega)
      | (ext ⟨p, q⟩; simp [board, two, block]; omega)

/-- comb.tilings.trominoes.proof. If one arbitrary square `m` is removed from a `2ⁿ × 2ⁿ` board
(at any place of the plane), the rest is covered without overlap by corner pieces. -/
theorem certificate (n : ℕ) : ∀ (x y : ℤ), ∀ m ∈ board n x y,
    Covered ((board n x y).erase m) := by
  induction n with
  | zero =>
    -- nothing has to be covered
    intro x y m hm
    refine ⟨∅, by simp, by simp, ?_⟩
    ext ⟨p, q⟩
    obtain ⟨u, v⟩ := m
    simp only [board, Finset.mem_product, Finset.mem_Ico] at hm
    simp [board]
    omega
  | succ n ih => exact step n ih

end Arche.Lessons.Tilings.Trominoes
