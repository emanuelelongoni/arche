import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove1.Score

abbrev Tile := Fin 3 × Fin 8

def height (t : Tile) : ℕ := 2 ^ (t.1.val + 1)
def width (t : Tile) : ℕ := 8 / height t
def left (t : Tile) : ℕ := (t.2.val % height t) * width t
def bottom (t : Tile) : ℕ := (t.2.val / height t) * height t

def under (s u : Tile) : Bool :=
  decide (left u ≤ left s ∧ left s + width s ≤ left u + width u ∧
    bottom s ≤ bottom u ∧ bottom u + height u ≤ bottom s + height s)

def serves (h : Fin 8 → Fin 8) (t : Tile) : Bool :=
  decide (∃ x : Fin 8,
    (left t ≤ x.val ∧ x.val < left t + width t ∧
      bottom t + height t / 2 ≤ (h x).val ∧ (h x).val < bottom t + height t))

def tops (h : Fin 8 → Fin 8) : Finset Tile :=
  Finset.univ.filter fun s => serves h s && !(decide (∃ u : Tile,
    u ≠ s ∧ serves h u = true ∧ under s u = true))

private theorem steady_check : ∀ c : Fin 8, c ≠ 0 →
    (∑ t ∈ tops (fun _ => c), width t) = 8 ∧
    ∀ s ∈ tops (fun _ => c), ∀ u ∈ tops (fun _ => c), width s = width u := by
  decide +kernel

theorem constant_cut (h : Fin 8 → Fin 8) (c : Fin 8) (hc : c ≠ 0) (hh : ∀ x, h x = c) :
    (∑ t ∈ tops h, width t) = 8 ∧ ∀ s ∈ tops h, ∀ u ∈ tops h, width s = width u := by
  rw [funext hh]
  exact steady_check c hc

end Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove1.Score
