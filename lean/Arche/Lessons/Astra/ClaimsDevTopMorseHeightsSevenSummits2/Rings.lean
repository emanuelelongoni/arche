import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits2.Rings

variable {n : ℕ} [NeZero n]

/-- True marks a lower neighbour. Count each mixed-ring lower stretch by its last
member, where a lower neighbour gives way to a higher one cyclically. -/
def ends (l : Fin n → Bool) :=
  Finset.univ.filter fun i => l i = true ∧ l (i + 1) = false

def passes (l : Fin n → Bool) := (ends l).card - 1

def lower (h : Fin n → ℕ) (a : ℕ) (i : Fin n) : Bool := decide (h i < a)

theorem count_the_stretches :
    passes (lower ![3,7,2,1,8,9] 5) = 1 ∧
    passes (lower ![2,8,3,9,1,7] 5) = 2 ∧
    passes (lower ![1,2,9,8,3] 5) = 0 := by decide

lemma bound (l : Fin n → Bool) : 2 * (ends l).card ≤ n := by
  let s := ends l
  let t := s.image (fun i => i + 1)
  have d : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,hj0,rfl⟩ := Finset.mem_image.mp hj
    exact (by decide : true ≠ false) (((Finset.mem_filter.mp hi).2.1).symm.trans
      (Finset.mem_filter.mp hj0).2.2)
  have eq : t.card = s.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have h := Finset.card_le_univ (s ∪ t)
  rw [Finset.card_union_of_disjoint d,eq,Fintype.card_fin] at h
  rw [two_mul]
  exact h

theorem five_neighbours_monkey (l : Fin 5 → Bool) : passes l < 2 := by
  have := bound l
  unfold passes
  omega

def edges (l : Fin n → Bool) := (Finset.univ.filter fun i => l i = true).card

def triangles (l : Fin n → Bool) :=
  (Finset.univ.filter fun i => l i = true ∧ l (i + 1) = true).card

def changeN (l : Fin n → Bool) : ℤ := 1 - (edges l : ℤ) + triangles l

lemma split (l : Fin n → Bool) : triangles l + (ends l).card = edges l := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i => l i = true) (fun i => l (i+1) = true)
  simpa [triangles,ends,edges,Finset.filter_filter] using h

theorem what_gets_wet (l : Fin 7 → Bool) (he : edges l = 5) (hs : (ends l).card = 2) :
    edges l = 5 ∧ triangles l = 3 ∧ changeN l = -1 := by
  have h := split l
  unfold changeN
  omega

end Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits2.Rings
