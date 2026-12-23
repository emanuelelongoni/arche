import Mathlib

namespace Arche.Lessons.Designs.FalseEuler

abbrev D := Fin 10

def table : D → D → Fin 100 := ![
  ![0, 47, 18, 76, 29, 93, 85, 34, 61, 52],
  ![86, 11, 57, 28, 70, 39, 94, 45, 2, 63],
  ![95, 80, 22, 67, 38, 71, 49, 56, 13, 4],
  ![59, 96, 81, 33, 7, 48, 72, 60, 24, 15],
  ![73, 69, 90, 82, 44, 17, 58, 1, 35, 26],
  ![68, 74, 9, 91, 83, 55, 27, 12, 46, 30],
  ![37, 8, 75, 19, 92, 84, 66, 23, 50, 41],
  ![14, 25, 36, 40, 51, 62, 3, 77, 88, 99],
  ![21, 32, 43, 54, 65, 6, 10, 89, 97, 78],
  ![42, 53, 64, 5, 16, 20, 31, 98, 79, 87]]

def latin (f : D → D → ℕ) : Prop :=
  ∀ i j k, j ≠ k → f i j ≠ f i k ∧ f j i ≠ f k i

/-- comb.designs.false-euler.witness — both digit projections and coverage. -/
theorem parker : 10 % 4 = 2 ∧ latin (fun i j => (table i j).val / 10) ∧
    latin (fun i j => (table i j).val % 10) ∧
    ∀ n : Fin 100, ∃ i j, table i j = n := by
  unfold latin
  decide +kernel

end Arche.Lessons.Designs.FalseEuler
