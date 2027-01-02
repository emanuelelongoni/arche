import Arche.Drills.Items.SameForm

set_option autoImplicit false

namespace Arche.Developments.SameForm.Claim3

open Matrix
open Arche.Pivots (Leads Reduced)
open Arche.Lessons.Linear.PivotPositions (rowSpace)
open Arche.Drills.Items.SameForm (Road road_iff_rowSpace)

/-!
Certificate for the claim `m3` of `dev.lin.pivot.unique.same-form`, stated in the section
"One matrix for the whole road".

`Road A B` says that a finite sequence of row operations turns `A` into `B`, and `Reduced A` that `A` is a
reduced matrix.
-/

/-- A matrix with one row that is not zero has rank 1. -/
lemma rank_one_row {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin 1) (Fin n) K) (h : A 0 ≠ 0) :
    A.rank = 1 := by
  rw [← Matrix.finrank_span_range_row, Set.range_unique]
  exact finrank_span_singleton h

/-- The claim `m3`. -/
theorem certificate :
    -- the three matrices with rational entries
    (let A : Matrix (Fin 2) (Fin 3) ℚ := !![1, 2, 3; 2, 4, 7]
      let B : Matrix (Fin 2) (Fin 3) ℚ := !![1, 2, 0; 1, 2, 5]
      let C : Matrix (Fin 2) (Fin 3) ℚ := !![1, 2, 3; 2, 5, 7]
      Road A B ∧ ¬ Road A C ∧ ¬ Road B C) ∧
    -- `(1 0)` and `(0 1)` over every field
    (∀ (K : Type*) [Field K],
      let E : Matrix (Fin 1) (Fin 2) K := !![1, 0]
      let F : Matrix (Fin 1) (Fin 2) K := !![0, 1]
      E.rank = 1 ∧ F.rank = 1 ∧ Reduced E ∧ Reduced F ∧ ¬ Road E F ∧ ¬ Road F E) := by
  refine ⟨?_, fun K _ => ?_⟩
  · intro A B C
    have ab : Road A B := by
      rw [road_iff_rowSpace]
      ext v
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨![(2 * c 0 + 3 * c 1) / 5, (3 * c 0 + 7 * c 1) / 5], fun b => ?_⟩
        rw [hc]
        fin_cases b <;> simp [A, B, Fin.sum_univ_two] <;> ring
      · rintro ⟨c, hc⟩
        refine ⟨![7 * c 0 - 3 * c 1, -3 * c 0 + 2 * c 1], fun b => ?_⟩
        rw [hc]
        fin_cases b <;> simp [A, B, Fin.sum_univ_two] <;> ring
    have ac : ¬ Road A C := by
      rw [road_iff_rowSpace]
      intro h
      have mem : C 1 ∈ rowSpace C := ⟨![0, 1], fun b => by simp [Fin.sum_univ_two]⟩
      rw [← h] at mem
      obtain ⟨c, hc⟩ := mem
      have h0 := hc 0
      have h1 := hc 1
      simp [A, C, Fin.sum_univ_two] at h0 h1
      linarith
    exact ⟨ab, ac, fun bc => ac (Relation.ReflTransGen.trans ab bc)⟩
  · intro E F
    have ef : ¬ Road E F := by
      rw [road_iff_rowSpace]
      intro h
      have mem : F 0 ∈ rowSpace F := ⟨1, fun b => by simp⟩
      rw [← h] at mem
      obtain ⟨c, hc⟩ := mem
      simpa [E, F] using hc 1
    refine ⟨rank_one_row E fun h => ?_, rank_one_row F fun h => ?_,
      fun i => .inr ⟨0, ?_⟩, fun i => .inr ⟨1, ?_⟩, ef, fun fe => ef fe.symm⟩
    · simpa [E] using congrFun h 0
    · simpa [F] using congrFun h 1
    · fin_cases i
      simp [Leads, E]
    · fin_cases i
      simp [Leads, F]

end Arche.Developments.SameForm.Claim3
