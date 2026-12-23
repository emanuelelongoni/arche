import Arche.Lessons.LatticePolytopes.Reeve

open Set MeasureTheory

noncomputable section
namespace Arche.Lessons.LatticePolytopes.FalsePick
open Shared Leading Reeve

/-- The false claim: the numbers of lattice points in the interior and on the boundary determine
the volume of a lattice polytope of dimension `3` in space. -/
def Claim : Prop := ∃ f : ℕ → ℕ → ℝ, ∀ P : Set (Fin 3 → ℝ), IsLatticePolytope P → pdim P = 3 →
  volume.real P = f (pts (interior P)) (pts (frontier P))

/-- Step 1: for `h ≥ 1` there is no lattice point in the interior and there are four on the
boundary. -/
lemma numbers (h : ℕ) (hh : 1 ≤ h) : pts (interior (T h)) = 0 ∧ pts (frontier (T h)) = 4 := by
  have h0 := interior_empty h hh
  have s := pts_split (lattice h)
  rw [points_card, h0] at s
  exact ⟨h0, by omega⟩

/-- Step 1: the two tetrahedra have the same numbers and the volumes `1/6` and `1/3`. -/
theorem same_numbers :
    (IsLatticePolytope (T 1) ∧ pdim (T 1) = 3 ∧ pts (interior (T 1)) = 0 ∧
      pts (frontier (T 1)) = 4 ∧ volume.real (T 1) = 1 / 6) ∧
    (IsLatticePolytope (T 2) ∧ pdim (T 2) = 3 ∧ pts (interior (T 2)) = 0 ∧
      pts (frontier (T 2)) = 4 ∧ volume.real (T 2) = 1 / 3) := by
  refine ⟨⟨lattice 1, pdim_T 1 le_rfl, (numbers 1 le_rfl).1, (numbers 1 le_rfl).2, ?_⟩,
    ⟨lattice 2, pdim_T 2 (by norm_num), (numbers 2 (by norm_num)).1, (numbers 2 (by norm_num)).2,
      ?_⟩⟩
  · rw [(reeve 1 le_rfl).2.1]; norm_num
  · rw [(reeve 2 (by norm_num)).2.1]; norm_num

/-- geo.lattice-polytopes.false-pick.witness. -/
theorem claim_false : ¬ Claim := by
  rintro ⟨f, hf⟩
  obtain ⟨⟨l1, d1, i1, b1, v1⟩, l2, d2, i2, b2, v2⟩ := same_numbers
  have e1 := hf _ l1 d1
  have e2 := hf _ l2 d2
  rw [i1, b1, v1] at e1
  rw [i2, b2, v2, ← e1] at e2
  norm_num at e2

end Arche.Lessons.LatticePolytopes.FalsePick
