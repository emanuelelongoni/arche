import Mathlib

namespace Arche.Lessons.Astra.LevelsAboveTreatises.GroupsVectors
open Equiv Matrix
noncomputable section

abbrev G := Perm (Fin 4)
abbrev Space := Fin 3 → ℝ

/-- Coordinates of a regular tetrahedron centred at zero. -/
def corner : Fin 4 → Fin 3 → ℤ :=
  ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

/-- Column j is the image of the midpoint of the edge from 0 to j+1. -/
def M (g : G) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => (corner (g 0) i + corner (g j.succ) i) / 2

def vertex (i : Fin 4) : Space := (Int.castRingHom ℝ) ∘ corner i
def motion (g : G) : Matrix (Fin 3) (Fin 3) ℝ := (M g).map (Int.castRingHom ℝ)

set_option maxRecDepth 100000 in
theorem tetrahedron :
    (∑ i, corner i) = 0 ∧
    (∀ i j, i ≠ j → (∑ k, (corner i k - corner j k)^2) = 8) ∧
    (∀ g : G, ∀ i, M g *ᵥ corner i = corner (g i)) ∧
    (∀ g : G, (M g)ᵀ * M g = 1) := by
  decide +kernel

theorem action (g : G) (i : Fin 4) : motion g *ᵥ vertex i = vertex (g i) := by
  funext k
  unfold motion vertex
  rw [← RingHom.map_mulVec, tetrahedron.2.2.1]
  rfl

def count (a : ℤ) := (Finset.univ.filter (fun g : G => (M g).trace = a)).card

set_option maxRecDepth 100000 in
theorem traces :
    (∀ g : G, (M g).trace = ((Finset.univ.filter fun i => g i = i).card : ℤ) - 1) ∧
    count 3 = 1 ∧ count 1 = 6 ∧ count 0 = 8 ∧ count (-1) = 9 ∧
    (∑ g : G, (M g).trace ^ 2) = 24 := by
  decide +kernel

theorem realTrace (g : G) : (motion g).trace = ((M g).trace : ℝ) := by
  simp [motion, Matrix.trace]

/- Two motions can isolate any coordinate and send it to any other axis. -/
set_option maxRecDepth 100000 in
private theorem isolate : ∀ i j : Fin 3, ∃ g h : G, M g + M h = Matrix.single i j 2 := by
  intro i j
  let d := swap 0 i.succ * swap (i + 1).succ (i + 2).succ
  let g := swap i.succ j.succ
  refine ⟨g, d*g, ?_⟩
  unfold g d
  revert i j
  decide +kernel

theorem irreducible (W : Submodule ℝ Space)
    (h : ∀ g : G, ∀ x ∈ W, motion g *ᵥ x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hw : W = ⊥
  · exact Or.inl hw
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h0
    exact hn (funext h0)
  right
  apply eq_top_iff.mpr
  intro y _
  have each (i : Fin 3) : Function.update (0 : Space) i (y i) ∈ W := by
    obtain ⟨g, k, hk⟩ := isolate i j
    have e : motion g + motion k = Matrix.single i j 2 := by
      ext r s
      have hh := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A r s) hk
      simp only [Matrix.add_apply, Matrix.single_apply] at hh
      simp only [motion, Matrix.add_apply, Matrix.map_apply, Int.coe_castRingHom,
        Matrix.single_apply, ← Int.cast_add, hh]
      split <;> simp
    have hm := W.add_mem (h g x hx) (h k x hx)
    rw [← add_mulVec, e, single_mulVec] at hm
    convert W.smul_mem (y i / (2 * x j)) hm using 1
    ext r
    by_cases hr : r = i
    · subst r
      simp [hj]
    · simp [hr]
  have sum := W.sum_mem (t := Finset.univ) (fun i _ => each i)
  convert sum using 1
  ext i
  simp [Finset.sum_apply, Function.update_apply]

theorem noLineOrPlane (W : Submodule ℝ Space)
    (dim : Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2) :
    ¬∀ g : G, ∀ x ∈ W, motion g *ᵥ x ∈ W := by
  intro h
  rcases irreducible W h with rfl | rfl <;> simp [Space] at dim

end
end Arche.Lessons.Astra.LevelsAboveTreatises.GroupsVectors
