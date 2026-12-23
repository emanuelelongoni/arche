import Mathlib
import Arche.Lessons.Designs.Parameters
import Arche.Lessons.Designs.Design

namespace Arche.Lessons.Designs.Fisher
open Finset Arche.Lessons.Designs.Design
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq X] {t k l : ℕ}
open Arche.Lessons.Designs.Parameters

open Matrix
open scoped Matrix
variable (D : Family X J 2 k l)

def incidence (R : Type) [Field R] : Matrix X J R :=
  Matrix.of fun x j => if x ∈ D.block j then 1 else 0

lemma gram (R : Type) [Field R] :
    incidence D R * (incidence D R)ᵀ =
    ((rep X k l : R) - l) • (1 : Matrix X X R) + Matrix.of (fun _ _ => (l : R)) := by
  ext x y
  have e : (incidence D R * (incidence D R)ᵀ) x y =
      (through D.block {x,y} : R) := by
    rw [Matrix.mul_apply, through, ← sum_boole]
    apply sum_congr rfl
    intro j _
    by_cases a : x ∈ D.block j <;> by_cases b : y ∈ D.block j <;>
      simp [incidence,insert_subset_iff,a,b]
  rw [e]
  by_cases h : x = y
  · subst y
    simp [point D]
  · have c : through D.block {x,y} = l := D.cover _ (by simp [h])
    simp [c,h]

include D in
lemma strict : l < rep X k l := by
  have h := (relations D).2
  have hk := D.middle
  have hv := D.upper
  have hl := D.positive
  have g : l * (k-1) < rep X k l * (k-1) := by
    rw [h]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hl
  exact lt_of_mul_lt_mul_right g (Nat.zero_le _)

lemma quadratic (z : X → ℝ) :
    z ⬝ᵥ ((incidence D ℝ * (incidence D ℝ)ᵀ) *ᵥ z) =
    ((rep X k l : ℝ)-l) * (∑ x, z x ^ 2) + l * (∑ x, z x)^2 := by
  rw [gram, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul]
  simp only [dotProduct, mulVec, of_apply, smul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, sq]
  ring

/-- comb.designs.fisher.proof, by the real incidence Gram form and rank. -/
theorem fisher (D : Family X J 2 k l) : Fintype.card X ≤ Fintype.card J := by
  let N := incidence D ℝ
  have pos : (N * Nᵀ).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz => ?_⟩
    · simp [Matrix.IsHermitian]
    · change 0 < star z ⬝ᵥ ((incidence D ℝ * (incidence D ℝ)ᵀ) *ᵥ z)
      rw [star_trivial, quadratic]
      have h : (l : ℝ) < rep X k l := by exact_mod_cast strict D
      obtain ⟨x,hx⟩ := Function.ne_iff.mp hz
      have s : 0 < ∑ i, z i ^ 2 := sum_pos' (fun _ _ => sq_nonneg _)
        ⟨x,mem_univ _,sq_pos_of_ne_zero hx⟩
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) s) (by positivity)
  have full := Matrix.rank_of_isUnit _ pos.isUnit
  rw [← full]
  exact (Matrix.rank_mul_le_left N Nᵀ).trans N.rank_le_card_width

end Arche.Lessons.Designs.Fisher
