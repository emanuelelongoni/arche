import Arche.Lessons.Forms.Inertia

namespace Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus2.Plane
open Module Arche.Lessons.Forms.Inertia
noncomputable section

abbrev V := Fin 3 → ℝ

def q (x : V) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - (x 0 + x 1 + x 2) ^ 2

def sumMap : V →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + x 2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

lemma plane_dim : finrank ℝ sumMap.ker = 2 := by
  have surj : Function.Surjective sumMap := fun t => ⟨![t,0,0], by simp [sumMap]⟩
  have dim := sumMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_self,
    finrank_pi, Fintype.card_fin] at dim
  omega

lemma plane_positive (x : V) (hx : x ∈ sumMap.ker) (ne : x ≠ 0) : 0 < q x := by
  change x 0 + x 1 + x 2 = 0 at hx
  rw [q,hx]
  by_contra! h
  apply ne
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

lemma witness : q ![1,1,1] = -6 := by norm_num [q]

theorem without_squares (a : Basis (Fin 3) ℝ V) (d : Fin 3 → ℝ)
    (h : ∀ x, q x = ∑ i, d i * (a.repr x i)^2) :
    (pos d).card = 2 ∧ (negs d).card = 1 := by
  have p : 2 ≤ (pos d).card := (positive a q d h).2 ⟨sumMap.ker, plane_dim, plane_positive⟩
  have m : 0 < (negs d).card := by
    apply Finset.card_pos.mpr
    by_contra hempty
    have hn : 0 ≤ q ![1,1,1] := by
      rw [h]
      refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ (sq_nonneg _)
      exact le_of_not_gt fun hn => hempty ⟨i, Finset.mem_filter.mpr ⟨hi,hn⟩⟩
    rw [witness] at hn
    norm_num at hn
  have := total d
  omega

end
end Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus2.Plane
