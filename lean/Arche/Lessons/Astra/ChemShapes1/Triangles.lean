import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ChemShapes1.Triangles
open scoped RealInnerProductSpace
abbrev V := EuclideanSpace ℝ (Fin 3)

lemma polar (x y z w : V) :
    2 * ⟪x-y,z-w⟫ = dist x w ^ 2 + dist y z ^ 2 - dist x z ^ 2 - dist y w ^ 2 := by
  simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right]
  ring

lemma impossible (a b : Fin 3 → V) (d c : ℝ) (hd : 0 < d)
    (ha : ∀ i j, i ≠ j → dist (a i) (a j) = d)
    (hb : ∀ i j, i ≠ j → dist (b i) (b j) = d)
    (hc : ∀ i j, dist (a i) (b j) = c) : False := by
  let v : Fin 4 → V := ![a 1-a 0,a 2-a 0,b 1-b 0,b 2-b 0]
  have hba (i j) : dist (b i) (a j) = c := by rw [dist_comm,hc]
  have gram (i j : Fin 4) : 2 * ⟪v i,v j⟫ =
      (if i = j then 2 else if i.val / 2 = j.val / 2 then 1 else 0) * d^2 := by
    fin_cases i <;> fin_cases j <;>
      dsimp [v] <;> rw [polar] <;> norm_num [ha, hb, hc, hba] <;> ring
  have li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g h i
    have eq (j : Fin 4) : (∑ k, g k * (2 * ⟪v k,v j⟫)) = 0 := by
      have hz := congrArg (fun x : V => 2 * ⟪x,v j⟫) h
      simp only [sum_inner, real_inner_smul_left, inner_zero_left, mul_zero, Finset.mul_sum] at hz
      convert hz using 1
      apply Finset.sum_congr rfl
      intros
      ring
    simp_rw [gram, Fin.sum_univ_four] at eq
    have e := eq 0
    have f := eq 1
    have u := eq 2
    have w := eq 3
    norm_num at e f u w
    apply (mul_eq_zero.mp (show g i * d^2 = 0 from by fin_cases i <;> change g _ * d^2 = 0 <;> linarith! only [e,f,u,w])).resolve_right
    positivity
  have := li.fintype_card_le_finrank
  simp [V] at this
end Arche.Lessons.Astra.ChemShapes1.Triangles
