import Mathlib
namespace Arche.Lessons.Astra.AnaPiecesComputation1.Heights
open MeasureTheory Set Real Filter Topology
noncomputable section

open scoped RealInnerProductSpace

/- H is the trial space, L the space of loads and G the space of gradients.
   J and D are inclusion in L² and weak gradient. The mesh estimate and
   solvability are the cited inputs. R measures the Hessian of a solution. -/
theorem certificate {H L G : Type*} [AddCommGroup H] [Module ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (J : H →ₗ[ℝ] L) (D : H →ₗ[ℝ] G) (V : Submodule ℝ H)
    (U P : L → H) (R : H → ℝ) (B h σ : ℝ) (hh : 0 < h) (hs : 0 < σ)
    (weak : ∀ g v, ⟪D (U g), D v⟫ = ⟪g, J v⟫)
    (mem : ∀ g, P g ∈ V)
    (gal : ∀ g, ∀ v ∈ V, ⟪D (P g), D v⟫ = ⟪g, J v⟫)
    (mesh : ∀ g, ‖D (U g - P g)‖ ≤ 13*h/σ * R (U g))
    (regular : ∀ g, R (U g) ≤ B * ‖g‖) (f : L) :
    ‖J (U f - P f)‖ ≤ (13*B*h/σ)^2 * ‖f‖ := by
  let d := U f - P f
  let e := J d
  have dual (w : H) (hw : w ∈ V) : ‖e‖^2 = ⟪D (U e - w), D d⟫ := by
    have orth : ⟪D w, D d⟫ = 0 := by
      rw [real_inner_comm]
      unfold d
      rw [map_sub, inner_sub_left, weak, gal f w hw, sub_self]
    rw [map_sub, inner_sub_left, orth, sub_zero, weak]
    exact (real_inner_self_eq_norm_sq e).symm
  have bound (g : L) : ‖D (U g - P g)‖ ≤ 13*B*h/σ * ‖g‖ := by
    refine (mesh g).trans ?_
    exact (mul_le_mul_of_nonneg_left (regular g)
      (show 0 ≤ 13*h/σ by positivity)).trans (le_of_eq (by ring))
  change ‖e‖ ≤ _
  by_cases he : e = 0
  · rw [he, norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr he)
  calc
    _ = ⟪D (U e - P e), D d⟫ := by rw [← pow_two, dual _ (mem e)]
    _ ≤ ‖D (U e - P e)‖ * ‖D d‖ := real_inner_le_norm _ _
    _ ≤ (13*B*h/σ * ‖e‖) * (13*B*h/σ * ‖f‖) :=
      mul_le_mul (bound e) (bound f) (norm_nonneg _) ((norm_nonneg _).trans (bound e))
    _ = _ := by ring

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Heights
