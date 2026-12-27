import Arche.Lessons.Fractals.Projections
import Arche.Lessons.Fractals.Triangle
import Arche.Lessons.Fractals.Cantor

open MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal NNReal
open Arche.Lessons.Fractals Projections SelfSimilar
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Shadow

theorem large :
    IsCompact Triangle.square ∧
    dimH Triangle.square = ENNReal.ofReal (Real.log 4 / Real.log 3) ∧
    1 < dimH Triangle.square ∧ p 0 '' Triangle.square = cantorSet ∧
    dimH (p 0 '' Triangle.square) = ENNReal.ofReal (Real.log 2 / Real.log 3) ∧
    dimH (p 0 '' Triangle.square) < 1 := by
  have image : p 0 '' Triangle.square = cantorSet := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [p] using hx 0
    · intro h
      exact ⟨WithLp.toLp 2 (fun _ => t),fun _ => h,by simp [p]⟩
  refine ⟨?_,Triangle.square_dim,?_,image,by rw [image]; exact Cantor.cantor.2.2,?_⟩
  · have cc : IsCompact (Set.pi (univ : Set (Fin 2)) (fun _ => cantorSet)) :=
      isCompact_univ_pi fun _ => Metric.isCompact_of_isClosed_isBounded isClosed_cantorSet
        (isCompact_Icc.isBounded.subset cantorSet_subset_unitInterval)
    convert cc.image (show Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) from
      PiLp.continuous_toLp 2 _) using 1
    ext x
    simp [Triangle.square, Set.mem_pi, Set.mem_image]
    exact ⟨fun h => ⟨x.ofLp,h,rfl⟩,by rintro ⟨y,h,rfl⟩; exact h⟩
  · rw [Triangle.square_dim, ENNReal.one_lt_ofReal, lt_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [image,Cantor.cantor.2.2, ENNReal.ofReal_lt_one, div_lt_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Shadow
