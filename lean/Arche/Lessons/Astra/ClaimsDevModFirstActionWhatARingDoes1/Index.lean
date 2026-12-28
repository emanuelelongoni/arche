import Arche.Lessons.Astra.ClaimsDevModFirstActionWhatARingDoes1.MatrixPart
import Arche.Lessons.First.W6Modules.Plane
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace Arche.Lessons.Astra.ClaimsDevModFirstActionWhatARingDoes1.Index
open Arche.Lessons.First.W6Modules.Action Arche.Lessons.First.W6Modules.Numbers
  Arche.Lessons.First.W6Modules.Plane Matrix

def generated {R : Type} [Ring R] (m : Module R Col) (v : Col) : AddSubgroup Col :=
  letI := m
  (Submodule.span R {v}).toAddSubgroup

lemma mem_generated {R : Type} [Ring R] (m : Module R Col) (v w : Col) :
    w ∈ generated m v ↔ ∃ r : R, act m r v = w := by
  let _ := m
  exact Submodule.mem_span_singleton

lemma index_image (M : Mat) (h : M.det ≠ 0) :
    (LinearMap.range M.mulVecLin).toAddSubgroup.index = M.det.natAbs := by
  let e := LinearEquiv.ofInjective M.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero h)
  have d := Submodule.natAbs_det_equiv (LinearMap.range M.mulVecLin) e
  change M.mulVecLin.det.natAbs = _ at d
  rw [Matrix.det_mulVecLin] at d
  exact d.symm

lemma gauss_range (x y : ℤ) :
    generated gauss ![x,y] =
    (LinearMap.range (!![x,-y;y,x] : Mat).mulVecLin).toAddSubgroup := by
  have act_eq (z : GaussianInt) :
      act gauss z ![x,y] = (!![x,-y;y,x] : Mat).mulVecLin ![z.re,z.im] := by
    rw [act_gaussCol]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  ext w
  rw [mem_generated]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(act_eq z).symm⟩
  · rintro ⟨v,rfl⟩
    refine ⟨⟨v 0,v 1⟩,?_⟩
    rw [act_eq]
    exact congrArg _ (col_eta v)

lemma pairs_range (x y : ℤ) :
    generated pairs ![x,y] =
    (LinearMap.range (!![x,0;0,y] : Mat).mulVecLin).toAddSubgroup := by
  have act_eq (z : ℤ × ℤ) :
      act pairs z ![x,y] = (!![x,0;0,y] : Mat).mulVecLin ![z.1,z.2] := by
    rw [act_pairs]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  ext w
  rw [mem_generated]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(act_eq z).symm⟩
  · rintro ⟨v,rfl⟩
    refine ⟨(v 0,v 1),?_⟩
    rw [act_eq]
    exact congrArg _ (col_eta v)

/-- The two indices and the full matrix orbit, described coordinatewise. -/
theorem certificate (x y : ℤ) (h : (x,y) ≠ (0,0)) :
    ((generated gauss ![x,y]).index : ℤ) = x^2 + y^2 ∧
    (x ≠ 0 → y ≠ 0 → (generated pairs ![x,y]).index = (x*y).natAbs) ∧
    (∀ v : Col, v ∈ generated (columns ℤ) ![x,y] ↔
      (Int.gcd x y : ℤ) ∣ v 0 ∧ (Int.gcd x y : ℤ) ∣ v 1) := by
  refine ⟨?_, ?_, fun v => (mem_generated _ _ _).trans (MatrixPart.matrixPart x y v)⟩
  · have pos : 0 < x^2 + y^2 := by
      by_cases hx : x = 0
      · have hy : y ≠ 0 := by intro hy; exact h (Prod.ext hx hy)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    have d : (!![x,-y;y,x] : Mat).det = x^2 + y^2 := by
      simp [Matrix.det_fin_two, pow_two]
    rw [gauss_range, index_image _ (by rw [d]; exact pos.ne'), d, Int.natCast_natAbs,
      abs_of_pos pos]
  · intro hx hy
    have d : (!![x,0;0,y] : Mat).det = x*y := by simp [Matrix.det_fin_two]
    rw [pairs_range, index_image _ (by rw [d]; exact mul_ne_zero hx hy), d]

example : ((generated gauss ![2,-4]).index : ℤ) = 20 ∧
    (generated pairs ![2,-4]).index = 8 := by
  have t := certificate 2 (-4) (by decide)
  exact ⟨t.1.trans (by decide), t.2.1 (by decide) (by decide)⟩

end Arche.Lessons.Astra.ClaimsDevModFirstActionWhatARingDoes1.Index
