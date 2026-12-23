import Mathlib
import Arche.Lessons.Loops.Brouwer
noncomputable section
namespace Arche.Lessons.Loops.Perron
open Brouwer ThreeColours Degree Matrix Finset

/-- top.loops.perron.proof -/
theorem positiveEigenpair (A : Matrix C3 C3 ℝ) (ha : ∀ i j, 0 < A i j) :
    ∃ (r : ℝ) (x : C3 → ℝ), 0 < r ∧ (∀ i, 0 < x i) ∧ A *ᵥ x = r • x := by
  let y := fun x : T => A *ᵥ x.val
  have pos (x : T) (i : C3) : 0 < y x i := by
    obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne x.property.2 one_ne_zero)
    exact sum_pos' (fun k _ => mul_nonneg (ha i k).le (x.property.1 k))
      ⟨j,hj,mul_pos (ha i j) (lt_of_le_of_ne (x.property.1 j) (Ne.symm hj'))⟩
  let s := fun x : T => ∑ i, y x i
  have sp (x) : 0 < s x := sum_pos (fun i _ => pos x i) univ_nonempty
  have cy (i) : Continuous (fun x => y x i) := by
    simp only [y,mulVec,dotProduct]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      ((continuous_apply j).comp continuous_subtypeVal)
  have cs : Continuous s := by unfold s; fun_prop
  let f : C(T,T) := ⟨fun x => ⟨fun i => y x i / s x,
    fun i => (div_pos (pos x i) (sp x)).le,by rw [← sum_div]; exact div_self (sp x).ne'⟩,
    Continuous.subtype_mk (continuous_pi fun i => (cy i).div cs (fun x => (sp x).ne')) _⟩
  obtain ⟨z,hz⟩ := coloured ⟨fun z => radial.symm (f (radial z)),by fun_prop⟩
  let x := radial z
  have fix : f x = x := radial.symm.injective (hz.trans (radial.symm_apply_apply z).symm)
  have entry (i) : y x i / s x = x.val i := congrArg (fun t : T => t.val i) fix
  refine ⟨s x,x.val,sp x,fun i => (entry i) ▸ div_pos (pos x i) (sp x),?_⟩
  funext i
  exact ((div_eq_iff (sp x).ne').mp (entry i)).trans (mul_comm _ _)
end Arche.Lessons.Loops.Perron

