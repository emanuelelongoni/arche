import Arche.Lessons.ComplexAnalysis.Primitive
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Shared
open Arche.Lessons.ComplexAnalysis.Primitive Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section

def area (x y z : ℂ) : ℝ := ((y.re-x.re)*(z.im-x.im)-(y.im-x.im)*(z.re-x.re))/2

lemma edge (x y : ℂ) : seg conj x y = (y-x)*(conj x + conj y)/2 := by
  let g := fun t : ℝ => conj (AffineMap.lineMap x y t)
  have h : Continuous g := by unfold g; fun_prop
  have k := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) g 1
  simp only [sub_self,sub_zero] at k
  have s := intervalIntegral.integral_add (μ := volume)
    (h.intervalIntegrable 0 1) ((h.comp (continuous_const.sub continuous_id')).intervalIntegrable 0 1
      : IntervalIntegrable (fun t => g (1-t)) volume 0 1)
  have eq : (fun t : ℝ => g t + g (1-t)) = fun _ => conj x + conj y := by
    funext t
    simp [g, AffineMap.lineMap_apply_module,real_smul]
    ring
  change (∫ t in (0:ℝ)..1, g t + g (1-t)) = (∫ t in (0:ℝ)..1, g t) + (∫ t in (0:ℝ)..1, g (1-t)) at s
  rw [eq, k, intervalIntegral.integral_const, sub_zero, one_smul] at s
  change (∫ t in (0:ℝ)..1, g t) * (y-x) = _
  rw [s]
  ring

lemma triangle (x y z : ℂ) :
    seg conj x y + seg conj y z + seg conj z x = 2 * I * (area x y z : ℂ) := by
  rw [edge,edge,edge]
  apply Complex.ext <;> simp [area] <;> ring

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Shared
