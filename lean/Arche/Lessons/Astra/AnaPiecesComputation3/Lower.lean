import Arche.Lessons.Astra.AnaPiecesComputation3.Shared
namespace Arche.Lessons.Astra.AnaPiecesComputation3.Lower
open Shared
noncomputable section

private def z (x : ℝ) := 2*x-1

private theorem dz (t : ℝ) : HasDerivAt z 2 t := by
  unfold z; simpa using (((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1)

private theorem moments (a b c d e : ℝ) (f : ℝ → ℝ)
    (h : ∀ t, f t = a+b*z t^2+c*z t^4+d*z t^6+e*z t^8) :
    (∫ t in (0:ℝ)..1, f t) = a+b/3+c/5+d/7+e/9 := by
  let g (t : ℝ) := a*t+b*z t^3/6+c*z t^5/10+d*z t^7/14+e*z t^9/18
  have hg (t : ℝ) : HasDerivAt g (f t) t := by
    rw [h]
    convert (((((hasDerivAt_id' t).const_mul a).add
      ((((dz t).pow 3).const_mul b).div_const 6)).add
      ((((dz t).pow 5).const_mul c).div_const 10)).add
      ((((dz t).pow 7).const_mul d).div_const 14)).add
      ((((dz t).pow 9).const_mul e).div_const 18) using 1
    ring
  have hf : Continuous f := by rw [funext h]; unfold z; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    (hf.intervalIntegrable _ _)]
  unfold g z
  ring

private def V (x y : ℝ) := (1-x^2)*(1-y^2)*(2590+525*(x^2+y^2))/35456
private def G (x y : ℝ) := -35*x*(1-y^2)*(59+30*x^2+15*y^2)/8864

private theorem partialX (x y : ℝ) :
    HasDerivAt (fun t => V (z t) y) (G (z x) y) x := by
  convert! ((((((dz x).pow 2).const_sub 1).mul_const (1-y^2)).mul
    (((((dz x).pow 2).add_const (y^2)).const_mul 525).const_add 2590)).div_const 35456) using 1
  unfold G
  simp only [Pi.pow_apply]
  ring

private theorem volume (x : ℝ) :
    (∫ y in (0:ℝ)..1, V x (z y)) = 35*(1-x^2)*(15*x^2+77)/53184 := by
  rw [moments (35*(1-x^2)*(15*x^2+74)/35456) (35*(x^2-1)*(15*x^2+59)/35456)
    (525*(x^2-1)/35456) 0 0 (fun y => V x (z y)) (by intro t; unfold V; ring)]
  ring

private theorem energy (x : ℝ) :
    (∫ y in (0:ℝ)..1, (G x (z y))^2 + (G (z y) x)^2) =
      35*(7875*x^8+115500*x^6+261290*x^4-128804*x^2+209675)/235711488 := by
  rw [moments (1225*x^2*(30*x^2+59)^2/78570496)
    (1225*(225*x^8-480*x^6-6014*x^4-10384*x^2+3481)/78570496)
    (1225*(900*x^6+1740*x^4-3007*x^2+1770)/39285248)
    (18375*(30*x^4-8*x^2+15)/19642624) (275625*x^2/78570496)
    (fun y => (G x (z y))^2 + (G (z y) x)^2) (by intro t; unfold G; ring)]
  ring

private theorem admissible :
    Trial (fun x y => V (z x) (z y)) (fun x y => G (z x) (z y))
      (fun x y => G (z y) (z x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    simp only [V, z]
    fun_prop
  · apply Continuous.continuousOn
    simp only [G, z]
    fun_prop
  · apply Continuous.continuousOn
    simp only [G, z]
    fun_prop
  · exact fun x _ y _ => (partialX x (z y)).hasDerivWithinAt
  · intro x _ y _
    have hs : (fun t => V (z x) (z t)) = fun t => V (z t) (z x) := by
      funext t; unfold V; ring
    change HasDerivWithinAt (fun t => V (z x) (z t)) _ _ _
    rw [hs]
    exact (partialX y (z x)).hasDerivWithinAt
  · intro t _
    norm_num [V, z]

theorem bound : ∃ v dx dy : F, Trial v dx dy ∧
    0.03505 < 2 * avg v - avg (fun x y => (dx x y)^2 + (dy x y)^2) := by
  refine ⟨_, _, _, admissible, ?_⟩
  have hv : avg (fun x y => V (z x) (z y)) = 175/4986 := by
    unfold avg
    simp_rw [volume]
    refine (moments (2695/53184) (-1085/26592) (-175/17728) 0 0 _ ?_).trans ?_
    · intro t; ring
    · norm_num
  have he : avg (fun x y => (G (z x) (z y))^2 + (G (z y) (z x))^2) = 175/4986 := by
    unfold avg
    simp_rw [energy]
    refine (moments (7338625/235711488) (-1127035/58927872) (4572575/117855744)
      (336875/19642624) (91875/78570496) _ ?_).trans ?_
    · intro t; ring
    · norm_num
  rw [hv, he]
  norm_num

end
end Arche.Lessons.Astra.AnaPiecesComputation3.Lower
