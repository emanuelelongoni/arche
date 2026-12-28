import Arche.Lessons.Astra.AnaPiecesComputation3.Tent
import Arche.Lessons.Astra.AnaPiecesComputation3.Lower
import Arche.Lessons.Astra.AnaPiecesComputation3.Upper
import Arche.Lessons.Astra.AnaPiecesComputation3.Weak

namespace Arche.Lessons.Astra.AnaPiecesComputation3.Membrane
open Shared Weak
noncomputable section

def q (t : ℝ) := -(t-1/2)/2

lemma simple : Flux (fun x _ => q x) (fun _ y => q y) ∧
    avg (fun x y => q x ^ 2 + q y ^ 2) = 1/24 := by
  have h (x : ℝ) : HasDerivAt q (-1/2) x :=
    (((hasDerivAt_id' x).sub_const (1/2)).neg).div_const 2
  have cont : Continuous q := by unfold q; fun_prop
  constructor
  · refine ⟨?_,?_,fun _ _ => -1/2,fun _ _ => -1/2,?_,?_,
      fun x _ _ _ => (h x).hasDerivWithinAt,fun _ _ y _ => (h y).hasDerivWithinAt,?_⟩
    all_goals first | (solve | intro x _ y _; norm_num) | (unfold OnSq Function.uncurry; fun_prop)
  have moment : (∫ t in (0:ℝ)..1, q t ^ 2) = 1/48 := by
    have d (t : ℝ) : HasDerivAt (fun s : ℝ => (s-1/2)^3/12) (q t ^ 2) t := by
      convert ((((hasDerivAt_id' t).sub_const (1/2)).pow 3).div_const 12) using 1
      unfold q
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      ((show Continuous (fun t => q t ^ 2) from cont.pow 2).intervalIntegrable _ _)]
    norm_num
  have line (x : ℝ) : (∫ y in (0:ℝ)..1, q x ^ 2 + q y ^ 2) = q x ^ 2 + 1/48 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const ((show Continuous (fun t => q t ^ 2) from cont.pow 2).intervalIntegrable _ _),
      moment, intervalIntegral.integral_const]
    simp
  unfold avg
  simp_rw [line]
  rw [intervalIntegral.integral_add ((show Continuous (fun t => q t ^ 2) from cont.pow 2).intervalIntegrable _ _) intervalIntegrable_const,
    moment, intervalIntegral.integral_const]
  norm_num

theorem certificate : Tent.Claims ∧ (type_of% simple) ∧
    ∀ u gx gy : F, Solution u gx gy →
      Tent.vol (Tent.approx (1/12)) ≤ vol u ∧
      (∀ a b : F, Flux a b → vol u ≤ avg (fun x y => (a x y)^2 + (b x y)^2)) ∧
      vol u ≤ 1/24 ∧ |vol u - 0.0351| < 0.00005 := by
  refine ⟨Tent.certificate, simple, ?_⟩
  intro u gx gy h
  obtain ⟨v,dx,dy,hv,hlo⟩ := Lower.bound
  obtain ⟨a,b,hf,hhi⟩ := Upper.bound
  have lo := hlo.trans_le (below h hv)
  have hi := (above h hf).trans_lt hhi
  refine ⟨?_, fun _ _ => above h, (above h simple.1).trans_eq simple.2, ?_⟩
  · rw [Tent.certificate.2.2.2.2.2.2.2]
    linarith
  · exact abs_lt.mpr ⟨by linarith,by linarith⟩

end
end Arche.Lessons.Astra.AnaPiecesComputation3.Membrane
