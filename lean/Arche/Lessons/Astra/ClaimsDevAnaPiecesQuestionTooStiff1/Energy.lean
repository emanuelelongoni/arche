import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Moments
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Trials
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Energy
open Set
noncomputable section
open MeasureTheory Shared Trials
abbrev Field := ℝ × ℝ → ℝ
def ip (a b : Field) := ∫ z, a z * b z ∂μ
def load (u : Field) := ∫ z, u z ∂μ

/-- Tests needed from the zero-trace weak formulation. Integration by
parts against polynomial vector fields, then the equation tested on u
and all boundary-vanishing polynomials. -/
structure Weak (u x y : Field) : Prop where
  xx : Integrable (fun z => x z * x z) μ
  yy : Integrable (fun z => y z * y z) μ
  xp : ∀ a, Integrable (fun z => x z * ev a z) μ
  yp : ∀ a, Integrable (fun z => y z * ev a z) μ
  ibpx : ∀ a, ip x (ev a) = -ip u (ev (dx a))
  ibpy : ∀ a, ip y (ev a) = -ip u (ev (dy a))
  self : ip x x + ip y y = load u
  test : ∀ a, zeroTrace a → ip x (ev (dx a)) + ip y (ev (dy a)) = load (ev a)

lemma major {x : Field} (a : Poly) (k : ℝ) (xx : Integrable (fun z => x z*x z) μ)
    (xp : Integrable (fun z => x z*ev a z) μ) :
    2*k*ip x (ev a) ≤ ip x x + k^2*(dot a a : ℝ) := by
  rw [← Moments.integral]
  unfold ip
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add xx
    ((Moments.integrable a a).const_mul _)]
  apply integral_mono (xp.const_mul _) (xx.add ((Moments.integrable a a).const_mul _))
  intro z
  dsimp
  nlinarith [sq_nonneg (x z-k*ev a z)]

lemma commute (a : Poly) : dx (dy a) = dy (dx a) := by
  unfold dx dy
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨c,i,j⟩ _
  simp only [Function.comp_apply,Prod.mk.injEq,and_true]
  ring

lemma bounds {u x y : Field} (h : Weak u x y) :
    35142/1000000 ≤ load u ∧ load u < 35145/1000000 := by
  constructor
  · have l : (35142/1000000:ℝ) ≤
        2 * (dot p one : ℝ) - (dot (dx p) (dx p) : ℝ) - (dot (dy p) (dy p) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr lower
    have v : (dot p one : ℝ) = load (ev p) := by
      rw [← Moments.integral]; simp [load,one,ev]
    linarith only [l,v,h.self,h.test p boundary,major (dx p) 1 h.xx (h.xp _),
      major (dy p) 1 h.yy (h.yp _)]
  · have r : (dot (base ++ dy q) (base ++ dy q) : ℝ) + (dot (dx q) (dx q) : ℝ) <
        35145/1000000 := by simpa using (Rat.cast_lt (K := ℝ)).mpr upper
    have add : ip x (ev (base ++ dy q)) = ip x (ev base) + ip x (ev (dy q)) := by
      unfold ip
      rw [← integral_add (h.xp _) (h.xp _)]
      simp [ev,mul_add]
    have v : ip x (ev base) = load u := by
      rw [h.ibpx]; norm_num [base,dx,ip,ev,load,integral_neg]
    have curl : ip x (ev (dy q)) = ip y (ev (dx q)) := by rw [h.ibpx,h.ibpy,commute]
    linarith only [r,add,v,curl,h.self,major (base ++ dy q) 1 h.xx (h.xp _),
      major (dx q) (-1) h.yy (h.yp _)]
end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Energy
