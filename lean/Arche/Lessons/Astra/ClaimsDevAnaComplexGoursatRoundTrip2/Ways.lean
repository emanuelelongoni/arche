import Arche.Lessons.Next.CxPlane.LoopArea

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip2.Ways
open Complex Set Arche.Lessons.ComplexAnalysis.Primitive
open Arche.Lessons.Next.CxPlane.LoopArea
open scoped ComplexConjugate
noncomputable section

theorem ends (u : ℂ) (h : Pieces univ (fun z => 3*z^2) 0 (1+I) u) :
    u.re = -2 ∧ u.im = 2 := by
  have e := endpoints (F := fun z => z^3) (by fun_prop)
    (fun z _ => by simpa using! (hasDerivAt_id' z).pow 3) h
  rw [e]
  norm_num [pow_succ,Complex.mul_re,Complex.mul_im]

def square (f : ℂ → ℂ) :=
  seg f 0 2 + seg f 2 (2+2*I) + seg f (2+2*I) (2*I) + seg f (2*I) 0

lemma realpart : (fun z : ℂ => (z.re : ℂ)) =
    fun z : ℂ => 0 + 1/2*z + 1/2*conj z := by
  funext z
  rw [show (0:ℂ)+1/2*z+1/2*conj z = (z+conj z)/2 by ring, add_conj]
  push_cast
  ring

theorem around :
    square (fun z => 3*z+1) = 0 ∧ square (fun z => conj z) = 8*I ∧
    square (fun z => z.re) = 4*I := by
  rw [show (fun z : ℂ => 3*z+1) = fun z => 1+3*z by funext z; ring,realpart]
  unfold square
  simp only [seg_split,seg_affine,seg_conj,map_zero,map_add,map_ofNat, map_mul,conj_I]
  refine ⟨by ring, ?_, ?_⟩ <;> ring

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip2.Ways

