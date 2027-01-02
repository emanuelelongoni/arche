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

def Independent (f : ℂ → ℂ) : Prop :=
  ∀ u v, Pieces univ f 0 (1+I) u → Pieces univ f 0 (1+I) v → u = v

lemma primitive {f F : ℂ → ℂ} (hc : Continuous f) (hd : ∀ z, HasDerivAt F (f z) z) :
    Independent f := by
  intro u v hu hv
  exact (endpoints hc.continuousOn (fun z _ => hd z) hu).trans
    (endpoints hc.continuousOn (fun z _ => hd z) hv).symm

lemma straight (f : ℂ → ℂ) (a b : ℂ) : Pieces univ f a b (seg f a b) := by
  let g (t : ℝ) := AffineMap.lineMap a b t
  have hd (t : ℝ) : HasDerivAt g (b-a) t := by
    convert (((hasDerivAt_id' (t:ℂ)).mul_const (b-a)).add_const a).comp_ofReal using 1
    · funext r
      simp only [g,AffineMap.lineMap_apply_module,real_smul]
      push_cast
      ring
    · simp
  have h := Pieces.arc (D := univ) (f := f) g (fun _ => b-a) 0 1 (fun _ _ => mem_univ _)
    (fun t _ => hd t) continuousOn_const
  simpa [g,seg,intervalIntegral.integral_const_mul,mul_comm (b-a)] using h

lemma compare {f : ℂ → ℂ} (h : Independent f) :
    seg f 0 (1+I) = seg f 0 1 + seg f 1 (1+I) :=
  h _ _ (straight _ _ _) (.join (straight _ _ _) (straight _ _ _))

lemma squared (a b : ℂ) :
    seg (fun z => (‖z‖ : ℂ)^2) a b =
    (a*conj a + (a*conj (b-a)+(b-a)*conj a)/2 + (b-a)*conj (b-a)/3)*(b-a) := by
  let B := a*conj (b-a)+(b-a)*conj a
  let C := (b-a)*conj (b-a)
  let F (z : ℂ) := a*conj a*z + B/2*z^2 + C/3*z^3
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => F r)
      ((‖(AffineMap.lineMap a b t : ℂ)‖ : ℂ)^2) t := by
    have d := hasDerivAt_id' (t:ℂ)
    convert (((d.const_mul (a*conj a)).add ((d.pow 2).const_mul (B/2))).add
      ((d.pow 3).const_mul (C/3))).comp_ofReal using 1
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [AffineMap.lineMap_apply_module,real_smul,map_add,map_mul,map_sub,conj_ofReal,B,C]
    push_cast
    ring
  unfold seg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by
      simp only [AffineMap.lineMap_apply_module,real_smul]; fun_prop) _ _)]
  simp [F,B,C]

theorem choices :
    Independent (fun z => z^3) ∧ ¬Independent (fun z => conj z) ∧
    Independent Complex.exp ∧ ¬Independent (fun z => z.re) ∧
    ¬Independent (fun z => (‖z‖ : ℂ)^2) := by
  refine ⟨primitive (F := fun z => z^4/4) (by fun_prop) ?_,?_,
    primitive Complex.continuous_exp Complex.hasDerivAt_exp,?_,?_⟩
  · intro z
    convert ((hasDerivAt_id' z).pow 4).div_const 4 using 1
    norm_num
  · intro h
    have e := congrArg Complex.im (compare h)
    norm_num [seg_conj,Complex.mul_im,Complex.mul_re] at e
  · rw [realpart]
    intro h
    have e := congrArg Complex.im (compare h)
    simp only [seg_split,seg_affine,seg_conj] at e
    norm_num [Complex.mul_im,Complex.mul_re,pow_two] at e
  · intro h
    have e := congrArg Complex.im (compare h)
    simp only [squared] at e
    norm_num [Complex.mul_im,Complex.mul_re,Complex.div_im,Complex.div_re] at e

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip2.Ways

