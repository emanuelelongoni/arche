import Arche.Lessons.Astra.AnaEndsTwoEnds2.OneEnd

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Sturm
open Shared OneEnd Set MeasureTheory Filter
open scoped ComplexConjugate Topology
noncomputable section

def Eigen (P : Coeff) (q w : ℝ → ℝ) (l r : BC) (L : ℂ) (u v : F) :=
  Adm P (cx q) l r (fun t => L * cx w t * u t) u v ∧ ¬ EqOn u 0 P.I

variable {P : Coeff} {q w : ℝ → ℝ} {l r : BC} {L M : ℂ} {u v y z : F}

lemma bar (hu : Eigen P q w l r L u v) :
    Eigen P q w l r (conj L) (fun t => conj (u t)) (fun t => conj (v t)) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨d,e⟩ := hu.1.1 x hx
    constructor
    · simpa [Complex.conjCLE_apply,Coeff.r,Function.comp_def] using!
        Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x d
    · simpa [Complex.conjCLE_apply,cx,Function.comp_def] using!
        Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x e
  · simpa [BC.holds,Coeff.r] using congrArg conj hu.1.2.1
  · simpa [BC.holds,Coeff.r] using congrArg conj hu.1.2.2
  · intro eq
    exact hu.2 (fun x hx => by simpa using congrArg conj (eq hx))

lemma paired (cw : ContinuousOn w P.I) (hu : Eigen P q w l r L u v)
    (hy : Eigen P q w l r M y z) (ne : L ≠ M) :
    (∫ t in P.a..P.b, u t * cx w t * y t) = 0 := by
  have h := Identity.exchange hu.1 hy.1
    ((continuousOn_const.mul (cc cw)).mul hu.1.1.cu)
    ((continuousOn_const.mul (cc cw)).mul hy.1.1.cu)
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [mul_zero,sub_mul,sub_eq_zero,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul]
  convert h using 1 <;> congr 1 <;> funext t <;> ring

lemma reality (cw : ContinuousOn w P.I) (pw : ∀ x ∈ P.I, 0 < w x)
    (hu : Eigen P q w l r L u v) : L = (L.re : ℂ) := by
  suffices h : L = conj L by
    have e := congrArg Complex.im h
    simp only [Complex.conj_im] at e
    apply Complex.ext <;> simp <;> linarith
  by_contra ne
  have h := paired cw hu (bar hu) ne
  have pos : 0 < ∫ t in P.a..P.b, w t * ‖u t‖^2 := by
    refine intervalIntegral.integral_pos P.lt (cw.mul (hu.1.1.cu.norm.pow 2))
      (fun t ht => mul_nonneg (pw t ⟨ht.1.le,ht.2⟩).le (sq_nonneg _)) ?_
    have hn : ∃ x ∈ P.I, u x ≠ 0 := by
      by_contra! n
      exact hu.2 fun x hx => n x hx
    obtain ⟨t,ht,n⟩ := hn
    exact ⟨t,ht,mul_pos (pw t ht) (pow_pos (norm_pos_iff.mpr n) _)⟩
  apply Complex.ofReal_ne_zero.mpr pos.ne'
  rw [←intervalIntegral.integral_ofReal,←h]
  congr 1
  funext t
  rw [Complex.ofReal_mul,Complex.ofReal_pow,←Complex.mul_conj']
  unfold cx
  ring

variable {a b : ℝ} {U V Y Z : ℝ → ℝ}

lemma orth (cw : ContinuousOn w P.I) (hu : Eigen P q w l r a (cx U) (cx V))
    (hy : Eigen P q w l r b (cx Y) (cx Z)) (ne : a ≠ b) :
    (∫ t in P.a..P.b, U t * w t * Y t) = 0 := by
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal,Complex.ofReal_zero]
  simpa [cx] using paired cw hu hy (Complex.ofReal_injective.ne ne)

#check hasDerivWithinAt_iff_tendsto_slope
#check hasDerivWithinAt_iff_tendsto_slope'
#check nhdsWithin_Ioo_eq_nhdsGT
#check nhdsWithin_Ioo_eq_nhdsLT
#check Complex.ext
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Sturm
