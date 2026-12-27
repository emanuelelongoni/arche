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
    apply Complex.ext <;> simp; linarith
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


private lemma orient {c d : ℝ} (cd : c < d) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo c d))
    (nz : ∀ x ∈ Ioo c d, f x ≠ 0) : ∃ s : ℝ, ∀ x ∈ Ioo c d, 0 < s * f x := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr cd
  refine ⟨f t,fun x hx => ?_⟩
  rcases (nz t ht).lt_or_gt with n|p
  · apply mul_pos_of_neg_of_neg n
    by_contra! h
    obtain ⟨y,hy,e⟩ := isPreconnected_Ioo.intermediate_value ht hx hf
      (show 0 ∈ Icc (f t) (f x) from ⟨n.le,h⟩)
    exact nz y hy e
  · apply mul_pos p
    by_contra! h
    obtain ⟨y,hy,e⟩ := isPreconnected_Ioo.intermediate_value hx ht hf
      (show 0 ∈ Icc (f x) (f t) from ⟨h,p.le⟩)
    exact nz y hy e

private lemma end_sign {c d m n : ℝ} (cd : c < d) {f : ℝ → ℝ}
    (fc : f c = 0) (fd : f d = 0) (pos : ∀ x ∈ Ioo c d, 0 < f x)
    (dc : HasDerivWithinAt f m (Ioo c d) c) (dd : HasDerivWithinAt f n (Ioo c d) d) :
    0 ≤ m ∧ n ≤ 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp),nhdsWithin_Ioo_eq_nhdsGT cd] at dc
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp),nhdsWithin_Ioo_eq_nhdsLT cd] at dd
  constructor
  · apply ge_of_tendsto dc
    filter_upwards [Ioo_mem_nhdsGT cd] with x hx
    rw [slope_def_field,fc,sub_zero]
    exact div_nonneg (pos x hx).le (sub_pos.mpr hx.1).le
  · apply le_of_tendsto dd
    filter_upwards [Ioo_mem_nhdsLT cd] with x hx
    rw [slope_def_field,fd,sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (pos x hx).le (sub_neg.mpr hx.2).le

private lemma realD (hu : Eigen P q w l r a (cx U) (cx V)) {x : ℝ} (hx : x ∈ P.I) :
    HasDerivWithinAt U (V x / P.p x) P.I x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x (hu.1.1 x hx).1
  simpa [cx,Function.comp_def,Coeff.r,←Complex.ofReal_inv,←Complex.ofReal_mul,
    div_eq_inv_mul] using! h

lemma separate (_cw : ContinuousOn w P.I) (pw : ∀ x ∈ P.I, 0 < w x)
    (hu : Eigen P q w l r a (cx U) (cx V)) (hy : Eigen P q w l r b (cx Y) (cx Z))
    (lt : a < b) {c d : ℝ} (hc : c ∈ P.I) (hd : d ∈ P.I) (cd : c < d)
    (uc : U c = 0) (ud : U d = 0) (nz : ∀ x ∈ Ioo c d, U x ≠ 0) :
    ∃ x ∈ Ioo c d, Y x = 0 := by
  by_contra! ny
  have sub : Icc c d ⊆ P.I := Icc_subset_Icc hc.1 hd.2
  have sub' : Ioo c d ⊆ P.I := Ioo_subset_Icc_self.trans sub
  obtain ⟨s,hs⟩ := orient cd (f := fun x => U x * Y x)
    (fun x hx => (((realD hu (sub' hx)).mul (realD hy (sub' hx))).continuousWithinAt.mono sub'))
    (fun x hx => mul_ne_zero (nz x hx) (ny x hx))
  let g := fun x => s * (U x * Y x)
  have endpoint (x) (hx : x ∈ P.I) (ux : U x = 0) :
      HasDerivWithinAt g (s * V x * Y x / P.p x) (Ioo c d) x := by
    convert ((((realD hu hx).mul (realD hy hx)).const_mul s).mono sub') using 1
    rw [ux]; ring
  obtain ⟨lc,ld⟩ := end_sign cd (f := g) (by simp [g,uc]) (by simp [g,ud]) hs
    (endpoint c hc uc) (endpoint d hd ud)
  rw [le_div_iff₀ (P.pos c hc),zero_mul] at lc
  rw [div_le_iff₀ (P.pos d hd),zero_mul] at ld
  let F := fun x => s * (U x * Z x - V x * Y x)
  have df (x) (hx : x ∈ P.I) :
      HasDerivWithinAt F (s * (U x * Y x) * w x * (a-b)) P.I x := by
    have e := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x (Identity.diff hu.1.1 hy.1.1 x hx)
    simp only [Function.comp_def,W,cx,Complex.reCLM_apply,←Complex.ofReal_mul,
      ←Complex.ofReal_sub,Complex.ofReal_re] at e
    convert e.const_mul s using 1
    ring
  have mono : StrictAntiOn F (Icc c d) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc c d)
      (fun x hx => (df x (sub hx)).continuousWithinAt.mono sub) ?_
    rw [interior_Icc]
    intro x hx
    rw [((df x (sub' hx)).hasDerivAt (mem_of_superset (Icc_mem_nhds hx.1 hx.2) sub)).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (hs x hx) (pw x (sub' hx))) (sub_neg.mpr lt)
  have bad := mono (left_mem_Icc.mpr cd.le) (right_mem_Icc.mpr cd.le) cd
  simp only [F,uc,ud,zero_mul,zero_sub,mul_neg,←mul_assoc] at bad
  linarith

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Sturm
