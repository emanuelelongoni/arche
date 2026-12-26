import Arche.Lessons.LinearOde.ConstantCoefficients

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution2.Least
open Arche.Lessons.LinearOde.ConstantCoefficients Polynomial
open scoped ContDiff
noncomputable section

def wave (a b c d r w : ℝ) : smooth :=
  ⟨fun t => (((a*t+b)*Real.exp (r*t)+c*Real.cos (w*t)+d*Real.sin (w*t) : ℝ) : ℂ),
   show ContDiff ℝ ∞ _ from Complex.ofRealCLM.contDiff.comp (f := fun t : ℝ => (a*t+b)*Real.exp (r*t)+c*Real.cos (w*t)+d*Real.sin (w*t)) (by fun_prop)⟩

lemma step (a b c d r w : ℝ) :
    D (wave a b c d r w) = wave (a*r) (a+b*r) (d*w) (-c*w) r w := by
  apply Subtype.ext
  funext t
  have h := hasDerivAt_id' t
  have e := (((((h.const_mul a).add_const b).mul (h.const_mul r).exp).add
    ((h.const_mul w).cos.const_mul c)).add ((h.const_mul w).sin.const_mul d)).ofReal_comp
  exact e.deriv.trans (by simp [wave]; ring)

lemma mon_step (j : ℕ) : D (mon (j+1)) = ((j:ℂ)+1) • mon j := by
  apply Subtype.ext
  funext t
  exact (((hasDerivAt_id' t).ofReal_comp.pow (j+1)).deriv).trans (by simp [mon])

lemma mon_zero : D (mon 0) = 0 := by
  apply Subtype.ext
  funext t
  change deriv (fun t : ℝ => (t:ℂ)^0) t = 0
  simp

def jet (y : smooth) (j : ℕ) (t : ℝ) := ((D^j) y).val t

lemma unfoldPoly (p : ℂ[X]) (d : ℕ) (hd : p.natDegree < d)
    (y : smooth) (j : ℕ) (t : ℝ) :
    ((D^j) (aeval D p y)).val t = ∑ i ∈ Finset.range d, p.coeff i * jet y (j+i) t := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hd]
  simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X,LinearMap.sum_apply,
    mul_apply_eq_comp,Algebra.algebraMap_eq_smul_one,one_apply_eq_self,
    LinearMap.smul_apply,map_smul,jet,pow_add]
  simp

lemma waveval (a b c d r w t : ℝ) : (wave a b c d r w).val t =
    (((a*t+b)*Real.exp (r*t)+c*Real.cos (w*t)+d*Real.sin (w*t) : ℝ) : ℂ) := rfl

lemma monval (k : ℕ) (t : ℝ) : (mon k).val t = (t:ℂ)^k := rfl

def Minimal (f : ℝ → ℂ) (n : ℕ) : Prop :=
  ∃ y : smooth, y.val = f ∧ IsMinimal {d | ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree = d ∧ aeval D p y = 0} n

lemma test {f : ℝ → ℂ} {n : ℕ} (hn : 0 < n) (y : smooth) (e : y.val = f)
    (q : ℂ[X]) (hq : q.natDegree = n) (he : aeval D q y = 0)
    (low : ∀ p : ℂ[X], p.natDegree < n →
      (∀ j : ℕ, ∑ i ∈ Finset.range n, p.coeff i * jet y (j+i) 0 = 0) → p = 0) : Minimal f n := by
  refine ⟨y,e,⟨q,fun h => by rw [h,natDegree_zero] at hq; omega,hq,he⟩,?_⟩
  rintro _ ⟨p,hp,rfl,hy⟩
  by_contra! h
  apply hp
  apply low p h
  intro j
  rw [← unfoldPoly p n h,hy,map_zero]; rfl

lemma first : Minimal (fun t => ((t * Real.exp (2*t) + Real.cos t : ℝ) : ℂ)) 4 := by
  refine test (by decide) (wave 1 0 1 0 2 1) (by simp [wave])
    (X^4 + C (-4)*X^3 + C 5*X^2 + C (-4)*X + C 4) ?_ ?_ ?_
  · compute_degree!
  · apply Subtype.ext
    funext t
    simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,LinearMap.add_apply,mul_apply_eq_comp,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,one_apply_eq_self]
    norm_num [pow_succ' D,step,waveval,mul_apply_eq_comp]
    ring
  · intro p hp h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    norm_num [Finset.sum_range_succ,jet,pow_succ' D,step,waveval,mul_apply_eq_comp] at h0 h1 h2 h3
    have a : p.coeff 0 = 0 := by linear_combination (-372 * h0 + 601 * h1 - 672 * h2 + 201 * h3) / 625
    have b : p.coeff 1 = 0 := by linear_combination (601 * h0 - 808 * h1 + 501 * h2 - 108 * h3) / 625
    have c : p.coeff 2 = 0 := by linear_combination (-672 * h0 + 501 * h1 - 347 * h2 + 101 * h3) / 625
    have d : p.coeff 3 = 0 := by linear_combination (201 * h0 - 108 * h1 + 101 * h2 - 33 * h3) / 625
    rw [p.as_sum_range_C_mul_X_pow' hp]
    norm_num [Finset.sum_range_succ,a,b,c,d]

lemma second : Minimal (fun t => (t:ℂ)^3) 4 := by
  refine test (by decide) (mon 3) rfl (X^4) (natDegree_X_pow _) ?_ ?_
  · norm_num [pow_succ' D,mul_apply_eq_comp,mon_step 2,mon_step 1,mon_step 0,mon_zero]
  · intro p hp h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    norm_num [Finset.sum_range_succ,jet,pow_succ' D,mon_step 2,mon_step 1,mon_step 0,
      mon_zero,monval,mul_apply_eq_comp] at h0 h1 h2 h3
    rw [p.as_sum_range_C_mul_X_pow' hp]
    norm_num [Finset.sum_range_succ,h0,h1,h2,h3]

lemma third : Minimal (fun t => ((Real.sin t)^2:ℝ)) 3 := by
  refine test (by decide) (wave 0 (1/2) (-1/2) 0 0 2) ?_
    (X^3 + C 4*X) ?_ ?_ ?_
  · funext t
    rw [waveval]
    apply congrArg Complex.ofReal
    rw [Real.cos_two_mul']
    simp only [zero_mul,zero_add,Real.exp_zero,mul_one,add_zero]
    linarith [Real.sin_sq_add_cos_sq t]
  · compute_degree!
  · apply Subtype.ext
    funext t
    simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,LinearMap.add_apply,mul_apply_eq_comp,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,one_apply_eq_self]
    norm_num [pow_succ' D,step,waveval,mul_apply_eq_comp]
    ring
  · intro p hp h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [Finset.sum_range_succ,jet,pow_succ' D,step,waveval,mul_apply_eq_comp] at h0 h1 h2
    have a : p.coeff 0 = 0 := by linear_combination (4*h0+h2)/2
    have b : p.coeff 1 = 0 := by linear_combination h1/2
    have c : p.coeff 2 = 0 := by linear_combination h0/2
    rw [p.as_sum_range_C_mul_X_pow' hp]
    norm_num [Finset.sum_range_succ,a,b,c]

theorem certificate : (type_of% first) ∧ (type_of% second) ∧ (type_of% third) :=
  ⟨first,second,third⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution2.Least
