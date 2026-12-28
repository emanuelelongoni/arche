import Arche.Lessons.Forms.Winding
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake1.Angle
open Set Complex Arche.Lessons.Forms.Winding
open scoped Real Topology RealInnerProductSpace ComplexConjugate

def field (z : ℂ) := z * I / (‖z‖:ℂ)^2

lemma angularRate (z v : ℂ) : ⟪field z,v⟫ = (z⁻¹ * v).im := by
  rw [field,← Complex.ofReal_pow, div_eq_mul_inv,mul_comm,
    ← Complex.ofReal_inv,← Complex.real_smul,real_inner_smul_left,
    real_inner_eq_re_inner ℂ,Complex.sq_norm]
  change _ * (v * conj (z * I)).re = _
  rw [mul_comm z⁻¹,← div_eq_mul_inv,div_im]
  simp
  ring

inductive Travel (γ : ℝ → ℂ) : ℝ → ℝ → ℝ → Prop
| arc {a b : ℝ} (hab : a ≤ b) (v : ℝ → ℂ)
    (d : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (c : ContinuousOn v (Icc a b)) :
    Travel γ a b (∫ t in a..b, ⟪field (γ t), v t⟫)
| join {a b c u v : ℝ} : Travel γ a b u → Travel γ b c v → Travel γ a c (u+v)

variable {γ : ℝ → ℂ} {a b u : ℝ}

lemma increment (w : ℝ → ℂ) (hw : Continuous w) (p : Travel γ a b u) :
    a ≤ b ∧ (EqOn (cexp ∘ w) γ (Icc a b) → u = (w b).im - (w a).im) := by
  induction p with
  | @arc a b hab v d c =>
    refine ⟨hab,fun e => ?_⟩
    simp_rw [angularRate]
    have cg : ContinuousOn γ (Icc a b) := fun t ht => (d t ht).continuousWithinAt
    have cn : ContinuousOn (fun t => ((γ t)⁻¹ * v t).im) (Icc a b) :=
      Complex.continuous_im.comp_continuousOn ((cg.inv₀ (fun t ht => by
        rw [← e ht]; exact exp_ne_zero _)).mul c)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (continuous_im.comp hw).continuousOn _ (cn.intervalIntegrable_of_Icc hab)
    intro t ht
    have D := (d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h := liftDeriv w γ hw t D.differentiableAt
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hx => e hx)
    change HasDerivAt (fun x => (2*π)⁻¹ * (w x).im)
      ((2*π)⁻¹ * ((γ t)⁻¹ * deriv γ t).im) t at h
    simpa only [D.deriv,← mul_assoc,mul_inv_cancel₀ (by positivity : 2*π ≠ 0),one_mul]
      using! h.const_mul (2*π)
  | join _ _ ih ij =>
    refine ⟨ih.1.trans ij.1,fun h => ?_⟩
    rw [ih.2 (h.mono (Icc_subset_Icc_right ij.1)),ij.2 (h.mono (Icc_subset_Icc_left ih.1))]
    ring

theorem certificate (p : Travel γ a b u) (c : ContinuousOn γ (Icc a b))
    (ne : ∀ t ∈ Icc a b, γ t ≠ 0) :
    (∀ r φ : ℝ → ℝ, (∀ t ∈ Icc a b, 0 < r t) → ContinuousOn φ (Icc a b) →
      (∀ t ∈ Icc a b, γ t = r t * cexp (φ t * I)) → u = φ b - φ a) ∧
    (γ b = γ a → ∃ k : ℤ, u = 2*π*k) := by
  have ab := (increment _ (continuous_const (y:=(0:ℂ))) p).1
  let j := projIcc a b ab
  have ej (t) (ht : t ∈ Icc a b) : (j t).val = t := by simp [j,projIcc_of_mem ab ht]
  have ea := ej a (left_mem_Icc.mpr ab)
  have eb := ej b (right_mem_Icc.mpr ab)
  let f : C(ℝ,ℂ) := ⟨fun t => γ (j t), (continuousOn_iff_continuous_domRestrict.mp c).comp
    continuous_projIcc⟩
  have nz (t) : f t ≠ 0 := ne _ (j t).property
  constructor
  · intro r φ pos cp pol
    let w := fun t => (Real.log ‖f t‖ : ℂ) + φ (j t) * I
    have hw : Continuous w := (continuous_ofReal.comp
      (f.continuous.norm.log (fun t => norm_ne_zero_iff.mpr (nz t)))).add
        ((continuous_ofReal.comp ((continuousOn_iff_continuous_domRestrict.mp cp).comp
          continuous_projIcc)).mul continuous_const)
    have e : EqOn (cexp ∘ w) γ (Icc a b) := by
      intro t ht
      have nf : ‖f t‖ = r t := by
        change ‖γ (j t)‖ = _
        rw [ej t ht,pol t ht,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (pos t ht)]
        simp
      simp only [Function.comp_apply,w,nf,ej t ht,Complex.exp_add,← ofReal_exp,
        Real.exp_log (pos t ht)]
      exact (pol t ht).symm
    rw [(increment _ hw p).2 e]
    simp [w,ea,eb]
  · intro loop
    obtain ⟨w,⟨_,h⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      f (exp_log (nz a)) nz
    have e : EqOn (cexp ∘ w) γ (Icc a b) := by
      intro t ht
      rw [h]
      change γ (j t) = _
      rw [ej t ht]
    have eq : cexp (w b) = cexp (w a) :=
      (e (right_mem_Icc.mpr ab)).trans (loop.trans (e (left_mem_Icc.mpr ab)).symm)
    obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp eq
    refine ⟨k,?_⟩
    rw [(increment _ w.continuous p).2 e,hk]
    simp
    ring
end Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake1.Angle
