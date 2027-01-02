import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Commute
open Set MeasureTheory SchwartzMap Filter
open scoped ContDiff Topology

private lemma divide {a : ℝ} (f : 𝓢(ℝ, ℂ)) (ha : f a = 0) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ ∀ x, f x = (x-a) • g x := by
  let G (x t : ℝ) := deriv f (a + t*(x-a))
  have hd : ContDiff ℝ ∞ (deriv f) := (f.smooth ⊤).deriv'
  have hg : ContDiff ℝ ∞ (Function.uncurry G) := by
    exact hd.comp (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => a + p.2*(p.1-a)) by fun_prop)
  refine ⟨fun x => ∫ t in Ioc (0 : ℝ) 1, G x t,
    ContDiff.parametric_integral (f := G) isCompact_Icc Ioc_subset_Icc_self (by finiteness) hg,?_⟩
  intro x
  have hh (t : ℝ) : HasDerivAt (fun y => f (a + y*(x-a))) ((x-a) • G x t) t := by
    have dt := (((hasDerivAt_id' t).mul_const (x-a)).const_add a)
    rw [one_mul] at dt
    exact (f.hasDerivAt _).scomp t dt
  have hct : Continuous (fun t => (x-a) • G x t) :=
    by unfold G; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (hct.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_smul] at h
  simpa [ha] using h.symm

private lemma leibniz {a : ℝ} {f g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (e : ∀ x, f x = (x-a) • g x) (n : ℕ) :
    iteratedDeriv (n+1) f = fun x =>
      (x-a) • iteratedDeriv (n+1) g x + ((n:ℝ)+1) • iteratedDeriv n g x := by
  have d (k : ℕ) (x : ℝ) :
      HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k+1) g x) x := by
    rw [iteratedDeriv_succ]
    exact (hg.differentiable_iteratedDeriv k (by simp) x).hasDerivAt
  have p (k : ℕ) (x : ℝ) :
      HasDerivAt (fun y => (y-a) • iteratedDeriv k g y)
        ((x-a) • iteratedDeriv (k+1) g x + iteratedDeriv k g x) x := by
    simpa only [one_smul] using! ((hasDerivAt_id' x).sub_const a).smul (d k x)
  induction n with
  | zero =>
    funext x
    rw [iteratedDeriv_succ, iteratedDeriv_zero, funext e]
    simpa using (p 0 x).deriv
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ,ih]
    have h := ((p (n+1) x).add ((d n x).const_smul ((n:ℝ)+1))).deriv
    exact h.trans (by push_cast; module)

private lemma strip {a : ℝ} {g : ℝ → ℂ} (hc : Continuous g) (k : ℕ)
    (h : ∃ C : ℝ, ∀ x : ℝ, ‖x‖^k * ‖(x-a) • g x‖ ≤ C) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖^k * ‖g x‖ ≤ C := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall a 1).exists_isMaxOn
    ⟨a,Metric.mem_closedBall_self zero_le_one⟩
    (show Continuous (fun x : ℝ => ‖x‖^k * ‖g x‖) by fun_prop).continuousOn
  refine ⟨max C (‖y‖^k * ‖g y‖), fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall a 1
  · exact (hy hx).trans (le_max_right _ _)
  rw [Metric.mem_closedBall,dist_eq_norm,not_le] at hx
  refine le_trans ?_ ((hC x).trans (le_max_left _ _))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hx.le) (by positivity)

private lemma factor {a : ℝ} (f : 𝓢(ℝ, ℂ)) (ha : f a = 0) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ x, f x = (x-a) • g x := by
  obtain ⟨g,hg,e⟩ := divide f ha
  refine ⟨⟨g,hg,?_⟩,e⟩
  intro k n
  simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    apply strip (a := a) hg.continuous
    obtain ⟨C,_,hC⟩ := f.decay k 0
    simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_zero,e] at hC
    exact ⟨C,hC⟩
  | succ n ih =>
    apply strip (a := a) (hg.continuous_iteratedDeriv _ (by simp))
    obtain ⟨C,_,hC⟩ := f.decay k (n+1)
    simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hC
    obtain ⟨D,hD⟩ := ih
    refine ⟨C + ((n : ℝ)+1)*D, fun x => ?_⟩
    have eq := congrFun (leibniz hg e n) x
    rw [eq_sub_of_add_eq eq.symm]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)) ?_
    rw [mul_add, norm_smul,Real.norm_eq_abs ((n:ℝ)+1),abs_of_pos (by positivity : 0 < (n : ℝ)+1),
      mul_left_comm _ ((n:ℝ)+1)]
    exact add_le_add (hC x) (mul_le_mul_of_nonneg_left (hD x) (by positivity))

private lemma cutoff (a : ℝ) :
    ∃ b : 𝓢(ℝ, ℂ), (b : ℝ → ℂ) =ᶠ[𝓝 a] fun _ => 1 := by
  let u : ContDiffBump a := ⟨1,2,one_pos,one_lt_two⟩
  have hc : HasCompactSupport (fun x => (u x : ℂ)) :=
    u.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun x => (u x : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp (u.contDiff (n := ⊤))
  refine ⟨hc.toSchwartzMap hs,?_⟩
  filter_upwards [u.eventuallyEq_one] with x hx
  change (u x : ℂ) = 1
  rw [show u x = 1 from hx, Complex.ofReal_one]

def coordinate (f : 𝓢(ℝ, ℂ)) := smulLeftCLM ℂ (fun x : ℝ => x) f
lemma coordinate_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : coordinate f x = x • f x :=
  smulLeftCLM_apply_apply (by fun_prop) f x

theorem certificate (S : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ))
    (hD : ∀ f, S (derivCLM ℂ ℂ f) = derivCLM ℂ ℂ (S f))
    (hX : ∀ f, S (coordinate f) = coordinate (S f)) :
    ∃ c : ℂ, ∀ f, S f = c • f := by
  have vanish (a : ℝ) (f : 𝓢(ℝ, ℂ)) (h : f a = 0) : S f a = 0 := by
    obtain ⟨g,e⟩ := factor f h
    have eq : f = coordinate g - (a:ℂ) • g := by
      ext x
      simp only [e,coordinate_apply,sub_apply,smul_apply,sub_smul,Complex.real_smul,smul_eq_mul]
    rw [eq,map_sub,map_smul,hX]
    simp [coordinate_apply,Complex.real_smul]
  choose b hb using cutoff
  let c (x : ℝ) := S (b x) x
  have point (f : 𝓢(ℝ, ℂ)) (x : ℝ) : S f x = f x * c x := by
    have e : b x x = 1 := (hb x).eq_of_nhds
    have h := vanish x (f - f x • b x) (by simp [e])
    simpa [map_sub,map_smul,sub_eq_zero,c] using h
  have dc (x : ℝ) : HasDerivAt c 0 x := by
    have he : c =ᶠ[𝓝 x] S (b x) := by
      filter_upwards [hb x] with y hy
      rw [point,show b x y = 1 from hy,one_mul]
    have dz : deriv (b x) x = 0 := ((hasDerivAt_const x (1:ℂ)).congr_of_eventuallyEq (hb x)).deriv
    have d := (S (b x)).hasDerivAt x
    rw [← derivCLM_apply ℂ,← hD,point,derivCLM_apply,dz,zero_mul] at d
    exact d.congr_of_eventuallyEq he
  refine ⟨c 0, fun f => ?_⟩
  ext x
  have e := is_const_of_deriv_eq_zero (fun t => (dc t).differentiableAt)
    (fun t => (dc t).deriv) x 0
  simp [point,e,mul_comm]

end Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Commute

