import Mathlib

open Complex Metric Set Filter Topology Real
namespace Arche.Lessons.Conformal.Jensen

private theorem enlarge {U : Set ℂ} (o : IsOpen U) {R : ℝ}
    (h : closedBall (0 : ℂ) R ⊆ U) : ∃ r > R, ball (0 : ℂ) r ⊆ U := by
  have hc := isClosedMap_dist (0 : ℂ) _ o.isClosed_compl
  have hm : R ∈ (dist (0 : ℂ) '' Uᶜ)ᶜ := by
    rintro ⟨z,hz,rfl⟩
    exact hz (h (mem_closedBall.mpr (dist_comm _ _).le))
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hc.isOpen_compl R hm
  refine ⟨R+ε,by linarith,?_⟩
  intro z hz
  by_cases b : dist z 0 ≤ R
  · exact h (mem_closedBall.mpr b)
  by_contra hn
  have hdist : dist (0 : ℂ) z ∈ ball R ε := by
    rw [mem_ball,Real.dist_eq,dist_comm,abs_lt]
    rw [mem_ball] at hz
    constructor <;> linarith
  exact he hdist ⟨z,hn,rfl⟩

private theorem logarithm {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball 0 r)) (hn : ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) ∧ ∀ z ∈ ball (0 : ℂ) r, exp (g z) = f z := by
  obtain ⟨p,hp⟩ := ((hd.deriv isOpen_ball).div hd hn).isExactOn_ball
  let c := log (f 0) - p 0
  let g := fun z => p z + c
  have dg (z) (hz : z ∈ ball (0 : ℂ) r) :
      HasDerivAt g (deriv f z / f z) z := (hp z hz).add_const c
  let u := fun z => f z * exp (-g z)
  have du (z) (hz : z ∈ ball (0 : ℂ) r) : HasDerivAt u 0 z := by
    convert (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (dg z hz).neg.cexp using 1
    field_simp [hn z hz]
    ring
  refine ⟨g,fun z hz => (dg z hz).differentiableAt.differentiableWithinAt,?_⟩
  intro z hz
  have h0 := mem_ball_self (x := (0 : ℂ)) hr
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
    (f := u) (fun w hw => (du w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (du w hw).deriv) hz h0
  have eg : exp (g 0) = f 0 := by simp [g,c,exp_log (hn 0 h0)]
  simp only [u,Complex.exp_neg,eg,div_self (hn 0 h0),← div_eq_mul_inv] at he
  exact ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp he).symm

/-- ana.conformal.jensen.proof, step 1. Take real parts of the
Cauchy mean identity for the holomorphic logarithm. -/
theorem zeroFree {f : ℂ → ℂ} {R : ℝ} (hr : 0 ≤ R)
    {U : Set ℂ} (o : IsOpen U) (hu : closedBall 0 R ⊆ U)
    (hd : DifferentiableOn ℂ f U) (hn : ∀ z ∈ closedBall (0 : ℂ) R, f z ≠ 0) :
    circleAverage (fun z => Real.log ‖f z‖) 0 R = Real.log ‖f 0‖ := by
  have ov : IsOpen (U ∩ f ⁻¹' ({0}ᶜ)) :=
    hd.continuousOn.isOpen_inter_preimage o isClosed_singleton.isOpen_compl
  obtain ⟨r,hR,hv⟩ := enlarge ov (fun z hz => ⟨hu hz,hn z hz⟩)
  obtain ⟨g,dg,hg⟩ := logarithm (hr.trans_lt hR)
    (hd.mono (hv.trans inter_subset_left)) (fun _ hz => (hv hz).2)
  have sub := closedBall_subset_ball hR (x := (0 : ℂ))
  have dc : DiffContOnCl ℂ g (ball 0 |R|) := by
    rw [abs_of_nonneg hr]
    exact (dg.mono (closure_ball_subset_closedBall.trans sub)).diffContOnCl
  have eq (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
      Real.log ‖f z‖ = (g z).re := by
    rw [← hg z (sub hz),norm_exp,Real.log_exp]
  rw [eq 0 (mem_closedBall_self hr)]
  have ci := (dg.continuousOn.mono (sphere_subset_closedBall.trans sub)).circleIntegrable hr
  rw [← show reCLM (circleAverage g 0 R) = (g 0).re by rw [dc.circleAverage]; rfl,
    ← reCLM.circleAverage_comp_comm ci]
  exact circleAverage_congr_sphere fun z hz => eq z (sphere_subset_closedBall (by rwa [abs_of_nonneg hr] at hz))

open scoped ComplexConjugate

/-- ana.conformal.jensen.proof, step 2. Boundary and centre norms
of one correcting factor, with the reflected zero excluded. -/
theorem correction {a : ℂ} {R : ℝ} (ha : ‖a‖ < R) (hne : a ≠ 0) :
    (∀ z : ℂ, ‖z‖ ≤ R → (R : ℂ)^2 - conj a * z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = R → ‖((R : ℂ)^2 - conj a * z) / (R * (z-a))‖ = 1) ∧
    ‖((R : ℂ)^2 - conj a * 0) / (R * (0-a))‖ = R / ‖a‖ := by
  have hr := (norm_nonneg a).trans_lt ha
  have nr : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hr]
  refine ⟨?_,?_,?_⟩
  · intro z hz h
    have e := congrArg norm (sub_eq_zero.mp h)
    rw [norm_pow,nr,norm_mul,norm_conj] at e
    nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg a)]
  · intro z hz
    have e : (R : ℂ)^2 = conj z * z := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
      simp
    have ne : z ≠ a := fun h => by rw [h] at hz; exact ha.ne hz
    rw [norm_div,e,← sub_mul,← map_sub,norm_mul,norm_conj,hz,norm_mul,nr,
      mul_comm ‖z-a‖,div_self (mul_ne_zero hr.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)))]
  · simp only [mul_zero,sub_zero,zero_sub,norm_div,norm_pow,norm_mul,norm_neg,nr]
    field_simp

/-- ana.conformal.jensen.proof, step 3. Contribution of each inner zero. -/
theorem contribution {a : ℂ} {r R : ℝ} (h : a ≠ 0) (ha : ‖a‖ ≤ r)
    (hr : 2*r ≤ R) : Real.log 2 ≤ Real.log (R/‖a‖) :=
  Real.log_le_log (by norm_num) ((le_div_iff₀ (norm_pos_iff.mpr h)).mpr (by linarith))

end Arche.Lessons.Conformal.Jensen
