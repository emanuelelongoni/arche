import Arche.Lessons.Surfaces.Shared

/-! Two facts on the unit disc and its boundary for the theorem of Gauss and Bonnet: Green's
theorem for coefficients with one continuous derivative, and the turning of the velocity
`(-sin t, cos t)` measured with a variable scalar product. -/

namespace Arche.Lessons.Surfaces.Disc
open Real Set Filter Topology MeasureTheory Shared
noncomputable section

/-- The unit circle in the parameter plane, and the closed unit disc. -/
def c (t : ℝ) : Par := (cos t, sin t)
def disc : Set Par := {p | p.1^2+p.2^2 ≤ 1}

/-! ### Green's theorem for coefficients with one continuous derivative -/

/-- A point in polar coordinates. -/
def ray (r t : ℝ) : Par := (r*cos t, r*sin t)
lemma ray_mem {r t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : ray r t ∈ disc := by
  change (r*cos t)^2+(r*sin t)^2 ≤ 1
  rw [show (r*cos t)^2+(r*sin t)^2 = r^2 by linear_combination r^2*sin_sq_add_cos_sq t]
  nlinarith [hr.1,hr.2]

lemma split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Par → E) (p : Par)
    (a b : ℝ) : fderiv ℝ f p (a,b) = a • du f p + b • dv f p := by
  have : ((a,b) : Par) = a • ((1:ℝ),(0:ℝ)) + b • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  unfold du dv D
  rw [this,map_add,map_smul,map_smul]

lemma disc_measurable : MeasurableSet disc :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- An integral over the disc in polar coordinates. -/
lemma polar (f : Par → ℝ) : ∫ p in disc, f p =
    ∫ q in Ioc (0:ℝ) 1 ×ˢ Ioo (-π) π, q.1 * f (ray q.1 q.2) := by
  rw [← integral_indicator disc_measurable,← integral_comp_polarCoord_symm]
  change ∫ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π, _ = _
  have m : MeasurableSet (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := measurableSet_Ioi.prod measurableSet_Ioo
  have m' : MeasurableSet (Ioc (0:ℝ) 1 ×ˢ Ioo (-π) π) := measurableSet_Ioc.prod measurableSet_Ioo
  rw [← integral_indicator m,← integral_indicator m']
  congr 1
  ext ⟨r,t⟩
  have e : polarCoord.symm (r,t) = ray r t := rfl
  have hd : 0 < r → (ray r t ∈ disc ↔ r ≤ 1) := by
    intro hr
    change (r*cos t)^2+(r*sin t)^2 ≤ 1 ↔ _
    rw [show (r*cos t)^2+(r*sin t)^2 = r^2 by linear_combination r^2*sin_sq_add_cos_sq t]
    constructor <;> intro h <;> nlinarith
  by_cases hr : 0 < r
  · by_cases ht : -π < t ∧ t < π <;> by_cases h1 : r ≤ 1 <;>
      simp [indicator,hr,ht,h1,e,hd hr]
  · simp [indicator,hr]

section Pull
variable (P Q : Par → ℝ) (r t : ℝ)
/-- The pull-back of the form `P du + Q dv` to polar coordinates has the coefficient `ga` at `dt`
and `gb` at `dr`. Then `gar` is the derivative of `ga` in `r`, and `gbt` that of `gb` in `t`. -/
def ga : ℝ := r*(P (ray r t)*-sin t+Q (ray r t)*cos t)
def gb : ℝ := P (ray r t)*cos t+Q (ray r t)*sin t
def gar : ℝ := (P (ray r t)*-sin t+Q (ray r t)*cos t) +
  r*((cos t*du P (ray r t)+sin t*dv P (ray r t))*-sin t +
    (cos t*du Q (ray r t)+sin t*dv Q (ray r t))*cos t)
def gbt : ℝ :=
  ((r*-sin t)*du P (ray r t)+(r*cos t)*dv P (ray r t))*cos t + P (ray r t)*-sin t +
    (((r*-sin t)*du Q (ray r t)+(r*cos t)*dv Q (ray r t))*sin t + Q (ray r t)*cos t)

lemma pull_curl : r*(du Q (ray r t)-dv P (ray r t)) = gar P Q r t - gbt P Q r t := by
  unfold gar gbt
  linear_combination -(r*(du Q (ray r t)-dv P (ray r t)))*sin_sq_add_cos_sq t
end Pull

lemma ray_dr {f : Par → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ f (ray r t)) :
    HasDerivAt (fun r => f (ray r t)) (cos t*du f (ray r t)+sin t*dv f (ray r t)) r := by
  have l1 : HasDerivAt (fun r => r*cos t) (cos t) r := by
    simpa using (hasDerivAt_id' r).mul_const (cos t)
  have l2 : HasDerivAt (fun r => r*sin t) (sin t) r := by
    simpa using (hasDerivAt_id' r).mul_const (sin t)
  have l : HasDerivAt (fun r => ray r t) (cos t,sin t) r := l1.prodMk l2
  exact (HasFDerivAt.comp_hasDerivAt (f := fun r => ray r t) r hf.hasFDerivAt l).congr_deriv
    (split f (ray r t) _ _)
lemma ray_dt {f : Par → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ f (ray r t)) :
    HasDerivAt (fun t => f (ray r t)) ((r*-sin t)*du f (ray r t)+(r*cos t)*dv f (ray r t)) t := by
  have l : HasDerivAt (fun t => ray r t) (r*-sin t,r*cos t) t :=
    ((hasDerivAt_cos t).const_mul r).prodMk ((hasDerivAt_sin t).const_mul r)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun t => ray r t) t hf.hasFDerivAt l).congr_deriv
    (split f (ray r t) _ _)

lemma ga_dr {P Q : Par → ℝ} {r t : ℝ} (hP : DifferentiableAt ℝ P (ray r t))
    (hQ : DifferentiableAt ℝ Q (ray r t)) :
    HasDerivAt (fun r => ga P Q r t) (gar P Q r t) r := by
  have h := (hasDerivAt_id' r).fun_mul (((ray_dr hP).mul_const (-sin t)).fun_add
    ((ray_dr hQ).mul_const (cos t)))
  exact h.congr_deriv (by unfold gar; ring)
lemma gb_dt {P Q : Par → ℝ} {r t : ℝ} (hP : DifferentiableAt ℝ P (ray r t))
    (hQ : DifferentiableAt ℝ Q (ray r t)) :
    HasDerivAt (fun t => gb P Q r t) (gbt P Q r t) t := by
  have h := ((ray_dt hP).fun_mul (hasDerivAt_cos t)).fun_add
    ((ray_dt hQ).fun_mul (hasDerivAt_sin t))
  exact h.congr_deriv (by unfold gbt; ring)

/-- Green's theorem on the disc. -/
theorem green {U : Set Par} (hU : IsOpen U) (hD : disc ⊆ U) {P Q : Par → ℝ}
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    ∫ p in disc, (du Q p - dv P p) = ∫ t in (0:ℝ)..2*π, (P (c t) * -sin t + Q (c t) * cos t) := by
  let B : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-π) π
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have diff {f : Par → ℝ} (hf : ContDiffOn ℝ 1 f U) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
      DifferentiableAt ℝ f (ray r t) :=
    (hf.contDiffAt (hU.mem_nhds (hD (ray_mem hr)))).differentiableAt one_ne_zero
  have pull {f : Par → ℝ} (hf : ContinuousOn f U) :
      ContinuousOn (fun q : ℝ × ℝ => f (ray q.1 q.2)) B :=
    hf.comp (by unfold ray; fun_prop) fun q hq => hD (ray_mem hq.1)
  have p1 := pull hP.continuousOn
  have p2 := pull hQ.continuousOn
  have p3 := pull (contDiffOn_D hU hP (m := 0) (by norm_num) (1,0)).continuousOn
  have p4 := pull (contDiffOn_D hU hP (m := 0) (by norm_num) (0,1)).continuousOn
  have p5 := pull (contDiffOn_D hU hQ (m := 0) (by norm_num) (1,0)).continuousOn
  have p6 := pull (contDiffOn_D hU hQ (m := 0) (by norm_num) (0,1)).continuousOn
  have k1 {u v x y z w : ℝ × ℝ → ℝ} (hu : ContinuousOn u B) (hv : ContinuousOn v B)
      (hx : ContinuousOn x B) (hy : ContinuousOn y B) (hz : ContinuousOn z B)
      (hw : ContinuousOn w B) : ContinuousOn (fun q : ℝ × ℝ => (u q*-sin q.2+v q*cos q.2) +
        q.1*((cos q.2*x q+sin q.2*y q)*-sin q.2+(cos q.2*z q+sin q.2*w q)*cos q.2)) B := by
    fun_prop
  have k2 {u v x y z w : ℝ × ℝ → ℝ} (hu : ContinuousOn u B) (hv : ContinuousOn v B)
      (hx : ContinuousOn x B) (hy : ContinuousOn y B) (hz : ContinuousOn z B)
      (hw : ContinuousOn w B) : ContinuousOn (fun q : ℝ × ℝ =>
        ((q.1*-sin q.2)*x q+(q.1*cos q.2)*y q)*cos q.2+u q*-sin q.2 +
          (((q.1*-sin q.2)*z q+(q.1*cos q.2)*w q)*sin q.2+v q*cos q.2)) B := by
    fun_prop
  have car : ContinuousOn (fun q : ℝ × ℝ => gar P Q q.1 q.2) B := k1 p1 p2 p3 p4 p5 p6
  have cbt : ContinuousOn (fun q : ℝ × ℝ => gbt P Q q.1 q.2) B := k2 p1 p2 p3 p4 p5 p6
  have sub : Ioc (0:ℝ) 1 ×ˢ Ioc (-π) π ⊆ B := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have iar := (car.integrableOn_compact (μ := volume) hB).mono_set sub
  have ibt := (cbt.integrableOn_compact (μ := volume) hB).mono_set sub
  have npi : -π ≤ π := by linarith [pi_pos]
  have A : ∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (-π) π, gar P Q q.1 q.2 =
      ∫ t in (-π)..π, (P (c t) * -sin t + Q (c t) * cos t) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,
      integral_prod_symm _ (by rw [Measure.prod_restrict]; exact iar),intervalIntegral.integral_of_le npi]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    change ∫ r in Ioc (0:ℝ) 1, gar P Q r t = _
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => ga P Q r t)]
    · simp [ga,ray,c]
    · intro r hr
      rw [uIcc_of_le zero_le_one] at hr
      exact ga_dr (diff hP hr t) (diff hQ hr t)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact ContinuousOn.comp (g := fun q : ℝ × ℝ => gar P Q q.1 q.2) (f := fun r : ℝ => (r,t))
        car (by fun_prop)
        fun r hr => ⟨hr,Ioc_subset_Icc_self ht⟩
  have B0 : ∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (-π) π, gbt P Q q.1 q.2 = 0 := by
    rw [Measure.volume_eq_prod,setIntegral_prod _ ibt]
    rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc]
    · simp
    intro r hr
    have hr' := Ioc_subset_Icc_self hr
    change ∫ t in Ioc (-π) π, gbt P Q r t = 0
    rw [← intervalIntegral.integral_of_le npi,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => gb P Q r t)]
    · simp [gb,ray]
    · intro t _
      exact gb_dt (diff hP hr' t) (diff hQ hr' t)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le npi]
      exact ContinuousOn.comp (g := fun q : ℝ × ℝ => gbt P Q q.1 q.2) (f := fun t : ℝ => (r,t))
        cbt (by fun_prop)
        fun t ht => ⟨hr',ht⟩
  have ae : (Ioc (0:ℝ) 1 ×ˢ Ioo (-π) π : Set (ℝ × ℝ)) =ᵐ[volume] Ioc (0:ℝ) 1 ×ˢ Ioc (-π) π := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq (by rfl) Ioo_ae_eq_Ioc
  rw [polar,setIntegral_congr_set ae]
  simp only [pull_curl]
  rw [integral_sub iar ibt,A,B0,sub_zero]
  have per : Function.Periodic (fun t => P (c t) * -sin t + Q (c t) * cos t) (2*π) := by
    intro t; simp [c]
  have := per.intervalIntegral_add_eq (-π) 0
  rw [zero_add,show -π+2*π = π by ring] at this
  exact this

/-! ### Step 3: the total turning -/

-- A continuous variation through whole turns is constant.
lemma wholeTurns (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ s ∈ Icc (0:ℝ) 1, cos (g s) = 1) : g 1 = g 0 := by
  have mult := (cos_eq_one_iff _).mp (h 0 (by simp))
  obtain ⟨k,hk⟩ := mult
  obtain ⟨j,hj⟩ := (cos_eq_one_iff _).mp (h 1 (by simp))
  have noHalf : ∀ x ∈ Icc (0:ℝ) 1, g x ≠ g 0 + π ∧ g x ≠ g 0 - π := by
    intro x hx
    constructor <;> intro heq <;>
      have bad := h x hx <;>
      simp [heq, cos_add, cos_sub, h 0 (by simp)] at bad <;> norm_num at bad
  rcases lt_trichotomy j k with lt | eq | gt
  · have step : (j:ℝ) + 1 ≤ k := by exact_mod_cast lt
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' zero_le_one hg
      (show g 0 - π ∈ Icc (g 1) (g 0) from
        ⟨by nlinarith [pi_pos], by linarith [pi_pos]⟩)
    exact ((noHalf x hx).2 he).elim
  · rw [← hj, ← hk, eq]
  · have step : (k:ℝ) + 1 ≤ j := by exact_mod_cast gt
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc zero_le_one hg
      (show g 0 + π ∈ Icc (g 0) (g 1) from
        ⟨by linarith [pi_pos], by nlinarith [pi_pos]⟩)
    exact ((noHalf x hx).1 he).elim


/-- The velocity `(-sin t, cos t)` in an orthogonal frame for the scalar product with entries
`e,f,g`: the frame begins with `(1,0)`, and both coordinates are multiplied by `√e`. -/
def vel (e f g t : ℝ) : ℂ := ⟨e*-sin t+f*cos t,cos t*√(e*g-f^2)⟩

/-- The derivative of the previous along functions `e,f,g` with derivatives `e',f',g'`. -/
def vel' (e f g e' f' g' t : ℝ) : ℂ :=
  ⟨(e'*-sin t+e*-cos t)+(f'*cos t+f*-sin t),
    -sin t*√(e*g-f^2)+cos t*((e'*g+e*g'-2*f*f')/(2*√(e*g-f^2)))⟩

lemma vel_ne {e f g t : ℝ} (he : 0 < e) (hd : 0 < e*g-f^2) : vel e f g t ≠ 0 := by
  intro h
  have h1 : cos t*√(e*g-f^2) = 0 := congrArg Complex.im h
  have h2 : e*-sin t+f*cos t = 0 := congrArg Complex.re h
  have c0 := (mul_eq_zero.mp h1).resolve_right (sqrt_pos.mpr hd).ne'
  rw [c0,mul_zero,add_zero] at h2
  have s0 : sin t = 0 := by have := (mul_eq_zero.mp h2).resolve_left he.ne'; linarith
  have := sin_sq_add_cos_sq t
  rw [c0,s0] at this; norm_num at this

lemma pair_eq (u v : ℝ) : (⟨u,v⟩ : ℂ) = (u : ℂ)+(v : ℂ)*Complex.I := by
  apply Complex.ext <;> simp
lemma pair_cont {A : Type} [TopologicalSpace A] {u v : A → ℝ} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun x => (⟨u x,v x⟩ : ℂ) := by
  simp only [pair_eq]; fun_prop
lemma pair_deriv {u v : ℝ → ℝ} {u' v' t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun t => (⟨u t,v t⟩ : ℂ)) ⟨u',v'⟩ t := by
  simp only [pair_eq]
  exact hu.ofReal_comp.add (hv.ofReal_comp.mul_const Complex.I)

lemma vel_cont {A : Type} [TopologicalSpace A] {e f g t : A → ℝ} (he : Continuous e)
    (hf : Continuous f) (hg : Continuous g) (ht : Continuous t) :
    Continuous fun x => vel (e x) (f x) (g x) (t x) := by
  unfold vel
  exact pair_cont (by fun_prop) (by fun_prop)
lemma vel'_cont {A : Type} [TopologicalSpace A] {e f g e' f' g' t : A → ℝ} (he : Continuous e)
    (hf : Continuous f) (hg : Continuous g) (he' : Continuous e') (hf' : Continuous f')
    (hg' : Continuous g') (ht : Continuous t) (pos : ∀ x, 0 < e x*g x-f x^2) :
    Continuous fun x => vel' (e x) (f x) (g x) (e' x) (f' x) (g' x) (t x) := by
  have n : Continuous fun x => e' x*g x+e x*g' x-2*f x*f' x := by fun_prop
  have m : Continuous fun x => 2*√(e x*g x-f x^2) := by fun_prop
  have q : Continuous fun x => (e' x*g x+e x*g' x-2*f x*f' x)/(2*√(e x*g x-f x^2)) :=
    n.div m fun x => (mul_pos two_pos (sqrt_pos.mpr (pos x))).ne'
  unfold vel'
  exact pair_cont (by fun_prop) (by fun_prop)

lemma vel_deriv {e f g : ℝ → ℝ} {e' f' g' t : ℝ} (he : HasDerivAt e e' t)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hd : 0 < e t*g t-f t^2) :
    HasDerivAt (fun t => vel (e t) (f t) (g t) t) (vel' (e t) (f t) (g t) e' f' g' t) t := by
  have a := (he.mul (hasDerivAt_sin t).neg).add (hf.mul (hasDerivAt_cos t))
  have r := ((he.mul hg).sub (hf.pow 2)).sqrt hd.ne'
  have b := (hasDerivAt_cos t).mul r
  refine (pair_deriv a b).congr_deriv ?_
  simp [vel']

/-- A function without zeros is the exponential of an integral of its logarithmic derivative. -/
lemma logarithm {z z' : ℝ → ℂ} (d : ∀ t, HasDerivAt z (z' t) t) (cz : Continuous z')
    (ne : ∀ t, z t ≠ 0) (t : ℝ) : z t = z 0 * Complex.exp (∫ s in (0:ℝ)..t, z' s/z s) := by
  have cont : Continuous fun s => z' s/z s :=
    cz.div (continuous_iff_continuousAt.mpr fun s => (d s).continuousAt) ne
  have dI (t : ℝ) : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, z' s/z s) (z' t/z t) t :=
    intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
      (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
  let h (t : ℝ) := z t * Complex.exp (-∫ s in (0:ℝ)..t, z' s/z s)
  have dh (t : ℝ) : HasDerivAt h 0 t := by
    refine ((d t).mul (dI t).neg.cexp).congr_deriv ?_
    have := ne t
    field_simp
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (dh t).differentiableAt)
    (fun t => (dh t).deriv) t 0
  simp only [h,intervalIntegral.integral_same,neg_zero,Complex.exp_zero,mul_one] at e
  rw [← e,mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

/-- The total change of the argument is the same for all closed curves of a continuous family of
curves of nonzero vectors, because it is a multiple of `2π`. -/
lemma homotopy {z z' : Icc (0:ℝ) 1 → ℝ → ℂ} {l : ℝ} (d : ∀ s t, HasDerivAt (z s) (z' s t) t)
    (cz : Continuous fun p : Icc (0:ℝ) 1 × ℝ => z p.1 p.2)
    (cz' : Continuous fun p : Icc (0:ℝ) 1 × ℝ => z' p.1 p.2) (ne : ∀ s t, z s t ≠ 0)
    (closed : ∀ s, z s l = z s 0) :
    (∫ t in (0:ℝ)..l, z' 1 t/z 1 t).im = (∫ t in (0:ℝ)..l, z' 0 t/z 0 t).im := by
  have cq : Continuous fun p : Icc (0:ℝ) 1 × ℝ => z' p.1 p.2/z p.1 p.2 :=
    cz'.div cz fun p => ne p.1 p.2
  let J (s : Icc (0:ℝ) 1) : ℂ := ∫ t in (0:ℝ)..l, z' s t/z s t
  have cJ : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) cq _ _
  have eJ (s : Icc (0:ℝ) 1) : Complex.exp (J s) = 1 := by
    have h := logarithm (d s) (cz'.comp (by fun_prop : Continuous fun t : ℝ => (s,t))) (ne s) l
    rw [closed s] at h
    exact mul_left_cancel₀ (ne s 0) (by rw [mul_one]; exact h.symm)
  have whole := wholeTurns (fun s => (J (projIcc 0 1 zero_le_one s)).im)
    (Complex.continuous_im.comp (cJ.comp continuous_projIcc)).continuousOn (by
      intro s _
      obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (eJ (projIcc 0 1 zero_le_one s))
      rw [hn,show ((n:ℂ)*(2*π*Complex.I)).im = n*(2*π) by simp]
      exact cos_int_mul_two_pi n)
  rwa [projIcc_right,projIcc_left] at whole

/-- The scalar products `g_s = (1-s)g_0 + s g`, entry by entry. -/
def blend (a : ℝ) (E : ℝ → ℝ) (s t : ℝ) : ℝ := (1-s)*a+s*E t
def Z (E F G : ℝ → ℝ) (s t : ℝ) : ℂ := vel (blend 1 E s t) (blend 0 F s t) (blend 1 G s t) t
def Z' (E F G E' F' G' : ℝ → ℝ) (s t : ℝ) : ℂ :=
  vel' (blend 1 E s t) (blend 0 F s t) (blend 1 G s t) (s*E' t) (s*F' t) (s*G' t) t

/-- geo.surfaces.gauss-bonnet.proof, step 3. The angle `θ` from `(1,0)` to `(-sin t, cos t)`,
measured with the scalar product with entries `E,F,G` at the point of parameter `t`, can be
chosen differentiable, and it grows by `2π`. -/
theorem turning {E F G E' F' G' : ℝ → ℝ} (dE : ∀ t, HasDerivAt E (E' t) t)
    (dF : ∀ t, HasDerivAt F (F' t) t) (dG : ∀ t, HasDerivAt G (G' t) t)
    (cE : Continuous E') (cF : Continuous F') (cG : Continuous G')
    (posE : ∀ t, 0 < E t) (posG : ∀ t, 0 < G t) (pos : ∀ t, 0 < E t*G t-F t^2)
    (pE : E (2*π) = E 0) (pF : F (2*π) = F 0) (pG : G (2*π) = G 0) :
    ∃ θ θ' : ℝ → ℝ, (∀ t, HasDerivAt θ (θ' t) t) ∧ Continuous θ' ∧ θ (2*π)-θ 0 = 2*π ∧
      ∀ t, ∃ r : ℝ, 0 < r ∧ E t*-sin t+F t*cos t = r*cos (θ t) ∧
        cos t*√(E t*G t-F t^2) = r*sin (θ t) := by
  have eE : Continuous E := continuous_iff_continuousAt.mpr fun s => (dE s).continuousAt
  have eF : Continuous F := continuous_iff_continuousAt.mpr fun s => (dF s).continuousAt
  have eG : Continuous G := continuous_iff_continuousAt.mpr fun s => (dG s).continuousAt
  have pe {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) : 0 < blend 1 E s t := by
    unfold blend
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; norm_num
    · have := mul_pos h (posE t); linarith [hs.2]
  have pd {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
      0 < blend 1 E s t*blend 1 G s t-blend 0 F s t^2 := by
    have id : blend 1 E s t*blend 1 G s t-blend 0 F s t^2 =
        (1-s)^2+s*(1-s)*(E t+G t)+s^2*(E t*G t-F t^2) := by unfold blend; ring
    rw [id]
    have a := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (add_pos (posE t) (posG t)).le
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; norm_num
    · have := mul_pos (pow_pos h 2) (pos t); nlinarith [sq_nonneg (1-s)]
  have dz {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
      HasDerivAt (Z E F G s) (Z' E F G E' F' G' s t) t :=
    vel_deriv (((dE t).const_mul s).const_add _) (((dF t).const_mul s).const_add _)
      (((dG t).const_mul s).const_add _) (pd hs t)
  have nz {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) : Z E F G s t ≠ 0 := vel_ne (pe hs t) (pd hs t)
  let I := Icc (0:ℝ) 1
  have bl {A : ℝ → ℝ} (a : ℝ) (hA : Continuous A) : Continuous fun p : I × ℝ => blend a A p.1 p.2 := by
    unfold blend; fun_prop
  have b1 := bl 1 eE
  have b2 := bl 0 eF
  have b3 := bl 1 eG
  have s1 : Continuous fun p : I × ℝ => (p.1:ℝ)*E' p.2 := by fun_prop
  have s2 : Continuous fun p : I × ℝ => (p.1:ℝ)*F' p.2 := by fun_prop
  have s3 : Continuous fun p : I × ℝ => (p.1:ℝ)*G' p.2 := by fun_prop
  have cz : Continuous fun p : I × ℝ => Z E F G p.1 p.2 := vel_cont b1 b2 b3 continuous_snd
  have cz' : Continuous fun p : I × ℝ => Z' E F G E' F' G' p.1 p.2 :=
    vel'_cont b1 b2 b3 s1 s2 s3 continuous_snd fun p => pd p.1.2 p.2
  have slice (s : I) : Continuous (Z' E F G E' F' G' s) :=
    Continuous.comp (g := fun p : I × ℝ => Z' E F G E' F' G' p.1 p.2) (f := fun t : ℝ => (s,t))
      cz' (by fun_prop)
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have closed (s : I) : Z E F G s (2*π) = Z E F G s 0 := by
    unfold Z blend; rw [pE,pF,pG]; simp [vel]
  have hom : (∫ t in (0:ℝ)..2*π, Z' E F G E' F' G' (1:I) t/Z E F G (1:I) t).im =
      (∫ t in (0:ℝ)..2*π, Z' E F G E' F' G' (0:I) t/Z E F G (0:I) t).im :=
    homotopy (z := fun s : I => Z E F G s) (z' := fun s : I => Z' E F G E' F' G' s)
      (fun s t => dz s.2 t) cz cz' (fun s t => nz s.2 t) closed
  have J0 : ∀ t, Z' E F G E' F' G' 0 t/Z E F G 0 t = Complex.I := by
    intro t
    rw [div_eq_iff (nz (by simp) t)]
    apply Complex.ext <;> simp [Z,Z',vel,vel',blend]
  have J1 : (∫ t in (0:ℝ)..2*π, Z' E F G E' F' G' 1 t/Z E F G 1 t).im = 2*π := by
    refine hom.trans ?_
    change (∫ t in (0:ℝ)..2*π, Z' E F G E' F' G' 0 t/Z E F G 0 t).im = 2*π
    simp only [J0]
    simp
  let q (t : ℝ) : ℂ := Z' E F G E' F' G' 1 t/Z E F G 1 t
  have cq1 : Continuous q := (slice ⟨1,one⟩).div
    (Continuous.comp (g := fun p : I × ℝ => Z E F G p.1 p.2) (f := fun t : ℝ => ((⟨1,one⟩ : I),t))
      cz (by fun_prop)) (nz one)
  let Λ (t : ℝ) : ℂ := ∫ s in (0:ℝ)..t, q s
  have dΛ (t : ℝ) : HasDerivAt Λ (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (cq1.intervalIntegrable _ _)
      (cq1.stronglyMeasurableAtFilter _ _) cq1.continuousAt
  refine ⟨fun t => (Z E F G 1 0).arg+(Λ t).im,fun t => (q t).im,fun t => ?_,
    Complex.continuous_im.comp cq1,?_,fun t => ?_⟩
  · exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (dΛ t))).const_add _
  · have : (Λ (2*π)).im = 2*π := J1
    have h0 : Λ 0 = 0 := intervalIntegral.integral_same
    simp only [this,h0,Complex.zero_im]; ring
  · have h := logarithm (dz one) (slice ⟨1,one⟩) (nz one) t
    change Z E F G 1 t = Z E F G 1 0*Complex.exp (Λ t) at h
    have nz0 := norm_pos_iff.mpr (nz one 0)
    refine ⟨‖Z E F G 1 0‖*rexp (Λ t).re,mul_pos nz0 (exp_pos _),?_⟩
    have h2 : Z E F G 1 t = (‖Z E F G 1 0‖*rexp (Λ t).re : ℝ)*Complex.exp (((Z E F G 1 0).arg+(Λ t).im : ℝ)*Complex.I) := by
      have ex : Complex.exp (Λ t) = Complex.exp (Λ t).re * Complex.exp ((Λ t).im*Complex.I) := by
        rw [← Complex.exp_add,Complex.re_add_im]
      rw [h,ex]
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (Z E F G 1 0)]
      push_cast
      rw [add_mul,Complex.exp_add]
      ring
    have v : Z E F G 1 t = vel (E t) (F t) (G t) t := by simp [Z,blend]
    rw [v] at h2
    have r1 := congrArg Complex.re h2
    have r2 := congrArg Complex.im h2
    rw [Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re] at r1
    rw [Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im] at r2
    exact ⟨r1,r2⟩

end
end Arche.Lessons.Surfaces.Disc
