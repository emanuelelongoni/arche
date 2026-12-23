import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # The first variation of the length

Steps 2 and 3 of `geo.surfaces.geodesics.proof` for a chart on the whole plane and a curve on the
whole line. `Geodesics.lean` constructs such extensions from a patch and a curve on `[a,b]`. -/

noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace Arche.Lessons.Surfaces.FirstVariation

abbrev U := ℝ × ℝ
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma normDerivative {f : ℝ → V} {v : V} {s : ℝ}
    (d : HasDerivAt f v s) (h : 0 < ‖f s‖) :
    HasDerivAt (fun r => ‖f r‖) (⟪f s,v⟫/‖f s‖) s := by
  have e := d.norm_sq.sqrt (pow_ne_zero 2 h.ne')
  simpa [Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)] using e

variable {a b : ℝ}

set_option maxHeartbeats 600000 in
lemma lengthDerivative (W D : ℝ → ℝ → V)
    (cw : Continuous (Function.uncurry W)) (cd : Continuous (Function.uncurry D))
    (diff : ∀ s t, HasDerivAt (fun r => W r t) (D s t) s)
    (pos : ∀ t ∈ uIcc a b, 0 < ‖W 0 t‖) :
    HasDerivAt (fun s => ∫ t in a..b, ‖W s t‖)
      (∫ t in a..b, ⟪W 0 t,D 0 t⟫/‖W 0 t‖) 0 := by
  let Q (s t : ℝ) := ⟪W s t,D s t⟫/‖W s t‖
  have c (s : ℝ) : Continuous (W s) := cw.comp (continuous_const.prodMk continuous_id)
  have cq (t) (ht : t ∈ uIcc a b) : ContinuousAt (Function.uncurry Q) (0,t) :=
    (cw.continuousAt.inner (𝕜 := ℝ) cd.continuousAt).div cw.continuousAt.norm (pos t ht).ne'
  have c0 : ContinuousOn (Q 0) (uIcc a b) :=
    fun t ht => ((cq t ht).comp (f := fun x => ((0:ℝ),x))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn c0
  have uniform : ∀ᶠ s in 𝓝 (0:ℝ), ∀ t ∈ uIcc a b, 0 < ‖W s t‖ ∧ ‖Q s t‖ < C+1 := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t ht
    exact (cw.continuousAt.norm.eventually (lt_mem_nhds (pos t ht))).and
      ((cq t ht).norm.eventually (gt_mem_nhds (lt_add_of_le_of_pos (hC t ht) zero_lt_one)))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => ‖W s t‖) (F' := Q) (bound := fun _ => C+1) uniform
    (.of_forall fun s => (c s).norm.aestronglyMeasurable)
    ((c 0).norm.intervalIntegrable a b) ?_ ?_ intervalIntegrable_const ?_).2
  · exact (c0.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact .of_forall fun t ht _ hs => (hs t (uIoc_subset_uIcc ht)).2.le
  · exact .of_forall fun t ht s hs => normDerivative (diff s t) (hs t (uIoc_subset_uIcc ht)).1

set_option maxHeartbeats 600000 in
/-- geo.surfaces.geodesics.proof, step 2 for a variation velocity W with
parameter derivative D and variation field Y. -/
theorem firstVariation (W D : ℝ → ℝ → V) (Y : ℝ → V) (ρ : ℝ)
    (cw : Continuous (Function.uncurry W)) (cd : Continuous (Function.uncurry D))
    (diff : ∀ s t, HasDerivAt (fun r => W r t) (D s t) s)
    (dv : Differentiable ℝ (W 0)) (ca : Continuous (deriv (W 0)))
    (dy : ∀ t, HasDerivAt Y (D 0 t) t)
    (fixed : Y a = 0 ∧ Y b = 0) (hp : 0 < ρ)
    (unit : ∀ t ∈ uIcc a b, ‖W 0 t‖ = ρ) :
    HasDerivAt (fun s => ∫ t in a..b, ‖W s t‖)
      (-(∫ t in a..b, ⟪deriv (W 0) t,Y t⟫)/ρ) 0 := by
  have d := lengthDerivative (a := a) (b := b) W D cw cd diff
    (fun t ht => hp.trans_eq (unit t ht).symm)
  have cy : Continuous Y := continuous_iff_continuousAt.mpr fun t => (dy t).continuousAt
  have cD : Continuous (D 0) := cd.comp (continuous_const.prodMk continuous_id)
  have i := (dv.continuous.inner (𝕜 := ℝ) cD).intervalIntegrable (μ := volume) a b
  have j := (ca.inner (𝕜 := ℝ) cy).intervalIntegrable (μ := volume) a b
  have parts := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (dv t).hasDerivAt.inner ℝ (dy t)) (i.add j)
  rw [intervalIntegral.integral_add i j,fixed.1,fixed.2,inner_zero_right,inner_zero_right] at parts
  convert d using 1
  rw [intervalIntegral.integral_congr (f := fun t => ⟪W 0 t,D 0 t⟫/‖W 0 t‖) (g := fun t => ⟪W 0 t,D 0 t⟫/ρ)
    (fun t ht => by simp only [unit t ht]), intervalIntegral.integral_div]
  congr 1
  linarith

/-- geo.surfaces.geodesics.proof, step 3. Use a constant coordinate direction
with positive pairing at t₀, cut off by a smooth bump. -/
theorem push (f : ℝ → ℝ) (cf : Continuous f) {t : ℝ} (ht : t ∈ Ioo a b)
    (pos : 0 < f t) :
    ∃ h : ℝ → ℝ, ContDiff ℝ 2 h ∧ h a = 0 ∧ h b = 0 ∧
      0 < ∫ s in a..b, f s*h s := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds ht) (cf.continuousAt.eventually (lt_mem_nhds pos)))
  let h : ContDiffBump t := ⟨r/2,r,by positivity,by linarith⟩
  have sup (s : ℝ) (hs : h s ≠ 0) : s ∈ Ioo a b ∧ 0 < f s := by
    have e : s ∈ Function.support h := hs
    rw [h.support_eq] at e
    exact sub e
  have nn (s : ℝ) : 0 ≤ f s*h s := by
    by_cases e : h s = 0
    · simp [e]
    exact mul_nonneg (sup s e).2.le h.nonneg
  refine ⟨h,h.contDiff,by by_contra e; exact lt_irrefl a (sup a e).1.1,
    by by_contra e; exact lt_irrefl b (sup b e).1.2,?_⟩
  have one : h t = 1 := h.eventuallyEq_one.self_of_nhds
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (ht.1.trans ht.2) (continuousOn_const (c := (0:ℝ))) (cf.mul h.continuous).continuousOn
    (fun s _ => nn s) ⟨t,⟨ht.1.le,ht.2.le⟩,by simpa [one] using pos⟩
  simpa using lt

def length (γ : ℝ → V) (a b : ℝ) := ∫ t in a..b, ‖deriv γ t‖

set_option maxHeartbeats 800000 in
/-- geo.surfaces.geodesics.proof, step 2. Commute mixed derivatives of a C² variation. -/
theorem vary (F : U → V) (smooth : ContDiff ℝ 2 F)
    (fixed : ∀ s, F (s,a) = F (0,a) ∧ F (s,b) = F (0,b))
    (ρ : ℝ) (hp : 0 < ρ)
    (unit : ∀ t ∈ uIcc a b, ‖deriv (fun y => F (0,y)) t‖ = ρ) :
    HasDerivAt (fun s => length (fun y => F (s,y)) a b)
      (-(∫ t in a..b, ⟪deriv (deriv (fun y => F (0,y))) t,
        deriv (fun s => F (s,t)) 0⟫)/ρ) 0 := by
  let L := fderiv ℝ F
  let W (s t : ℝ) := L (s,t) (0,1)
  let D (s t : ℝ) := fderiv ℝ L (s,t) (1,0) (0,1)
  let Y (t : ℝ) := L (0,t) (1,0)
  have cl : ContDiff ℝ 1 L := smooth.fderiv_right (by norm_num)
  have c2 := cl.continuous_fderiv (by norm_num)
  have dl := cl.differentiable one_ne_zero
  have df := smooth.differentiable (by norm_num)
  have ds (s t : ℝ) := (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)
  have dt (s t : ℝ) := (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
  have vel (s : ℝ) : deriv (fun y => F (s,y)) = W s := by
    funext t
    exact ((df (s,t)).hasFDerivAt.comp_hasDerivAt t (dt s t)).deriv
  have side (t : ℝ) : deriv (fun s => F (s,t)) 0 = Y t :=
    ((df (0,t)).hasFDerivAt.comp_hasDerivAt 0 (ds 0 t)).deriv
  have mix (s t : ℝ) : HasDerivAt (fun r => W r t) (D s t) s := by
    have d := ((dl (s,t)).hasFDerivAt.comp_hasDerivAt s (ds s t)).clm_apply
      (hasDerivAt_const s ((0,1) : U))
    simpa [W,D,Function.comp_def] using d
  have dy (t) : HasDerivAt Y (D 0 t) t := by
    have d := ((dl (0,t)).hasFDerivAt.comp_hasDerivAt t (dt 0 t)).clm_apply
      (hasDerivAt_const t ((1,0) : U))
    have sym := smooth.contDiffAt (x := ((0,t) : U)) |>.isSymmSndFDerivAt (by norm_num)
    have e : D 0 t = fderiv ℝ L (0,t) (0,1) (1,0) := sym _ _
    rw [e]
    simpa [Y,Function.comp_def] using d
  have ends : Y a = 0 ∧ Y b = 0 := by
    rw [← side,← side,show (fun s => F (s,a)) = fun _ => F (0,a) from funext fun s => (fixed s).1,
      show (fun s => F (s,b)) = fun _ => F (0,b) from funext fun s => (fixed s).2]
    simp
  have cv : ContDiff ℝ 1 (W 0) := by unfold W; fun_prop
  unfold length
  simp_rw [vel,side]
  rw [vel] at unit
  apply firstVariation W D Y ρ _ _ mix (cv.differentiable one_ne_zero)
    (cv.continuous_deriv le_rfl) dy ends hp unit
  · exact cl.continuous.clm_apply continuous_const
  · exact (c2.clm_apply continuous_const).clm_apply continuous_const

set_option maxHeartbeats 800000 in
/-- geo.surfaces.geodesics.proof, step 3. A shortest curve has no tangential
acceleration, using a smooth extension of the chart and curve. -/
theorem shortest (X : U → V) (c : ℝ → U) (x : ContDiff ℝ 2 X) (cc : ContDiff ℝ 2 c)
    (Ω : Set U) (op : IsOpen Ω) (inside : ∀ t ∈ Icc a b, c t ∈ Ω)
    (ρ ε : ℝ) (hp : 0 < ρ) (he : 0 < ε) (hab : a < b)
    (unit : ∀ t ∈ Icc a b, ‖deriv (X ∘ c) t‖ = ρ)
    (minim : ∀ y : ℝ → U, ContDiff ℝ 2 y → y a = c a → y b = c b →
      (∀ t ∈ Icc a b, y t ∈ Ω ∧ ‖y t - c t‖ < ε) →
      length (X ∘ c) a b ≤ length (X ∘ y) a b) :
    ∀ t ∈ Icc a b, ∀ w : U, ⟪deriv (deriv (X ∘ c)) t,fderiv ℝ X (c t) w⟫ = 0 := by
  let A := deriv (deriv (X ∘ c))
  have ca : Continuous A := (ContDiff.deriv' (n := 1) ((x.comp cc).of_le (by norm_num))).continuous_deriv le_rfl
  have cx := x.continuous_fderiv (by norm_num)
  let f (w : U) (t : ℝ) := ⟪A t,fderiv ℝ X (c t) w⟫
  have cf (w) : Continuous (f w) := ca.inner ((cx.comp cc.continuous).clm_apply continuous_const)
  have nonpos (t) (ht : t ∈ Ioo a b) (w : U) : f w t ≤ 0 := by
    by_contra! h
    obtain ⟨g,cg,ga,gb,gi⟩ := push _ (cf w) ht h
    let y (s t : ℝ) := c t + (s*g t) • w
    let F (z : U) := X (y z.1 z.2)
    have smooth : ContDiff ℝ 2 F := by unfold F y; fun_prop
    have ends (s) : F (s,a) = F (0,a) ∧ F (s,b) = F (0,b) := by simp [F,y,ga,gb]
    have base : (fun t => F (0,t)) = X ∘ c := by ext t; simp [F,y]
    have speed0 : ∀ t ∈ uIcc a b, ‖deriv (fun t => F (0,t)) t‖ = ρ := by
      rw [base,uIcc_of_le hab.le]
      exact unit
    have d := vary F smooth ends ρ hp speed0
    have admissible : ∀ᶠ s in 𝓝 (0:ℝ), ∀ t ∈ Icc a b, y s t ∈ Ω ∧ ‖y s t-c t‖ < ε := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      have cy : Continuous (Function.uncurry y) := by unfold Function.uncurry y; fun_prop
      have lhs : Function.uncurry y (0,t) ∈ Ω := by simpa [y] using inside t ht
      have rhs : ‖Function.uncurry y (0,t)-c t‖ < ε := by simpa [y] using he
      exact (cy.continuousAt.eventually (op.mem_nhds lhs)).and
        ((cy.sub (cc.continuous.comp continuous_snd)).norm.continuousAt.eventually (gt_mem_nhds rhs))
    have m : IsLocalMin (fun s => length (fun t => F (s,t)) a b) 0 := by
      filter_upwards [admissible] with s hs
      change length (fun t => F (0,t)) a b ≤ _
      rw [base]
      exact minim (y s) (by unfold y; fun_prop) (by simp [y,ga]) (by simp [y,gb]) hs
    have z := m.hasDerivAt_eq_zero d
    have side (u) : deriv (fun s => F (s,u)) 0 = g u • fderiv ℝ X (c u) w := by
      have dy : HasDerivAt (fun s => y s u) (g u • w) 0 := by
        simpa [y] using ((((hasDerivAt_id' (0:ℝ)).mul_const (g u)).smul_const w).const_add (c u))
      have e := (((x.differentiable (by norm_num)) (y 0 u)).hasFDerivAt.comp_hasDerivAt 0 dy).deriv
      simpa [F,y,Function.comp_def] using e
    simp_rw [base,side,real_inner_smul_right,mul_comm (g _)] at z
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos gi) hp).ne z
  intro t ht w
  have eq : EqOn (f w) (fun _ => 0) (Ioo a b) := by
    intro s hs
    exact le_antisymm (nonpos s hs w) (by simpa [f] using nonpos s hs (-w))
  exact eq.closure (cf w) continuous_const (by rwa [closure_Ioo hab.ne])

end Arche.Lessons.Surfaces.FirstVariation
