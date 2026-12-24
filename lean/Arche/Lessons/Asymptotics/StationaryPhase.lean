import Mathlib
import Arche.Lessons.Asymptotics.SquarePhase

open MeasureTheory Complex Filter Topology Set Asymptotics
open scoped Real ContDiff

namespace Arche.Lessons.Asymptotics.StationaryPhase
noncomputable section

variable {φ : ℝ → ℝ} {g : ℝ → ℂ} {A B c : ℝ}

/-! ### Step 1: no stationary point -/

lemma unitPhase (l x : ℝ) : ‖exp (I*l*x)‖ = 1 := by
  rw [show I*l*x = ((l*x : ℝ):ℂ)*I by push_cast; ring, norm_exp_ofReal_mul_I]

/-- ana.asymptotics.stationary-phase.proof, step 1. The quotient of `g` by the derivative of the
phase is smooth, and one integration by parts gains `1/λ`. -/
theorem withoutStationary (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (supp : ∀ t ∉ Icc A B, g t = 0) (near : ∀ t, deriv φ t = 0 → ∀ᶠ s in 𝓝 t, g s = 0) :
    (fun l : ℝ => ∫ t : ℝ, g t * exp (I*l*φ t)) =O[atTop] (fun l => 1/l) := by
  have hd : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  let q := fun t : ℝ => g t / ((deriv φ t : ℝ) : ℂ)
  have cq : ContDiff ℝ ∞ q := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases h : deriv φ t = 0
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ((near t h).mono fun s hs => ?_)
      simp [q, hs]
    · have e : q = fun t => g t * (((deriv φ t)⁻¹ : ℝ) : ℂ) := by
        funext t; simp [q, div_eq_mul_inv]
      rw [e]
      exact hg.contDiffAt.mul (ofRealCLM.contDiff.contDiffAt.comp t (hd.contDiffAt.inv h))
  have eq (t : ℝ) : q t * ((deriv φ t : ℝ) : ℂ) = g t := by
    by_cases h : deriv φ t = 0
    · simp [h, (near t h).self_of_nhds]
    · exact div_mul_cancel₀ _ (ofReal_ne_zero.mpr h)
  have cs : HasCompactSupport q :=
    HasCompactSupport.intro (isCompact_Icc (a := A) (b := B)) fun t ht => by simp [q, supp t ht]
  let q' := deriv q
  have cq' : Continuous q' := (contDiff_infty_iff_deriv.mp cq).2.continuous
  have dq (t : ℝ) : HasDerivAt q (q' t) t := ((cq.differentiable (by simp)) t).hasDerivAt
  have cp (l : ℝ) : Continuous fun t : ℝ => exp (I*l*φ t) := by
    have := hφ.continuous
    fun_prop
  have parts (l : ℝ) (hl : 0 < l) : (∫ t : ℝ, g t * exp (I*l*φ t)) =
      -(1/(I*l)) * ∫ t, q' t * exp (I*l*φ t) := by
    have hc : (l:ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    have dv (t : ℝ) : HasDerivAt (fun t : ℝ => 1/(I*l) * exp (I*l*φ t))
        (((deriv φ t : ℝ) : ℂ) * exp (I*l*φ t)) t := by
      have h := ((((hφ.differentiable (by simp)) t).hasDerivAt.ofReal_comp.const_mul
        (I*l)).cexp).const_mul (1/(I*l))
      convert h using 1
      field_simp
    have cd : Continuous fun t : ℝ => ((deriv φ t : ℝ) : ℂ) := continuous_ofReal.comp hd.continuous
    have k := integral_mul_deriv_eq_deriv_mul_of_integrable (u := q) (u' := q')
      (fun t _ => dq t) (fun t _ => dv t)
      ((cq.continuous.mul (cd.mul (cp l))).integrable_of_hasCompactSupport cs.mul_right)
      ((cq'.mul (continuous_const.mul (cp l))).integrable_of_hasCompactSupport cs.deriv.mul_right)
      ((cq.continuous.mul (continuous_const.mul (cp l))).integrable_of_hasCompactSupport cs.mul_right)
    rw [← integral_const_mul]
    calc _ = ∫ t, q t * (((deriv φ t : ℝ) : ℂ) * exp (I*l*φ t)) := by
          congr 1; funext t; rw [← mul_assoc, eq]
      _ = _ := k
      _ = _ := by rw [← integral_neg]; congr 1; funext t; ring
  apply IsBigO.of_bound (∫ t, ‖q' t‖)
  filter_upwards [eventually_gt_atTop 0] with l hl
  have k : ‖∫ t, q' t * exp (I*l*φ t)‖ ≤ ∫ t, ‖q' t‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext t
    rw [norm_mul, unitPhase, mul_one]
  rw [parts l hl, norm_mul, norm_neg, norm_div, norm_one, norm_mul, norm_I, one_mul, norm_real,
    Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by positivity : 0 ≤ 1/l), mul_comm]
  exact mul_le_mul_of_nonneg_right k (by positivity)

/-! ### Step 2: the coordinate -/

/-- Taylor's formula with an integral as remainder, at a zero of the derivative. -/
lemma taylor (hφ : ContDiff ℝ ∞ φ) (hc : deriv φ c = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ c = deriv (deriv φ) c / 2 ∧
      ∀ t, φ t - φ c = (t-c)^2 * ψ t := by
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  refine ⟨fun t => ∫ s in (0:ℝ)..1, (1-s) * deriv (deriv φ) (c + s*(t-c)), ?_, ?_, fun t => ?_⟩
  · refine ContDiff.parametric_intervalIntegral
      (f := fun p : ℝ × ℝ => (1-p.2) * deriv (deriv φ) (c + p.2*(p.1-c))) ?_
    exact (contDiff_const.sub contDiff_snd).mul (h2.comp (by fun_prop))
  · have : ∀ s : ℝ, (1-s) * deriv (deriv φ) (c + s*(c-c)) = (1-s) * deriv (deriv φ) c := by
      intro s; rw [sub_self, mul_zero, add_zero]
    simp_rw [this]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num
    ring
  · have line (s : ℝ) : HasDerivAt (fun s => c + s*(t-c)) (t-c) s := by
      simpa using ((hasDerivAt_id s).mul_const (t-c)).const_add c
    have der (s : ℝ) : HasDerivAt
        (fun s => (1-s) * ((t-c) * deriv φ (c + s*(t-c))) + φ (c + s*(t-c)))
        ((t-c)^2 * ((1-s) * deriv (deriv φ) (c + s*(t-c)))) s := by
      have a := (((h1.differentiable (by simp)) (c + s*(t-c))).hasDerivAt.comp s (line s)).const_mul (t-c)
      have b := ((hφ.differentiable (by simp)) (c + s*(t-c))).hasDerivAt.comp s (line s)
      refine (((hasDerivAt_id s).const_sub 1).mul a |>.add b).congr_deriv ?_
      simp only [Function.comp_apply, id]
      ring
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s)
      ((continuous_const.mul ((continuous_const.sub continuous_id).mul
        (h2.continuous.comp (by fun_prop)))).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at e
    rw [e]
    simp [hc]

/-- ana.asymptotics.stationary-phase.proof, step 2. The coordinate `u = (t-c)√|ψ|`, as a smooth
open chart with positive derivative in which the phase is a square. -/
theorem coordinate (hφ : ContDiff ℝ ∞ φ) (hc : deriv φ c = 0) (h2 : deriv (deriv φ) c ≠ 0) :
    ∃ u : OpenPartialHomeomorph ℝ ℝ, c ∈ u.source ∧ u c = 0 ∧
      deriv u c = √(|deriv (deriv φ) c| / 2) ∧
      (∀ t ∈ u.source, ContDiffAt ℝ ∞ u t ∧ 0 < deriv u t ∧
        φ t = φ c + Real.sign (deriv (deriv φ) c) * (u t)^2) := by
  obtain ⟨ψ, sψ, hψ, eψ⟩ := taylor hφ hc
  let e := Real.sign (deriv (deriv φ) c)
  have es : e * deriv (deriv φ) c = |deriv (deriv φ) c| := by
    rcases lt_or_gt_of_ne h2 with h|h
    · simp [e, Real.sign_of_neg h, abs_of_neg h]
    · simp [e, Real.sign_of_pos h, abs_of_pos h]
  have ee : e * e = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ h2 with h|h <;> simp [e, h]
  let v := fun t : ℝ => (t-c) * √(e * ψ t)
  have pos0 : 0 < e * ψ c := by
    rw [hψ, ← mul_div_assoc, es]; have := abs_pos.mpr h2; positivity
  let P := {t : ℝ | 0 < e * ψ t}
  have oP : IsOpen P := isOpen_lt continuous_const (continuous_const.mul sψ.continuous)
  have sv (t) (ht : t ∈ P) : ContDiffAt ℝ ∞ v t :=
    (contDiffAt_id.sub contDiffAt_const).mul
      ((contDiffAt_const.mul sψ.contDiffAt).sqrt (ne_of_gt ht))
  have d0 : HasDerivAt v (√(|deriv (deriv φ) c| / 2)) c := by
    have a := (((contDiffAt_const (c := e)).mul sψ.contDiffAt).sqrt (ne_of_gt pos0)
      |>.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasDerivAt
    have b := ((hasDerivAt_id c).sub_const c).mul a
    simp only [id, sub_self, zero_mul, add_zero, one_mul] at b
    rw [hψ, ← mul_div_assoc, es] at b
    exact b
  have dpos : 0 < √(|deriv (deriv φ) c| / 2) := by
    have := abs_pos.mpr h2; positivity
  have cd : ContinuousOn (deriv v) P := by
    have : ContDiffOn ℝ ∞ v P := fun t ht => (sv t ht).contDiffWithinAt
    exact this.continuousOn_deriv_of_isOpen oP (by simp)
  let W := P ∩ deriv v ⁻¹' Ioi 0
  have oW : IsOpen W := cd.isOpen_inter_preimage oP isOpen_Ioi
  let u₀ := ContDiffAt.toOpenPartialHomeomorph v (n := ∞) (sv c pos0)
    (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ dpos.ne'))
    (d0.hasFDerivAt.congr_fderiv (by ext; simp)) (by simp)
  let u := u₀.restrOpen W oW
  refine ⟨u, ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, pos0, ?_⟩, ?_, ?_, ?_⟩
  · change 0 < deriv v c
    rw [d0.deriv]; exact dpos
  · change (c-c) * √(e * ψ c) = 0
    rw [sub_self, zero_mul]
  · exact d0.deriv
  · intro t ht
    have hW : t ∈ W := ht.2
    refine ⟨sv t hW.1, hW.2, ?_⟩
    change φ t = φ c + e * ((t-c) * √(e * ψ t))^2
    have sq : √(e * ψ t)^2 = e * ψ t := Real.sq_sqrt (le_of_lt hW.1)
    rw [mul_pow, sq]
    linear_combination eψ t - (t-c)^2 * ψ t * ee

/-! ### Step 4: the conclusion -/

/-- ana.asymptotics.stationary-phase.proof, step 4, for the part near `c`: change to the
coordinate `u` and use the integral with a square as its phase. -/
theorem nearStationary (hc2 : deriv (deriv φ) c ≠ 0) (u : OpenPartialHomeomorph ℝ ℝ)
    (hs : c ∈ u.source) (u0 : u c = 0) (du : deriv u c = √(|deriv (deriv φ) c| / 2))
    (hu : ∀ t ∈ u.source, ContDiffAt ℝ ∞ u t ∧ 0 < deriv u t ∧
      φ t = φ c + Real.sign (deriv (deriv φ) c) * (u t)^2)
    (hg : ContDiff ℝ ∞ g) {K : Set ℝ} (hK : IsCompact K) (sub : K ⊆ u.source)
    (supp : ∀ t ∉ K, g t = 0) :
    (fun l : ℝ => (∫ t : ℝ, g t * exp (I*l*φ t)) -
      g c * √(2*π/(l*|deriv (deriv φ) c|)) *
        exp (I*l*φ c + Real.sign (deriv (deriv φ) c)*I*π/4)) =O[atTop] (fun l => 1/l) := by
  set e := Real.sign (deriv (deriv φ) c)
  have he : e = 1 ∨ e = -1 := (Real.sign_apply_eq_of_ne_zero _ hc2).symm
  let d := fun v => (deriv u (u.symm v))⁻¹
  have back (v) (hv : v ∈ u.target) : HasDerivAt u.symm (d v) v := by
    have hm := u.map_target hv
    exact u.hasDerivAt_symm hv (hu _ hm).2.1.ne'
      (((hu _ hm).1.differentiableAt (by simp)).hasDerivAt)
  have smooth (v) (hv : v ∈ u.target) : ContDiffAt ℝ ∞ u.symm v := by
    have hm := u.map_target hv
    exact u.contDiffAt_symm_deriv (hu _ hm).2.1.ne' hv
      (((hu _ hm).1.differentiableAt (by simp)).hasDerivAt) (hu _ hm).1
  classical
  let G := fun v => if v ∈ u.target then (d v : ℂ) * g (u.symm v) else 0
  have compK : IsCompact (u '' K) := hK.image_of_continuousOn (u.continuousOn.mono sub)
  have out (v) (hv : v ∉ u '' K) : G v = 0 := by
    by_cases h : v ∈ u.target
    · have : u.symm v ∉ K := fun k => hv ⟨_, k, u.right_inv h⟩
      simp [G, supp _ this]
    · simp [G, h]
  have sG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases h : v ∈ u.target
    · have nd : (fun w => deriv u.symm w) =ᶠ[𝓝 v] d :=
        Filter.mem_of_superset (u.open_target.mem_nhds h) fun w hw => (back w hw).deriv
      have sd : ContDiffAt ℝ ∞ d v := by
        have : ContDiffOn ℝ ∞ u.symm u.target := fun w hw => (smooth w hw).contDiffWithinAt
        exact (((contDiffOn_infty_iff_deriv_of_isOpen u.open_target).mp this).2.contDiffAt
          (u.open_target.mem_nhds h)).congr_of_eventuallyEq nd.symm
      have : ContDiffAt ℝ ∞ (fun w => (d w : ℂ) * g (u.symm w)) v :=
        (ofRealCLM.contDiff.contDiffAt.comp v sd).mul (hg.contDiffAt.comp v (smooth v h))
      refine this.congr_of_eventuallyEq
        (Filter.mem_of_superset (u.open_target.mem_nhds h) fun w hw => ?_)
      simp [G, show w ∈ u.target from hw]
    · have hn : v ∉ u '' K := by
        rintro ⟨t, ht, rfl⟩; exact h (u.map_source (sub ht))
      exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (compK.isClosed.isOpen_compl.mem_nhds hn) fun w hw => out w hw)
  obtain ⟨M, hM⟩ := compK.isBounded.exists_norm_le
  have far (v : ℝ) (hv : M < |v|) : G v = 0 := out v fun h => hv.not_ge (hM v h)
  have change (l : ℝ) : (∫ t : ℝ, g t * exp (I*l*φ t)) =
      exp (I*l*φ c) * ∫ v : ℝ, G v * exp (e*I*l*v^2) := by
    have k := integral_image_eq_integral_abs_deriv_smul u.open_target.measurableSet
      (fun v hv => (back v hv).hasDerivWithinAt) u.symm.injOn (fun t : ℝ => g t * exp (I*l*φ t))
    rw [u.symm_image_target_eq_source, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by rw [supp t fun k => ht (sub k), zero_mul])] at k
    rw [k, ← integral_const_mul, ← integral_indicator u.open_target.measurableSet]
    congr 1; funext v
    by_cases h : v ∈ u.target
    · have hm := u.map_target h
      rw [indicator_of_mem h, abs_of_pos (inv_pos.mpr (hu _ hm).2.1), (hu _ hm).2.2, u.right_inv h,
        real_smul]
      simp only [G, h, ite_true, d]
      push_cast
      rw [mul_add, exp_add]
      ring_nf
    · simp [G, h]
  have G0 : G 0 = √(2/|deriv (deriv φ) c|) * g c := by
    have ht : (0:ℝ) ∈ u.target := u0 ▸ u.map_source hs
    have hi : u.symm 0 = c := by rw [← u0, u.left_inv hs]
    simp only [G, ht, ite_true, d, hi, du]
    rw [← Real.sqrt_inv, inv_div]
  have main := SquarePhase.square he sG far
  have bd : (fun l : ℝ => exp (I*l*φ c)) =O[atTop] (fun _ => (1:ℝ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun l => by rw [unitPhase]; simp)
  refine ((bd.mul main).congr' ?_ (Eventually.of_forall fun l => one_mul _))
  filter_upwards [eventually_gt_atTop 0] with l hl
  have ha := abs_pos.mpr hc2
  have rt : √(2*π/(l*|deriv (deriv φ) c|)) = √(2/|deriv (deriv φ) c|) * √(π/l) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  rw [change, G0, rt, exp_add]
  push_cast
  ring_nf

/-- ana.asymptotics.stationary-phase.proof. The whole statement; the bounded interval outside
which `g` is zero is closed. -/
theorem stationaryPhase (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (supp : ∀ t ∉ Icc A B, g t = 0) :
    (∀ c ∈ Icc A B, (∀ t ∈ Icc A B, deriv φ t = 0 ↔ t = c) → deriv (deriv φ) c ≠ 0 →
      (fun l : ℝ => (∫ t : ℝ, g t * exp (I*l*φ t)) -
        g c * √(2*π/(l*|deriv (deriv φ) c|)) *
          exp (I*l*φ c + Real.sign (deriv (deriv φ) c)*I*π/4)) =O[atTop] (fun l => 1/l)) ∧
    ((∀ t ∈ Icc A B, deriv φ t ≠ 0) →
      (fun l : ℝ => ∫ t : ℝ, g t * exp (I*l*φ t)) =O[atTop] (fun l => 1/l)) := by
  have outside (t) (ht : t ∉ Icc A B) : ∀ᶠ s in 𝓝 t, g s = 0 :=
    Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds ht) fun s hs => supp s hs
  constructor
  · intro c hc uniq h2
    obtain ⟨u, hs, u0, du, hu⟩ := coordinate hφ ((uniq c hc).mpr rfl) h2
    obtain ⟨r, hr, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (u.open_source.mem_nhds hs)
    let f : ContDiffBump c := ⟨r/2, r, by positivity, by linarith⟩
    have sf : ContDiff ℝ ∞ (fun t => (f t : ℂ)) := ofRealCLM.contDiff.comp f.contDiff
    let g₁ := fun t => (f t : ℂ) * g t
    let g₂ := fun t => (1 - (f t : ℂ)) * g t
    have s1 : ContDiff ℝ ∞ g₁ := sf.mul hg
    have s2 : ContDiff ℝ ∞ g₂ := (contDiff_const.sub sf).mul hg
    have first := nearStationary h2 u hs u0 du hu s1 (isCompact_closedBall c r) ball (fun t ht => by
      have : f t = 0 := f.zero_of_le_dist (by
        rw [Metric.mem_closedBall, not_le] at ht; exact ht.le)
      simp [g₁, this])
    have second := withoutStationary (A := A) (B := B) hφ s2 (fun t ht => by simp [g₂, supp t ht])
      (fun t ht => by
        by_cases h : t ∈ Icc A B
        · rw [(uniq t h).mp ht]
          filter_upwards [f.eventuallyEq_one] with s hs
          simp [g₂, hs]
        · exact (outside t h).mono fun s hs => by simp [g₂, hs])
    refine (first.add second).congr_left fun l => ?_
    have int {h : ℝ → ℂ} (ch : Continuous h) (sh : ∀ t ∉ Icc A B, h t = 0) :
        Integrable fun t : ℝ => h t * exp (I*l*φ t) := by
      have := hφ.continuous
      exact (ch.mul (by fun_prop)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro isCompact_Icc fun t ht => by
          change h t * _ = 0
          rw [sh t ht, zero_mul])
    have split : (∫ t : ℝ, g t * exp (I*l*φ t)) =
        (∫ t : ℝ, g₁ t * exp (I*l*φ t)) + ∫ t : ℝ, g₂ t * exp (I*l*φ t) := by
      rw [← integral_add (int s1.continuous fun t ht => by simp [g₁, supp t ht])
        (int s2.continuous fun t ht => by simp [g₂, supp t ht])]
      congr 1; funext t
      simp only [g₁, g₂]
      ring
    have one : g₁ c = g c := by simp [g₁, f.eventuallyEq_one.self_of_nhds]
    rw [split, one]
    ring
  · intro h
    refine withoutStationary hφ hg supp fun t ht => outside t fun k => h t k ht

end
end Arche.Lessons.Asymptotics.StationaryPhase
