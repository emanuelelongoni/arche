import Arche.Lessons.Forms.Poincare
noncomputable section
open Set MeasureTheory Complex ContinuousAlternatingMap Arche.Lessons.Forms.Poincare
open scoped ContDiff Real Topology
namespace Arche.Lessons.Forms.Winding

abbrev Form := ℂ → A ℂ 1
abbrev P : ℂ := 2 * π * I
def L : ℂ →L[ℝ] ℝ := (2*π)⁻¹ • imCLM
def iso := ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)
def M : ℂ →L[ℝ] A ℂ 1 :=
  iso.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ) L).comp (ContinuousLinearMap.mul ℝ ℂ))
def angle : Form := fun z => M z⁻¹
def atV (W : Form) (z v : ℂ) := W z (fun _ => v)

/-- ana.forms.winding.proof. Cartesian expression for the angular form. -/
lemma angular (z v : ℂ) : atV angle z v = (z.re*v.im-z.im*v.re)/(2*π*(z.re^2+z.im^2)) := by
  change (2*π)⁻¹ * (z⁻¹ * v).im = _
  rw [mul_comm z⁻¹,← div_eq_mul_inv,div_im,normSq_apply,div_mul_eq_div_div]
  ring

lemma regular (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ angle z := by
  exact (cs (F := ℂ) (G := A ℂ 1) M).contDiffAt.comp z
    (show ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) z by fun_prop)

lemma closed (z : ℂ) (hz : z ≠ 0) : extDeriv angle z = 0 := by
  let f := fun y : ℂ => L (Complex.log (y / z))
  have mem : z / z ∈ slitPlane := by rw [div_self hz]; exact one_mem_slitPlane
  have sm : ContDiffAt ℝ ∞ f z := L.contDiff.contDiffAt.comp z
    (((Complex.contDiffAt_log mem (n := ∞)).comp z
      (f := fun y => y / z) (by fun_prop)).restrict_scalars ℝ)
  let C := constOfIsEmptyLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ) (ι := Fin 0)
  have he : angle =ᶠ[𝓝 z] extDeriv (fun y => C (f y)) := by
    have q : ContinuousAt (fun y : ℂ => y / z) z := by fun_prop
    filter_upwards [q.eventually (isOpen_slitPlane.mem_nhds mem), isClosed_singleton.isOpen_compl.mem_nhds
      (show z ∈ ({0} : Set ℂ)ᶜ from hz)] with y hy hn
    have d := ((hasDerivAt_id' y).div_const z).clog hy
    rw [show 1 / z / (y / z) = y⁻¹ by field_simp [show y ≠ 0 from hn]] at d
    have dh : HasFDerivAt f _ y := L.hasFDerivAt.comp y (d.hasFDerivAt.restrictScalars ℝ)
    change angle y = extDeriv (fun u => constOfIsEmpty ℝ ℂ (Fin 0) (f u)) y
    rw [extDeriv_constOfIsEmpty,dh.fderiv]
    ext v
    change L (y⁻¹ * v 0) = L (v 0 * y⁻¹)
    rw [mul_comm]
  rw [he.extDeriv_eq]
  exact extDeriv_extDeriv_apply (C.contDiff.contDiffAt.comp z sm) (by simp)

def circle (s : ℝ) := cexp (s * P)
def period (W : Form) := ∫ t in (0:ℝ)..1, atV W (circle t) (circle t * P)

/-- ana.forms.winding.proof. Normalization on the positively oriented circle. -/
lemma unitPeriod : period angle = 1 := by
  have h (t : ℝ) : atV angle (circle t) (circle t * P) = 1 := by
    change L ((circle t)⁻¹ * (circle t * P)) = 1
    rw [inv_mul_cancel_left₀ (show circle t ≠ 0 from exp_ne_zero _)]
    simp [L,P]
    field_simp
  simp [period,h]

def back (W : Form) (z : ℂ) :=
  (W (cexp z)).compContinuousLinearMap (fderiv ℝ cexp z)

lemma expD (z v : ℂ) : fderiv ℝ cexp z v = v * cexp z :=
  congrArg (fun T : ℂ →L[ℝ] ℂ => T v)
    (((Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ).fderiv)

lemma regularBack (W : Form) (hw : ∀ z ≠ 0, ContDiffAt ℝ ∞ W z) :
    ContDiff ℝ ∞ (back W) := by
  let i := iso.toContinuousLinearEquiv
  have e : back W = fun z =>
      i (((i.symm (W (cexp z))).comp (fderiv ℝ cexp z))) := by
    funext z
    ext v
    change W (cexp z) (fderiv ℝ cexp z ∘ v) = W (cexp z) (fun _ => fderiv ℝ cexp z (v 0))
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  rw [e,contDiff_iff_contDiffAt]
  intro z
  have h : ContDiffAt ℝ ∞ (fun z => W (cexp z)) z :=
    (hw _ (exp_ne_zero z)).comp z Complex.contDiff_exp.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ cexp) z :=
    (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).contDiffAt.fderiv_right (by simp)
  exact i.contDiff.contDiffAt.comp z ((i.symm.contDiff.contDiffAt.comp z h).clm_comp hd)

lemma primitive (W : Form) (hw : ∀ z ≠ 0, ContDiffAt ℝ ∞ W z)
    (hc : ∀ z ≠ 0, extDeriv W z = 0) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z v, fderiv ℝ g z v = atV W (cexp z) (v * cexp z) := by
  have h := regularBack W hw
  have d : EqOn (extDeriv (back W)) 0 univ := by
    intro z _
    rw [show extDeriv (back W) z = _ from extDeriv_pullback
      ((hw _ (exp_ne_zero z)).differentiableAt (by simp))
      (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).contDiffAt (by simp),hc _ (exp_ne_zero z)]
    rfl
  obtain ⟨hs,_,he⟩ := poincare isOpen_univ (fun _ _ _ _ => mem_univ _) _ h.contDiffOn
  let a := fun _ : Fin 0 => (0 : ℂ)
  let ev : A ℂ 0 →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ ℂ ℝ a
  refine ⟨ev ∘ K (back W), ev.contDiff.comp (contDiffOn_univ.mp hs),?_⟩
  intro z v
  have q := extDeriv_apply (((contDiffOn_univ.mp hs).differentiable (by simp)) z) (fun _ => v)
  rw [he d (mem_univ z),Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul] at q
  have eq : (0 : Fin 1).removeNth (fun _ => v) = a := Subsingleton.elim _ _
  rw [eq] at q
  rw [← expD]
  exact q.symm


set_option maxHeartbeats 600000 in
lemma along (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) :
    (∫ t in (0:ℝ)..1, fderiv ℝ g (t * P) P) = g P - g 0 := by
  have h (t : ℝ) : HasDerivAt (fun s : ℝ => g (s * P)) (fderiv ℝ g (t * P) P) t := by
    have d := (hasDerivAt_id' t).ofReal_comp.mul_const P
    simp only [ofReal_one,one_mul] at d
    exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t d
  have c : Continuous (fun t : ℝ => fderiv ℝ g (t * P) P) :=
    ((hg.continuous_fderiv (by simp)).comp (Complex.continuous_ofReal.mul continuous_const)).clm_apply
      continuous_const
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => h t) (c.intervalIntegrable _ _)

lemma periodic (W : Form) (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g)
    (dg : ∀ z v, fderiv ℝ g z v = atV W (cexp z) (v * cexp z))
    (h : period W = 0) : Function.Periodic g P := by
  have eq (z : ℂ) : fderiv ℝ g (z+P) = fderiv ℝ g z := by
    ext v
    rw [dg,dg,exp_periodic z]
  have d (z : ℂ) : HasFDerivAt (fun u => g (u+P) - g u) (0 : ℂ →L[ℝ] ℝ) z := by
    have q := hg.differentiable (by simp)
    have a := ((q (z+P)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const P)).sub
      (q z).hasFDerivAt
    rw [eq] at a
    simp [Function.comp_def] at a
    exact a
  have e : g P - g 0 = 0 := by
    refine (along g hg).symm.trans (Eq.trans ?_ h)
    simp only [period,circle,dg,mul_comm P]
  intro z
  have q := is_const_of_fderiv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).fderiv) z 0
  exact sub_eq_zero.mp (by simpa only [zero_add,e] using q)

lemma descend (W : Form) (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g)
    (dg : ∀ z v, fderiv ℝ g z v = atV W (cexp z) (v * cexp z))
    (per : Function.Periodic g P) :
    ∃ f : ℂ → ℝ, (∀ z ≠ 0, ContDiffAt ℝ ∞ f z) ∧
      ∀ z ≠ 0, ∀ v, fderiv ℝ f z v = atV W z v := by
  let f := g ∘ Complex.log
  have factor (w : ℂ) : f (cexp w) = g w := by
    obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp (exp_log (exp_ne_zero w))
    unfold f
    rw [Function.comp_apply,hk]
    simpa [zsmul_eq_mul] using per.zsmul k w
  have sm (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ f z := by
    let l := fun y => Complex.log (y / z) + Complex.log z
    have c : ContDiffAt ℂ ∞ l z := by
      have u : z / z ∈ slitPlane := by rw [div_self hz]; exact one_mem_slitPlane
      exact ((Complex.contDiffAt_log u).comp z (f := fun y => y / z) (by fun_prop)).add contDiffAt_const
    apply (hg.contDiffAt.comp z (c.restrict_scalars ℝ)).congr_of_eventuallyEq
    filter_upwards [(isClosed_singleton (x := (0:ℂ))).isOpen_compl.mem_nhds hz] with y hy
    have q : cexp (l y) = y := by
      unfold l
      rw [exp_add,exp_log (div_ne_zero hy hz),exp_log hz,div_mul_cancel₀ _ hz]
    exact (congrArg f q.symm).trans (factor _)
  refine ⟨f,sm,?_⟩
  intro z hz v
  have h := ((sm _ (exp_ne_zero (Complex.log z))).differentiableAt (by simp)).hasFDerivAt.comp
    (Complex.log z) ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ)
  rw [show f ∘ cexp = g from funext factor] at h
  have he := dg (Complex.log z) (v/z)
  rw [h.fderiv,exp_log hz,div_mul_cancel₀ _ hz] at he
  change fderiv ℝ f z (v/z*z) = _ at he
  rwa [div_mul_cancel₀ _ hz] at he


lemma integralPeriod (W : Form) (hw : ∀ z ≠ 0, ContDiffAt ℝ ∞ W z) :
    IntervalIntegrable (fun t => atV W (circle t) (circle t * P)) volume 0 1 := by
  have hc : Continuous circle := Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)
  have hc' : Continuous (fun t => W (circle t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hw (circle t) (exp_ne_zero _)).continuousAt.comp hc.continuousAt
  have d : Continuous (fun t => iso.symm (W (circle t))) := iso.symm.continuous.comp hc'
  exact (d.clm_apply (hc.mul continuous_const)).intervalIntegrable _ _

lemma difference (W : Form) (hw : ∀ z ≠ 0, ContDiffAt ℝ ∞ W z) (r : ℝ) :
    period (fun z => W z + (-r) • angle z) = period W - r := by
  have h := integralPeriod angle regular
  unfold period
  simp only [atV,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  have hW := integralPeriod W hw
  unfold atV at h hW
  rw [intervalIntegral.integral_add hW (h.const_mul (-r)),
    intervalIntegral.integral_const_mul]
  change period W + -r * period angle = _
  rw [unitPeriod,mul_one,sub_eq_add_neg]
  rfl

lemma exactZero (W : Form) (f : ℂ → ℝ) (hf : ∀ z ≠ 0, ContDiffAt ℝ ∞ f z)
    (df : ∀ z ≠ 0, ∀ v, fderiv ℝ f z v = atV W z v) : period W = 0 := by
  have sm : ContDiff ℝ ∞ (f ∘ cexp) := contDiff_iff_contDiffAt.mpr fun z =>
    (hf _ (exp_ne_zero z)).comp z Complex.contDiff_exp.contDiffAt
  have q := along _ sm
  have eq (z : ℂ) : fderiv ℝ (f ∘ cexp) z P = atV W (cexp z) (cexp z * P) := by
    rw [fderiv_comp z ((hf _ (exp_ne_zero z)).differentiableAt (by simp))
      ((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).differentiable (by simp) z),ContinuousLinearMap.comp_apply,expD,
      df _ (exp_ne_zero z),mul_comm]
  simp only [eq,Function.comp_apply,exp_zero,show cexp P = 1 from exp_two_pi_mul_I,sub_self] at q
  exact q

def residue (W : Form) (r : ℝ) : Prop :=
  ∃ f : ℂ → ℝ, (∀ z ≠ 0, ContDiffAt ℝ ∞ f z) ∧
    ∀ z ≠ 0, ∀ v, fderiv ℝ f z v = atV (fun y => W y + (-r) • angle y) z v

/-- ana.forms.winding.proof (b). The period is the unique coefficient leaving an exact remainder. -/
theorem classification (W : Form) (hw : ∀ z ≠ 0, ContDiffAt ℝ ∞ W z)
    (hc : ∀ z ≠ 0, extDeriv W z = 0) : ∀ r, residue W r ↔ r = period W := by
  intro r
  let B : Form := fun y => W y + (-r) • angle y
  constructor
  · rintro ⟨f,hf,df⟩
    exact (sub_eq_zero.mp ((difference W hw r).symm.trans (exactZero B f hf df))).symm
  intro h
  have sm (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ B z :=
    (hw z hz).add ((show ContDiffAt ℝ ∞ (fun _ : ℂ => -r) z from contDiffAt_const).smul (regular z hz))
  have cl (z : ℂ) (hz : z ≠ 0) : extDeriv B z = 0 := by
    unfold B
    change extDeriv (fun y => W y + (-r • angle) y) z = 0
    rw [extDeriv_fun_add ((hw _ hz).differentiableAt (by simp))
      ((regular _ hz).differentiableAt (by simp) |>.const_smul (-r)),extDeriv_smul,
      hc _ hz,closed _ hz,smul_zero,add_zero]
  obtain ⟨g,hg,dg⟩ := primitive B sm cl
  exact descend B g hg dg (periodic B g hg dg ((difference W hw r).trans (sub_eq_zero.mpr h.symm)))


/-- A finite subdivision and the sum of its smooth pullback integrals. -/
inductive Pieces (γ : ℝ → ℂ) : ℝ → ℝ → ℝ → Prop
| segment {a b : ℝ} (hab : a ≤ b) (p : ℝ → ℂ)
    (hp : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ p t) (eq : EqOn γ p (Icc a b)) :
    Pieces γ a b (∫ t in a..b, atV angle (p t) (deriv p t))
| join {a b c u v : ℝ} : Pieces γ a b u → Pieces γ b c v → Pieces γ a c (u+v)

lemma liftPath (γ : ℝ → ℂ) (hc : ContinuousOn γ J) (hn : ∀ t ∈ J, γ t ≠ 0) :
    ∃ w : ℝ → ℂ, Continuous w ∧ EqOn (cexp ∘ w) γ J := by
  let p := projIcc (0:ℝ) 1 zero_le_one
  let f : C(ℝ,ℂ) := ⟨fun t => γ (p t), (continuousOn_iff_continuous_domRestrict.mp hc).comp
    continuous_projIcc⟩
  have ne (t) : f t ≠ 0 := hn _ (p t).property
  obtain ⟨w,⟨_,h⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (exp_log (ne 0)) ne
  refine ⟨w,w.continuous,?_⟩
  intro t ht
  rw [h]
  change γ (p t) = _
  simp [p,projIcc_of_mem zero_le_one ht]

lemma liftDeriv (w p : ℝ → ℂ) (hw : Continuous w) (t : ℝ)
    (hp : DifferentiableAt ℝ p t) (eq : cexp ∘ w =ᶠ[𝓝 t] p) :
    HasDerivAt (L ∘ w) (atV angle (p t) (deriv p t)) t := by
  have hn : p t ≠ 0 := eq.eq_of_nhds ▸ exp_ne_zero (w t)
  have he : (fun u => w u - w t) =ᶠ[𝓝 t] (fun u => Complex.log (p u / p t)) := by
    have d : Continuous (fun u => (w u - w t).im) :=
      Complex.continuous_im.comp (hw.sub continuous_const)
    have h : ∀ᶠ u in 𝓝 t, (w u - w t).im ∈ Ioo (-π) π :=
      d.continuousAt.eventually (Ioo_mem_nhds (by simp; positivity) (by simp; positivity))
    filter_upwards [h,eq] with u hu eu
    rw [← eu,← eq.eq_of_nhds,Function.comp_apply,Function.comp_apply,← exp_sub,log_exp hu.1 hu.2.le]
  have q := (hp.hasDerivAt.div_const (p t)).clog_real
    (by rw [div_self hn]; exact one_mem_slitPlane)
  simp only [div_self hn,div_one] at q
  have dw := (q.congr_of_eventuallyEq he).add_const (w t)
  simp only [sub_add_cancel] at dw
  change HasDerivAt _ (L ((p t)⁻¹ * deriv p t)) _
  rw [mul_comm,← div_eq_mul_inv]
  exact L.hasFDerivAt.comp_hasDerivAt t dw

lemma pieces {γ w : ℝ → ℂ} (hw : Continuous w) {a b u : ℝ} (h : Pieces γ a b u) :
    a ≤ b ∧ (EqOn (cexp ∘ w) γ (Icc a b) → u = L (w b) - L (w a)) := by
  induction h with
  | @segment a b hab p hp eq =>
    refine ⟨hab,fun h => ?_⟩
    have e := h.trans eq
    have cn : ContinuousOn (fun t => atV angle (p t) (deriv p t)) (Icc a b) := by
      intro t ht
      have hn : p t ≠ 0 := by rw [← e ht]; exact exp_ne_zero _
      have d := (hp _ ht).continuousAt
      change ContinuousWithinAt (fun y => L ((p y)⁻¹ * deriv p y)) _ _
      exact (L.continuous.continuousAt.comp ((d.inv₀ hn).mul
        (show ContinuousAt (deriv p) t from
          ((hp _ ht).fderiv_right (m := 1) (by simp)).continuousAt.clm_apply
            (continuousAt_const (y := (1:ℝ)))))).continuousWithinAt
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (L.continuous.comp hw).continuousOn _ (cn.intervalIntegrable_of_Icc hab)
    intro t ht
    exact liftDeriv w p hw t ((hp _ (Ioo_subset_Icc_self ht)).differentiableAt (by simp))
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hx => e hx)
  | join _ _ ih ij =>
    refine ⟨ih.1.trans ij.1,fun h => ?_⟩
    rw [ih.2 (h.mono (Icc_subset_Icc_right ij.1)),ij.2 (h.mono (Icc_subset_Icc_left ih.1))]
    ring

/-- ana.forms.winding.proof (a). The winding number is the increment of the lifted angle in turns. -/
theorem winding (γ : ℝ → ℂ) (hc : ContinuousOn γ J) (hn : ∀ t ∈ J, γ t ≠ 0)
    (loop : γ 1 = γ 0) (u : ℝ) (h : Pieces γ 0 1 u) :
    (∀ z ≠ 0, extDeriv angle z = 0) ∧ (∃ w, Continuous w ∧ EqOn (cexp ∘ w) γ J) ∧
    (∀ w, Continuous w → EqOn (cexp ∘ w) γ J → u = L (w 1) - L (w 0)) ∧ ∃ k : ℤ, u = k := by
  obtain ⟨w,hw,eq⟩ := liftPath γ hc hn
  refine ⟨closed,⟨w,hw,eq⟩,fun _ h' => (pieces h' h).2,?_⟩
  have e : cexp (w 1) = cexp (w 0) :=
    (eq (right_mem_Icc.mpr zero_le_one)).trans (loop.trans (eq (left_mem_Icc.mpr zero_le_one)).symm)
  obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp e
  refine ⟨k,?_⟩
  rw [(pieces hw h).2 eq,hk,map_add,add_sub_cancel_left]
  simp [L]
  field_simp

/-- ana.forms.winding.proof. Combined conclusions. -/
theorem certificate :
    (∀ (z v : ℂ),
      atV angle z v = (z.re*v.im-z.im*v.re)/(2*π*(z.re^2+z.im^2))) ∧
    (∀ (z : ℂ) (_ : z ≠ 0),
      extDeriv angle z = 0) ∧
    (∀ (γ : ℝ → ℂ) (_ : ContinuousOn γ J) (_ : ∀ t ∈ J, γ t ≠ 0)
    (_ : γ 1 = γ 0) (u : ℝ) (_ : Pieces γ 0 1 u),
      (∀ z ≠ 0, extDeriv angle z = 0) ∧ (∃ w, Continuous w ∧ EqOn (cexp ∘ w) γ J) ∧
    (∀ w, Continuous w → EqOn (cexp ∘ w) γ J → u = L (w 1) - L (w 0)) ∧ ∃ k : ℤ, u = k) ∧
    (period angle = 1) ∧
    (∀ (W : Form) (_ : ∀ z ≠ 0, ContDiffAt ℝ ∞ W z)
    (_ : ∀ z ≠ 0, extDeriv W z = 0),
      ∀ r, residue W r ↔ r = period W) :=
  ⟨angular, closed, winding, unitPeriod, classification⟩

end Arche.Lessons.Forms.Winding
