import Arche.Lessons.Forms.Green
import Arche.Lessons.Forms.Divergence

noncomputable section
open Real MeasureTheory Set Metric Filter
open scoped ContDiff RealInnerProductSpace Topology
open Arche.Lessons.Forms

namespace Arche.Lessons.Astra.AnaFlux2.Edges

-- Green's theorem on a disc at the stated C¹ regularity. Adapt the
-- square and polar pullback proofs in Forms.Homotopy and Forms.Green.
namespace DiscGreen
open Homotopy Green

lemma slice (A : S → ℝ) (ha : ∀ x ∈ D, ContDiffAt ℝ 1 A x)
    (p : ℝ → S) (v : S) (hp : MapsTo p J D) (hd : ∀ t, HasDerivAt p v t) :
    (∫ t in J, fderiv ℝ A (p t) v) = A (p 1) - A (p 0) := by
  have hc : ContinuousOn (fun t => fderiv ℝ A (p t) v) J := by
    intro t ht
    exact (((ha _ (hp ht)).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (hd t).continuousAt |>.clm_apply continuousAt_const).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A ∘ p)
  · rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((ha _ (hp ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t)
  · exact hc.intervalIntegrable_of_Icc zero_le_one

lemma square (A B : S → ℝ)
    (ha : ∀ x ∈ D, ContDiffAt ℝ 1 A x) (hb : ∀ x ∈ D, ContDiffAt ℝ 1 B x) :
    (∫ s in J, ∫ t in J, fderiv ℝ B (s,t) e) -
    (∫ s in J, ∫ t in J, fderiv ℝ A (s,t) b) =
    (edge B (1,·) - edge B (0,·)) - (edge A (·,1) - edge A (·,0)) := by
  have hc : ContinuousOn (fun x : S => fderiv ℝ B x e) D := fun x hx =>
    (((hb x hx).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hi : Integrable (Function.uncurry (fun s t => fderiv ℝ B (s,t) e))
      ((volume.restrict J).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_integral_swap hi]
  have line (F : S → ℝ) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x)
      (p : ℝ → S) (hp : MapsTo p J D) (cp : Continuous p) :
      IntegrableOn (fun t => F (p t)) J :=
    ContinuousOn.integrableOn_Icc fun t ht =>
      ((hf _ (hp ht)).continuousAt.comp cp.continuousAt).continuousWithinAt
  unfold edge
  rw [← integral_sub (line B hb (1,·) (fun _ h => ⟨right_mem_Icc.mpr zero_le_one,h⟩) (by fun_prop))
    (line B hb (0,·) (fun _ h => ⟨left_mem_Icc.mpr zero_le_one,h⟩) (by fun_prop)),
    ← integral_sub (line A ha (·,1) (fun _ h => ⟨h,right_mem_Icc.mpr zero_le_one⟩) (by fun_prop))
    (line A ha (·,0) (fun _ h => ⟨h,left_mem_Icc.mpr zero_le_one⟩) (by fun_prop))]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact slice B hb (·,t) e (fun _ h => ⟨h,ht⟩)
      (fun s => (hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
  · apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    exact slice A ha (s,·) b (fun _ h => ⟨hs,h⟩)
      (fun t => (hasDerivAt_const t s).prodMk (hasDerivAt_id' t))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma differentiation (W : E → E →L[ℝ] ℝ) (G : S → E) (x v w : S)
    (hw : ContDiffAt ℝ 1 W (G x)) (hg : ContDiffAt ℝ ∞ G x) :
    fderiv ℝ (pull W G v) x w = W (G x) (fderiv ℝ (fderiv ℝ G) x w v) +
      fderiv ℝ W (G x) (fderiv ℝ G x w) (fderiv ℝ G x v) := by
  have h := ((hw.differentiableAt (by simp)).hasFDerivAt.comp x
    (hg.differentiableAt (by simp)).hasFDerivAt).clm_apply
    ((((hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt).clm_apply
      (hasFDerivAt_const v x))
  exact congrArg (fun L : S →L[ℝ] ℝ => L w) h.fderiv |>.trans (by simp)


set_option maxHeartbeats 600000 in
/-- W has coefficients W z 1 and W z I in the real coordinate basis. -/
theorem green (W : ℂ → ℂ →L[ℝ] ℝ) (a : ℂ) (R : ℝ) (hr : 0 < R)
    (hw : ∀ z ∈ closedBall a R, ContDiffAt ℝ 1 W z) :
    (∫ s in Icc 0 (2*π), W (a + R * unit s) (deriv (fun t => a + R * unit t) s)) =
      ∫ z in closedBall a R, curl W z := by
  have hcurl : ContinuousOn (curl W) (closedBall a R) := by
    intro z hz
    have d := ((hw z hz).fderiv_right (m := 0) (by simp)).continuousAt
    exact (((d.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
      ((d.clm_apply continuousAt_const).clm_apply continuousAt_const)).continuousWithinAt
  have im (x : S) (hx : x ∈ D) : c a R x ∈ closedBall a R := by
    rw [mem_closedBall, c, dist_eq_norm, add_sub_cancel_left, norm_mul, lengthUnit, mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le hx.1.1)]
    exact mul_le_of_le_one_right hr.le hx.1.2
  have h (v : S) (x : S) (hx : x ∈ D) : ContDiffAt ℝ 1 (pull W (c a R) v) x :=
    ((hw _ (im x hx)).comp x ((cs a R).of_le (by simp)).contDiffAt).clm_apply
      (((cs a R).contDiffAt.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const)
  have hi (v w : S) : Integrable (fun x => fderiv ℝ (pull W (c a R) v) x w)
      ((volume.restrict J).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact fun x hx => (((h v x hx).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  simp only [(gamma a R _).deriv]
  change (∫ s in Icc 0 (2*π), boundary W a R s) = _
  rw [polar a R hr _ hcurl, ← edges, ← square _ _ (h e) (h b)]
  refine (integral_integral_sub (hi b e) (hi e b)).symm.trans ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr'
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hz := hw _ (im (r,s) ⟨hr',hs⟩)
  have hc : ContDiffAt ℝ ∞ (c a R) (r,s) := (cs a R).contDiffAt
  dsimp only
  rw [differentiation _ _ _ b e hz hc, differentiation _ _ _ e b hz hc,
    hc.isSymmSndFDerivAt (by simp) e b, add_sub_add_left_eq_sub, det]
  exact congrArg (fun t => t * curl W (c a R (r,s))) (jac a R r s)

end DiscGreen

abbrev V := Divergence.E 3
abbrev basis := Divergence.b 3

/-- An oriented disc is parametrized by its center, radius and an ordered
orthonormal pair. The positive normal is their cross product. -/
structure Frame where
  u : V
  v : V
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  huv : ⟪u,v⟫ = 0

def Frame.normal (d : Frame) : V :=
  let m := fun i j => ⟪basis i,d.u⟫ * ⟪basis j,d.v⟫ - ⟪basis j,d.u⟫ * ⟪basis i,d.v⟫
  m 1 2 • basis 0 + m 2 0 • basis 1 + m 0 1 • basis 2

def Frame.plane (d : Frame) : ℂ →L[ℝ] V :=
  Complex.reCLM.smulRight d.u + Complex.imCLM.smulRight d.v

def curl (F : V → V) (x : V) : V :=
  let m := fun i j => ⟪fderiv ℝ F x (basis i),basis j⟫ - ⟪fderiv ℝ F x (basis j),basis i⟫
  m 1 2 • basis 0 + m 2 0 • basis 1 + m 0 1 • basis 2

lemma expand (u : V) :
    ⟪basis 0,u⟫ • basis 0 + ⟪basis 1,u⟫ • basis 1 + ⟪basis 2,u⟫ • basis 2 = u := by
  simpa only [Fin.sum_univ_three] using basis.sum_repr' u

set_option maxHeartbeats 600000 in
lemma curl_normal (F : V → V) (x : V) (d : Frame) :
    ⟪curl F x,d.normal⟫ =
      ⟪fderiv ℝ F x d.u,d.v⟫ - ⟪fderiv ℝ F x d.v,d.u⟫ := by
  conv_rhs => rw [← expand d.u, ← expand d.v]
  simp only [curl, Frame.normal, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, basis.inner_eq_ite]
  norm_num
  ring

def discFlux (F : V → V) (d : Frame) (x : V) (r : ℝ) :=
  ∫ z in closedBall (0:ℂ) r, ⟪F (x + d.plane z), d.normal⟫

def work (F : V → V) (d : Frame) (x : V) (r : ℝ) :=
  let γ := fun t => x + d.plane (r * Green.unit t)
  ∫ t in Icc 0 (2*π), ⟪F (γ t), deriv γ t⟫

def formMap (d : Frame) : V →L[ℝ] ℂ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ ℂ V ℝ).flip d.plane).comp (innerSL ℝ)

lemma stokes {F : V → V} (hf : ContDiff ℝ 1 F) (d : Frame) (x : V) (r : ℝ)
    (hr : 0 < r) : work F d x r = discFlux (curl F) d x r := by
  let p := fun z => x + d.plane z
  let W := formMap d ∘ F ∘ p
  have hp : ContDiff ℝ 1 p := contDiff_const.add d.plane.contDiff
  have hw : ContDiff ℝ 1 W := (formMap d).contDiff.comp (hf.comp hp)
  refine Eq.trans ?_ ((DiscGreen.green W 0 r hr (fun _ _ => hw.contDiffAt)).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    have h := ((d.plane.hasFDerivAt.comp_hasDerivAt t (Green.gamma 0 r t)).const_add x).deriv
    dsimp only
    rw [(Green.gamma 0 r t).deriv]
    simp only [zero_add, Function.comp_def] at h ⊢
    rw [h]
    rfl
  · apply setIntegral_congr_fun measurableSet_closedBall
    intro z _
    have dp : HasFDerivAt p d.plane z := d.plane.hasFDerivAt.const_add x
    have dw := (formMap d).hasFDerivAt.comp z
      (((hf.differentiable one_ne_zero) (p z)).hasFDerivAt.comp z dp)
    have h1 : d.plane 1 = d.u := by simp [Frame.plane]
    have hi : d.plane Complex.I = d.v := by simp [Frame.plane]
    dsimp only
    rw [Green.curl, show fderiv ℝ W z = _ from dw.fderiv, curl_normal]
    change ⟪fderiv ℝ F (p z) (d.plane 1),d.plane Complex.I⟫ -
      ⟪fderiv ℝ F (p z) (d.plane Complex.I),d.plane 1⟫ = _
    rw [h1,hi]

def dt (F : ℝ × V → V) (t : ℝ) (x : V) : V := deriv (fun s => F (s,x)) t

lemma timeDeriv {F : ℝ × V → V} (hf : ContDiff ℝ 1 F) (t : ℝ) (x : V) :
    HasDerivAt (fun s => F (s,x)) (fderiv ℝ F (t,x) (1,0)) t :=
  ((hf.differentiable one_ne_zero) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

lemma dtCont {F : ℝ × V → V} (hf : ContDiff ℝ 1 F) :
    Continuous (fun p : ℝ × V => dt F p.1 p.2) := by
  simp only [dt, (timeDeriv hf _ _).deriv]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

lemma fluxDeriv {F : ℝ × V → V} (hf : ContDiff ℝ 1 F) (t : ℝ)
    (d : Frame) (x : V) (r : ℝ) :
    deriv (fun s => discFlux (fun y => F (s,y)) d x r) t = discFlux (dt F t) d x r := by
  let p := fun z => x + d.plane z
  let f := fun s z => ⟪F (s,p z),d.normal⟫
  let g := fun s z => ⟪dt F s (p z),d.normal⟫
  have cp : Continuous p := continuous_const.add d.plane.continuous
  have cf (s) : Continuous (f s) :=
    (hf.continuous.comp (continuous_const.prodMk cp)).inner continuous_const
  have cg : Continuous (Function.uncurry g) :=
    ((dtCont hf).comp (continuous_fst.prodMk (cp.comp continuous_snd))).inner continuous_const
  have K := isCompact_closedBall (0:ℂ) r
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod K).exists_bound_of_continuousOn cg.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => C) (μ := volume.restrict (closedBall (0:ℂ) r))
    (closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (cf s).aestronglyMeasurable)
    ((cf t).continuousOn.integrableOn_compact K)
    ((cg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (continuousOn_const.integrableOn_compact K) ?_).2.deriv
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact fun s hs => hC (s,z) ⟨hs,hz⟩
  · filter_upwards with z
    intro s _
    simpa [g, f, dt, (timeDeriv hf _ _).deriv] using!
      (timeDeriv hf s (p z)).inner ℝ (hasDerivAt_const s d.normal)

-- A nonzero gap has constant strict sign on a sufficiently small ball.
lemma shrink {X : Type} [MetricSpace X] [ProperSpace X] [MeasureSpace X]
    [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [Measure.IsOpenPosMeasure (volume : Measure X)]
    {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g) (x : X)
    (h : ∀ r : ℝ, 0 < r → (∫ y in closedBall x r, f y) = ∫ y in closedBall x r, g y) :
    f x = g x := by
  have nonpos (u : X → ℝ) (cu : Continuous u)
      (hu : ∀ r : ℝ, 0 < r → (∫ y in closedBall x r, u y) = 0) : u x ≤ 0 := by
    by_contra! hpos
    obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
      (cu.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos))
    have hp (y) (hy : y ∈ closedBall x r) : 0 < u y := hsub hy
    have hi : 0 < ∫ y in closedBall x r, u y := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae _
        (cu.continuousOn.integrableOn_compact (isCompact_closedBall _ _))).mpr
      · apply (measure_ball_pos volume x hr).trans_le
        exact measure_mono fun y hy =>
          ⟨(hp y (ball_subset_closedBall hy)).ne',ball_subset_closedBall hy⟩
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
        exact (hp y hy).le
    exact hi.ne (hu r hr).symm
  have hz (r) (hr : 0 < r) : (∫ y in closedBall x r, (f - g) y) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (cf.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (cg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)), h r hr, sub_self]
  have h₁ := nonpos (f-g) (cf.sub cg) hz
  have h₂ := nonpos (-(f-g)) (cf.sub cg).neg fun r hr => by
    simp only [Pi.neg_apply, integral_neg, hz r hr, neg_zero]
  exact sub_eq_zero.mp (le_antisymm h₁ (neg_nonpos.mp h₂))

def sphereFlux (F : V → V) (x : V) (r : ℝ) :=
  r^2 * ∫ θ : Divergence.S 3, ⟪F (x + r • θ.val), θ.val⟫ ∂Divergence.σ 3

lemma spheres {F : V → V} {g : V → ℝ} (hf : ContDiff ℝ 1 F) (hg : Continuous g) :
    (∀ x, Divergence.divergence F x = g x) ↔
      ∀ x r, 0 < r → sphereFlux F x r = ∫ y in closedBall x r, g y := by
  have h (x : V) (r : ℝ) (hr : 0 < r) :
      sphereFlux F x r = ∫ y in closedBall x r, Divergence.divergence F y := by
    have eq : ball x r =ᵐ[volume] closedBall x r :=
      ae_eq_of_subset_of_measure_ge ball_subset_closedBall
        (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
        measurableSet_ball.nullMeasurableSet (isCompact_closedBall x r).measure_lt_top.ne
    rw [setIntegral_congr_set eq.symm]
    exact (Divergence.ballFlux x hr F (fun _ _ => hf.contDiffAt)).symm
  constructor
  · intro he x r hr
    rw [h x r hr, funext he]
  · intro he x
    have hc : Continuous (Divergence.divergence F) := by
      unfold Divergence.divergence
      exact continuous_finsetSum _ fun _ _ =>
        ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).inner continuous_const
    exact shrink hc hg x fun r hr => (h x r hr).symm.trans (he x r hr)

def pair (i j : Fin 3) (h : i ≠ j) : Frame :=
  ⟨basis i,basis j,basis.norm_eq_one _,basis.norm_eq_one _,basis.inner_eq_zero h⟩

lemma normals {u v : V} (h : ∀ d : Frame, ⟪u,d.normal⟫ = ⟪v,d.normal⟫) : u = v := by
  have h0 := h (pair 1 2 (by decide))
  have h1 := h (pair 2 0 (by decide))
  have h2 := h (pair 0 1 (by decide))
  simp only [pair, Frame.normal, basis.inner_eq_ite] at h0 h1 h2
  simp only [show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ↓reduceIte, one_mul, zero_mul, mul_zero, sub_zero, zero_smul, one_smul, add_zero, zero_add] at h0 h1 h2
  rw [← expand u, ← expand v]
  rw [real_inner_comm u _, real_inner_comm u _, real_inner_comm u _,
    real_inner_comm v _, real_inner_comm v _, real_inner_comm v _,h0,h1,h2]

lemma circles {F g : V → V} (hf : ContDiff ℝ 1 F) (hg : Continuous g) :
    (∀ x, curl F x = g x) ↔
      ∀ d x r, 0 < r → work F d x r = discFlux g d x r := by
  constructor
  · intro he d x r hr
    rw [stokes hf d x r hr, funext he]
  · intro he x
    have hc : Continuous (curl F) := by
      have ch := hf.continuous_fderiv (by simp)
      unfold curl
      fun_prop
    apply normals
    intro d
    have cp : Continuous (fun z => x + d.plane z) := continuous_const.add d.plane.continuous
    have h := shrink ((hc.comp cp).inner (continuous_const (y := d.normal)))
      ((hg.comp cp).inner (continuous_const (y := d.normal))) (0:ℂ)
      (fun r hr => (stokes hf d x r hr).symm.trans (he d x r hr))
    simpa using h

def atTime {α : Type} (F : ℝ × V → α) (t : ℝ) (x : V) := F (t,x)

lemma smooth {F : ℝ × V → V} (hf : ContDiff ℝ 1 F) (t : ℝ) :
    ContDiff ℝ 1 (atTime F t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

lemma density {F : V → V} (hf : Continuous F) (d : Frame) (x : V) (r : ℝ) :
    IntegrableOn (fun z => ⟪F (x + d.plane z),d.normal⟫) (closedBall (0:ℂ) r) :=
  ((hf.comp (continuous_const.add d.plane.continuous)).inner
    continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- ana.flux.edges.proof. Each equivalence is independent of the other laws. -/
theorem certificate (ε μ : ℝ) (_hε : 0 < ε) (_hμ : 0 < μ)
    (E B : ℝ × V → V) (ρ : ℝ × V → ℝ) (j : ℝ × V → V)
    (hE : ContDiff ℝ 1 E) (hB : ContDiff ℝ 1 B) (hρ : Continuous ρ) (hj : Continuous j) :
    ((∀ t x, Divergence.divergence (atTime E t) x = ρ (t,x) / ε) ↔
      ∀ t x r, 0 < r → sphereFlux (atTime E t) x r =
        (1 / ε) * ∫ y in closedBall x r, ρ (t,y)) ∧
    ((∀ t x, Divergence.divergence (atTime B t) x = 0) ↔
      ∀ t x r, 0 < r → sphereFlux (atTime B t) x r = 0) ∧
    ((∀ t x, curl (atTime E t) x = -dt B t x) ↔
      ∀ t d x r, 0 < r → work (atTime E t) d x r =
        -deriv (fun s => discFlux (atTime B s) d x r) t) ∧
    ((∀ t x, curl (atTime B t) x = μ • atTime j t x + (ε*μ) • dt E t x) ↔
      ∀ t d x r, 0 < r → work (atTime B t) d x r =
        μ * discFlux (atTime j t) d x r +
        (ε*μ) * deriv (fun s => discFlux (atTime E s) d x r) t) := by
  refine ⟨forall_congr' fun t => ?_, forall_congr' fun t => ?_,
    forall_congr' fun t => ?_, forall_congr' fun t => ?_⟩
  · have hc : Continuous (fun x : V => ρ (t,x) / ε) := by fun_prop
    rw [spheres (smooth hE t) hc]
    simp only [integral_mul_const, div_eq_mul_inv, one_mul, mul_comm ε⁻¹]
  · rw [spheres (smooth hB t) (continuous_const (y := (0:ℝ)))]
    simp
  · have hc : Continuous (fun x => -dt B t x) :=
      ((dtCont hB).comp (continuous_const.prodMk continuous_id)).neg
    rw [circles (smooth hE t) hc]
    refine forall_congr' fun d => forall_congr' fun x => forall_congr' fun r =>
      forall_congr' fun _ => ?_
    rw [show deriv (fun s => discFlux (atTime B s) d x r) t = _ from fluxDeriv hB t d x r]
    simp only [discFlux, inner_neg_left, integral_neg]
  · have cj : Continuous (atTime j t) := hj.comp (continuous_const.prodMk continuous_id)
    have ce : Continuous (dt E t) := (dtCont hE).comp (continuous_const.prodMk continuous_id)
    have hc : Continuous (fun x => μ • atTime j t x + (ε*μ) • dt E t x) :=
      ((continuous_const (y := μ)).smul cj).add ((continuous_const (y := ε*μ)).smul ce)
    rw [circles (smooth hB t) hc]
    refine forall_congr' fun d => forall_congr' fun x => forall_congr' fun r =>
      forall_congr' fun _ => ?_
    rw [show deriv (fun s => discFlux (atTime E s) d x r) t = _ from fluxDeriv hE t d x r]
    simp only [discFlux, inner_add_left, real_inner_smul_left]
    rw [integral_add ((density cj d x r).const_mul μ) ((density ce d x r).const_mul (ε*μ)),
      integral_const_mul, integral_const_mul]

end Arche.Lessons.Astra.AnaFlux2.Edges
