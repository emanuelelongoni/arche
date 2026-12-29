import Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceMean
open MeasureTheory Set Filter Topology
open Arche.Lessons.Pde.MeanValue
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceUnique
open SpaceDefs SpaceMean

structure Sol (c : ℝ) (f g : E 3 → ℝ) (u : E 3 → ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 (Function.uncurry u) (univ ×ˢ Ici (0:ℝ))
  init : ∀ x, u x 0 = f x
  vel : ∀ x, HasDerivWithinAt (u x) (g x) (Ici 0) 0
  pde : ∀ x, ∀ t > 0, deriv (deriv (u x)) t = c^2 * lap (fun y => u y t) x

abbrev X := E 3
abbrev Z := X × ℝ
abbrev Dm : Set Z := univ ×ˢ Ici 0
def grad (u : X → ℝ → ℝ) := fderivWithin ℝ (Function.uncurry u) Dm
def hess (u : X → ℝ → ℝ) := fderivWithin ℝ (grad u) Dm
def time : Z := (0,1)
def radial (θ : S 3) : Z := (θ.val,0)
def point (x : X) (r t : ℝ) (θ : S 3) : Z := (x + r • θ.val,t)

variable {c : ℝ} {f g : X → ℝ} {u v : X → ℝ → ℝ}

lemma ud : UniqueDiffOn ℝ Dm := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

lemma near {z : Z} (hz : 0 < z.2) : Dm ∈ 𝓝 z :=
  prod_mem_nhds univ_mem (le_mem_nhds hz)

lemma Sol.cg (s : Sol c f g u) : ContDiffOn ℝ 1 (grad u) Dm :=
  s.smooth.fderivWithin ud (by decide)

lemma Sol.ch (s : Sol c f g u) : ContinuousOn (hess u) Dm :=
  s.cg.continuousOn_fderivWithin ud le_rfl

lemma Sol.du (s : Sol c f g u) {z : Z} (hz : 0 < z.2) :
    HasFDerivAt (Function.uncurry u) (grad u z) z :=
  ((s.smooth.differentiableOn (by decide) z (mem_of_mem_nhds (near hz))).hasFDerivWithinAt).hasFDerivAt
    (near hz)

lemma Sol.dg (s : Sol c f g u) {z : Z} (hz : 0 < z.2) :
    HasFDerivAt (grad u) (hess u z) z :=
  ((s.cg.differentiableOn one_ne_zero z (mem_of_mem_nhds (near hz))).hasFDerivWithinAt).hasFDerivAt
    (near hz)

lemma Sol.symm (s : Sol c f g u) {z : Z} (hz : 0 < z.2) (a b : Z) :
    hess u z a b = hess u z b a := by
  have e : grad u =ᶠ[𝓝 z] fderiv ℝ (Function.uncurry u) :=
    ((continuous_snd.continuousAt (x := z)).eventually (lt_mem_nhds hz)).mono
      (fun _ hw => (s.du hw).fderiv.symm)
  rw [← (s.dg hz).fderiv,e.fderiv_eq]
  exact ((s.smooth.contDiffAt (near hz)).isSymmSndFDerivAt (by simp)).eq a b

lemma Sol.tt (s : Sol c f g u) (x : X) {t : ℝ} (ht : 0 < t) :
    hess u (x,t) time time = c^2 * lap (fun y => u y t) x := by
  have d (r : ℝ) : HasDerivAt (fun y => (x,y)) time r :=
    (hasDerivAt_const r x).prodMk (hasDerivAt_id' r)
  have e : deriv (u x) =ᶠ[𝓝 t] fun r => grad u (x,r) time := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact ((s.du (z := (x,r)) hr).comp_hasDerivAt r (d r)).deriv
  have a := ((s.dg (z := (x,t)) ht).comp_hasDerivAt t (d t)).clm_apply (hasDerivAt_const t time)
  rw [map_zero,add_zero] at a
  rw [← s.pde x t ht,e.deriv_eq]
  exact a.deriv.symm

lemma Sol.space (s : Sol c f g u) {t : ℝ} (ht : 0 < t) : ContDiff ℝ 2 (fun y => u y t) := by
  have d : ContDiff ℝ 2 (fun y : X => (y,t)) := by fun_prop
  have e := s.smooth.comp_contDiff d (fun y => show (y,t) ∈ Dm from ⟨trivial,ht.le⟩)
  exact e

lemma integrate {I : Set ℝ} (o : IsOpen I) {F G : ℝ → S 3 → ℝ}
    (cF : ContinuousOn (Function.uncurry F) (I ×ˢ univ))
    (cG : ContinuousOn (Function.uncurry G) (I ×ˢ univ))
    (d : ∀ t ∈ I, ∀ θ, HasDerivAt (fun r => F r θ) (G t θ) t)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun r => ∫ θ, F r θ ∂σ 3) (∫ θ, G t θ ∂σ 3) t := by
  let L := fun x : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight x
  have eq (r) (hr : r ∈ I) (θ) : fderiv ℝ (fun y => F y θ) r = L (G r θ) :=
    (d r hr θ).hasFDerivAt.fderiv
  have cL : Continuous L := by unfold L; fun_prop
  have e := hasFDerivAt_integral_of_continuousOn_fderiv (F := F) (𝕜 := ℝ) (μ := σ 3)
    (o.mem_nhds ht) isCompact_univ MeasurableSet.univ (measure_ne_top _ _) Subset.rfl cF
    (fun θ _ t ht => (d t ht θ).differentiableAt.differentiableWithinAt)
    ((cL.comp_continuousOn cG).congr fun p hp => eq p.1 hp.1 p.2)
  rw [Measure.restrict_univ] at e
  have cθ : Continuous (fun θ => L (G t θ)) :=
    cL.comp (cG.comp_continuous (by fun_prop : Continuous fun θ : S 3 => (t,θ)) (fun θ => ⟨ht,trivial⟩))
  have a := e.hasDerivAt
  simp_rw [eq t ht] at a
  erw [ContinuousLinearMap.integral_apply (cθ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) 1] at a
  simpa [L] using a

def velocity (a b : ℝ) (θ : S 3) := a • radial θ + b • time
def P (u : X → ℝ → ℝ) (x : X) (a b r t : ℝ) (θ : S 3) :=
  a * u (point x r t θ).1 t + r * grad u (point x r t θ) (velocity a b θ)
def Q (u : X → ℝ → ℝ) (x : X) (a b d e r t : ℝ) (θ : S 3) :=
  a * grad u (point x r t θ) (velocity d e θ) +
  (d * grad u (point x r t θ) (velocity a b θ) +
   r * hess u (point x r t θ) (velocity d e θ) (velocity a b θ))

variable {R T : ℝ → ℝ} {I : Set ℝ}
lemma cv (a b : ℝ) : Continuous (fun z : ℝ × S 3 => velocity a b z.2) := by
  unfold velocity radial
  have v : Continuous (fun z : ℝ × S 3 => z.2.val) := continuous_subtypeVal.comp continuous_snd
  have r : Continuous (fun z : ℝ × S 3 => ((z.2.val,0) : Z)) := v.prodMk (continuous_const (y := (0:ℝ)))
  exact ((continuous_const (y := a)).smul r).add (continuous_const (y := b • time))

lemma Sol.cP (s : Sol c f g u) (x : X) (a b : ℝ)
    (cr : Continuous R) (ct : Continuous T) (pos : ∀ y ∈ I, 0 ≤ T y) :
    ContinuousOn (Function.uncurry (fun y => P u x a b (R y) (T y))) (I ×ˢ univ) := by
  let Y := fun z : ℝ × S 3 => point x (R z.1) (T z.1) z.2
  have cy : Continuous Y := by unfold Y point; fun_prop
  have m : MapsTo Y (I ×ˢ univ) Dm := fun z hz => ⟨trivial,pos _ hz.1⟩
  exact (continuousOn_const.mul (s.smooth.continuousOn.comp cy.continuousOn m)).add
    ((cr.comp continuous_fst).continuousOn.mul ((s.cg.continuousOn.comp cy.continuousOn m).clm_apply (cv a b).continuousOn))

lemma Sol.cQ (s : Sol c f g u) (x : X) (a b d e : ℝ)
    (cr : Continuous R) (ct : Continuous T) (pos : ∀ y ∈ I, 0 ≤ T y) :
    ContinuousOn (Function.uncurry (fun y => Q u x a b d e (R y) (T y))) (I ×ˢ univ) := by
  let Y := fun z : ℝ × S 3 => point x (R z.1) (T z.1) z.2
  have cy : Continuous Y := by unfold Y point; fun_prop
  have m : MapsTo Y (I ×ˢ univ) Dm := fun z hz => ⟨trivial,pos _ hz.1⟩
  have V (a b : ℝ) := (cv a b).continuousOn (s := I ×ˢ (univ : Set (S 3)))
  have cg := s.cg.continuousOn.comp cy.continuousOn m
  exact (continuousOn_const.mul (cg.clm_apply (V d e))).add
    ((continuousOn_const.mul (cg.clm_apply (V a b))).add ((cr.comp continuous_fst).continuousOn.mul
      (((s.ch.comp cy.continuousOn m).clm_apply (V d e)).clm_apply (V a b))))

lemma Sol.dP (s : Sol c f g u) (x : X) (a b : ℝ)
    {y d e : ℝ} (dr : HasDerivAt R d y) (dt : HasDerivAt T e y) (ht : 0 < T y) (θ : S 3) :
    HasDerivAt (fun z => P u x a b (R z) (T z) θ) (Q u x a b d e (R y) (T y) θ) y := by
  let Y := fun z => point x (R z) (T z) θ
  have dy : HasDerivAt Y (velocity d e θ) y := by
    convert ((dr.smul_const θ.val).const_add x).prodMk dt using 1
    · rfl
    ext <;> simp [velocity,radial,time]
  have dg := ((s.dg (z := Y y) ht).comp_hasDerivAt y dy).clm_apply (hasDerivAt_const y (velocity a b θ))
  rw [map_zero,add_zero] at dg
  exact (((s.du (z := Y y) ht).comp_hasDerivAt y dy).const_mul a).add (dr.mul dg)

lemma Sol.radial2 (s : Sol c f g u) (x : X) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (∫ θ, Q u x 1 0 1 0 r t θ ∂σ 3) =
      r * ∫ θ : S 3, lap (fun y => u y t) (x + r • θ.val) ∂σ 3 := by
  let F := fun y (θ : S 3) => y * u (x + y • θ.val) t
  have fc : Continuous (Function.uncurry F) := by
    have h := (s.space ht).continuous
    exact continuous_fst.mul (h.comp (by fun_prop : Continuous fun p : ℝ × S 3 => x + p.1 • p.2.val))
  have pc := s.cP x 1 0 continuous_id' (continuous_const (y := t)) (I := univ) (fun _ _ => ht.le)
  have qc := s.cQ x 1 0 1 0 continuous_id' (continuous_const (y := t)) (I := univ) (fun _ _ => ht.le)
  have d (y) (_ : y ∈ (univ : Set ℝ)) (θ : S 3) :
      HasDerivAt (fun r => F r θ) (P u x 1 0 y t θ) y := by
    have dy : HasDerivAt (fun r => point x r t θ) (velocity 1 0 θ) y := by
      convert (((hasDerivAt_id' y).smul_const θ.val).const_add x).prodMk (hasDerivAt_const y t) using 1
      · rfl
      ext <;> simp [velocity,radial,time]
    have e := (s.du (z := point x y t θ) ht).comp_hasDerivAt y dy
    have w := (hasDerivAt_id' y).mul e
    exact w
  have e : deriv (fun y => ∫ θ, F y θ ∂σ 3) = (fun y => ∫ θ, P u x 1 0 y t θ ∂σ 3) :=
    funext fun y => (integrate isOpen_univ fc.continuousOn pc d (mem_univ y)).deriv
  have a := integrate isOpen_univ pc qc (fun y _ => s.dP x 1 0 (hasDerivAt_id' y)
    (hasDerivAt_const y t) ht) (mem_univ r)
  change HasDerivAt (fun y => ∫ θ, P u x 1 0 y t θ ∂σ 3) _ _ at a
  rw [← e] at a
  have w : (fun z => z * m (fun y => u y t) x z) =
      (fun z => (∫ θ, F z θ ∂σ 3) / (σ 3).real univ) := by
    funext z
    unfold F m
    rw [integral_const_mul,mul_div_assoc]
  have v := step1 (s.space ht) x hr
  rw [w] at v
  rw [show deriv (fun z => (∫ θ, F z θ ∂σ 3) / (σ 3).real univ) = fun z => deriv (fun y => ∫ θ, F y θ ∂σ 3) z / (σ 3).real univ from funext fun _ => deriv_div_const _] at v
  have eq := (a.div_const ((σ 3).real univ)).unique v
  unfold m at eq
  rw [← mul_div_assoc] at eq
  exact (div_left_inj₀ area_pos.ne').mp eq

lemma Sol.pointwise (s : Sol c f g u) (x : X) {t r : ℝ} (ht : 0 < t) (θ : S 3) :
    Q u x c 1 (-c) 1 r t θ =
      c^2 * (r * lap (fun y => u y t) (x + r • θ.val) - Q u x 1 0 1 0 r t θ) := by
    have sym := s.symm (z := point x r t θ) ht time (radial θ)
    have tt : hess u (point x r t θ) time time = c^2 * lap (fun y => u y t) (x + r • θ.val) := s.tt _ ht
    simp only [Q,velocity,map_add,map_smul,show ∀ (A B : Z →L[ℝ] ℝ) (z : Z), (A+B) z = A z + B z from fun _ _ _ => rfl, show ∀ (k : ℝ) (A : Z →L[ℝ] ℝ) (z : Z), (k • A) z = k * A z from fun _ _ _ => rfl,
      smul_eq_mul,tt,sym]
    ring

lemma cancel_aux (A B L : S 3 → ℝ) (r c : ℝ)
    (e : ∀ θ, A θ = c^2 * (r * L θ - B θ))
    (li : Integrable L (σ 3)) (bi : Integrable B (σ 3))
    (b : (∫ θ, B θ ∂σ 3) = r * ∫ θ, L θ ∂σ 3) :
    (∫ θ, A θ ∂σ 3) = 0 := by
  rw [funext e,integral_const_mul,integral_sub (li.const_mul r) bi,integral_const_mul,b,sub_self,mul_zero]

lemma Sol.cancel (s : Sol c f g u) (x : X) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (∫ θ, Q u x c 1 (-c) 1 r t θ ∂σ 3) = 0 := by
  let L := fun θ : S 3 => lap (fun y => u y t) (x + r • θ.val)
  have li : Integrable L (σ 3) := by
    have lc := cont_lap (s.space ht)
    exact (lc.comp (by fun_prop : Continuous (fun θ : S 3 => x + r • θ.val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have qc := s.cQ x 1 0 1 0 continuous_id' (continuous_const (y := t)) (I := univ) (fun _ _ => ht.le)
  have ci := qc.comp_continuous (by fun_prop : Continuous fun θ : S 3 => (r,θ)) (fun _ => ⟨trivial,trivial⟩)
  change Continuous (fun θ => Q u x 1 0 1 0 r t θ) at ci
  exact cancel_aux (Q u x c 1 (-c) 1 r t) (Q u x 1 0 1 0 r t) L r c (s.pointwise x ht) li
    (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (s.radial2 x ht hr)

lemma Sol.char (s : Sol c f g u) (hc : 0 < c) (x : X) {T₀ : ℝ} (hT : 0<T₀) :
    (σ 3).real univ * (c * u x T₀) = ∫ θ, P u x c 1 (c*T₀) 0 θ ∂σ 3 := by
  let R := fun t => c*(T₀-t)
  let F := fun y => ∫ θ, P u x c 1 (R y) y θ ∂σ 3
  have cr : Continuous R := by unfold R; fun_prop
  have cf : ContinuousOn F (Icc 0 T₀) := by
    let τ := fun y : ℝ => max 0 y
    have ct : Continuous τ := by unfold τ; fun_prop
    have cp := s.cP x c 1 cr ct (I:=univ) (fun y _ => le_max_left 0 y)
    rw [univ_prod_univ, continuousOn_univ] at cp
    have a := continuous_parametric_integral_of_continuous (μ:=σ 3) (f := fun y => P u x c 1 (R y) (τ y)) cp isCompact_univ
    simp only [Measure.restrict_univ] at a
    exact a.continuousOn.congr (fun y hy => by simp [τ,max_eq_right hy.1,F])
  have d (y : ℝ) (hy : y ∈ Ioo 0 T₀) : HasDerivAt F 0 y := by
    have dr (z : ℝ) : HasDerivAt R (-c) z := by
      simpa [R] using (((hasDerivAt_id' z).const_sub T₀).const_mul c)
    have pos : ∀ t ∈ Ioo 0 T₀, 0 ≤ t := fun _ h => h.1.le
    have h := integrate isOpen_Ioo (s.cP x c 1 cr continuous_id' pos)
      (s.cQ x c 1 (-c) 1 cr continuous_id' pos)
      (fun z hz => s.dP x c 1 (dr z) (hasDerivAt_id' z) hz.1) hy
    rw [s.cancel x hy.1 (show 0 < R y from mul_pos hc (sub_pos.mpr hy.2))] at h
    exact h
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hT cf d
  have eq : F T₀ = F 0 := sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hT.ne'))
  simpa only [F,R,sub_self,mul_zero,sub_zero,P,point,zero_smul,zero_mul,zero_add,add_zero,integral_const,smul_eq_mul] using eq

lemma Sol.at0 (s : Sol c f g u) (x : X) (d : X) :
    grad u (x,0) (d,0) = deriv (fun r : ℝ => f (x + r • d)) 0 ∧
    grad u (x,0) time = g x := by
  have df : HasFDerivWithinAt (Function.uncurry u) (grad u (x,0)) Dm (x,0) :=
      (s.smooth.differentiableOn (by decide) _ ⟨trivial,mem_Ici.mpr le_rfl⟩).hasFDerivWithinAt
  have e : HasDerivAt (fun r : ℝ => (x + r • d,(0:ℝ))) (d,0) 0 :=
     (show HasDerivAt (fun r : ℝ => x+r • d) d 0 by simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x)).prodMk (hasDerivAt_const _ _)
  have df' : HasFDerivWithinAt (Function.uncurry u) (grad u (x,0)) Dm (x + (0:ℝ) • d,0) := by simpa
  have a := df'.comp_hasDerivWithinAt (f:=fun r : ℝ => (x+r • d,(0:ℝ))) 0 (e.hasDerivWithinAt (s:=univ)) (fun _ _ => ⟨trivial,mem_Ici.mpr le_rfl⟩)
  have a' := (a.hasDerivAt univ_mem).deriv
  simp only [Function.comp_def,Function.uncurry,s.init] at a'
  have dT : HasDerivWithinAt (fun r => (x,r)) time (Ici (0:ℝ)) 0 := ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)).hasDerivWithinAt
  have b : HasDerivWithinAt (u x) (grad u (x,0) time) (Ici 0) 0 := df.comp_hasDerivWithinAt 0 dT (fun _ ht => ⟨trivial,ht⟩)
  exact ⟨a'.symm,(b.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans ((s.vel x).derivWithin (uniqueDiffWithinAt_Ici _))⟩

theorem unique (hc : 0 < c) (hu : Sol c f g u) (hv : Sol c f g v) (x : X) (t : ℝ) (ht : 0 ≤ t) :
    u x t = v x t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [hu.init,hv.init]
  apply mul_left_cancel₀ hc.ne'
  apply mul_left_cancel₀ area_pos.ne'
  rw [hu.char hc x ht,hv.char hc x ht]
  apply integral_congr_ae
  filter_upwards with θ
  have a := hu.at0 (x + (c*t) • θ.val) θ.val
  have b := hv.at0 (x + (c*t) • θ.val) θ.val
  simp only [P,point,velocity,map_add,map_smul,one_smul,smul_eq_mul,hu.init,hv.init,radial,a.1,a.2,b.1,b.2]

end Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceUnique
