import Mathlib
import Arche.Lessons.Variations.Lemma
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.Energy

open Arche.Lessons.Variations
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

structure Autonomous (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  F : E → E → ℝ
  D : E → E → E →L[ℝ] ℝ
  cf : Continuous (Function.uncurry F)
  cd : Continuous (Function.uncurry D)
  diff : ∀ x v, HasFDerivAt (F x) (D x v) v

def J (a b : ℝ) (L : Autonomous E) (x v : ℝ → E) := ∫ t in a..b, L.F (x t) (v t)

def Minimum (a b : ℝ) (L : Autonomous E) (x v : ℝ → E) (ε : ℝ) :=
  ∀ y w : ℝ → E, ContinuousOn y (Icc a b) → ContinuousOn w (Icc a b) →
    (∀ t ∈ Icc a b, HasDerivWithinAt y (w t) (Icc a b) t) →
    y a = x a → y b = x b →
    (∀ t ∈ Icc a b, ‖y t - x t‖ < ε ∧ ‖w t - v t‖ < ε) →
    J a b L x v ≤ J a b L y w

def scale (w : ℝ → ℝ) (s t : ℝ) := 1 + s * w t
def speed (v : ℝ → E) (w : ℝ → ℝ) (s t : ℝ) := (scale w s t)⁻¹ • v t
def integrand (L : Autonomous E) (x v : ℝ → E) (w : ℝ → ℝ) (s t : ℝ) :=
  L.F (x t) (speed v w s t) * scale w s t
def rate (L : Autonomous E) (x v : ℝ → E) (w : ℝ → ℝ) (s t : ℝ) :=
  L.D (x t) (speed v w s t) ((-w t / scale w s t ^ 2) • v t) * scale w s t +
    L.F (x t) (speed v w s t) * w t

lemma parameter (L : Autonomous E) (x v : ℝ → E) (w : ℝ → ℝ) (s t : ℝ)
    (pos : 0 < scale w s t) :
    HasDerivAt (fun r => integrand L x v w r t) (rate L x v w s t) s := by
  have ds : HasDerivAt (fun r => scale w r t) (w t) s := by
    simpa [scale] using! ((hasDerivAt_id' s).mul_const (w t)).const_add 1
  have dv := (ds.inv pos.ne').smul_const (v t)
  exact ((L.diff (x t) (speed v w s t)).comp_hasDerivAt s dv).mul ds

lemma differentiate (L : Autonomous E) {x v : ℝ → E} (cx : Continuous x) (cv : Continuous v)
    {w : ℝ → ℝ} (cw : Continuous w)
    (hp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t, 0 < scale w s t) (a b : ℝ) :
    HasDerivAt (fun s => ∫ t in a..b, integrand L x v w s t)
      (∫ t in a..b, (L.F (x t) (v t) - L.D (x t) (v t) (v t)) * w t) 0 := by
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  let S := Icc (l/2) (r/2)
  have incl : S ⊆ Ioo l r := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hn : S ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have pos (s) (hs : s ∈ S) (t) : 0 < scale w s t := sub (incl hs) t
  let K := S ×ˢ uIcc a b
  have cs : ContinuousOn (fun p : ℝ × ℝ => scale w p.1 p.2) K := by unfold scale; fun_prop
  have ne (p : ℝ × ℝ) (h : p ∈ K) : scale w p.1 p.2 ≠ 0 := (pos p.1 h.1 p.2).ne'
  have cspd : ContinuousOn (fun p : ℝ × ℝ => speed v w p.1 p.2) K :=
    (cs.inv₀ ne).smul (cv.comp continuous_snd).continuousOn
  have cp := (cx.comp continuous_snd).continuousOn.prodMk cspd
  have cd : ContinuousOn (Function.uncurry (rate L x v w)) K := by
    have coeff := ((cw.comp continuous_snd).continuousOn.neg.div (cs.pow 2)
      (fun p h => pow_ne_zero 2 (ne p h)))
    exact (((L.cd.comp_continuousOn cp).clm_apply
      (coeff.smul (cv.comp continuous_snd).continuousOn)).mul cs).add
      ((L.cf.comp_continuousOn cp).mul (cw.comp continuous_snd).continuousOn)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn cd
  have cf (s) (hs : s ∈ S) : Continuous (integrand L x v w s) := by
    have c : Continuous (scale w s) := by unfold scale; fun_prop
    exact (L.cf.comp (cx.prodMk ((c.inv₀ (fun t => (pos s hs t).ne')).smul cv))).mul c
  have eq : rate L x v w 0 = fun t => (L.F (x t) (v t) - L.D (x t) (v t) (v t)) * w t := by
    ext t
    simp [rate,speed,scale]
    ring
  have c0 : Continuous (rate L x v w 0) := by
    rw [eq]
    exact ((L.cf.comp (cx.prodMk cv)).sub ((L.cd.comp (cx.prodMk cv)).clm_apply cv)).mul cw
  rw [← eq]
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand L x v w) (F' := rate L x v w) (bound := fun _ => C) hn
    (Filter.eventually_of_mem hn fun s hs => (cf s hs).aestronglyMeasurable)
    ((cf 0 (mem_of_mem_nhds hn)).intervalIntegrable _ _) c0.aestronglyMeasurable
    (.of_forall fun t ht s hs => hC (s,t) ⟨hs,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (.of_forall fun t _ s hs => parameter L x v w s t (pos s hs t))).2

def phi (u : ℝ → ℝ) (s t : ℝ) := t + s * u t

lemma close {x v : ℝ → E} (cx : Continuous x) (cv : Continuous v)
    {u w : ℝ → ℝ} (cu : Continuous u) (cw : Continuous w) {ε : ℝ} (he : 0 < ε)
    (a b : ℝ) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      ‖x t - x (phi u s t)‖ < ε ∧ ‖speed v w s t - v (phi u s t)‖ < ε := by
  let N := {p : ℝ × ℝ | ‖x p.2 - x (phi u p.1 p.2)‖ < ε ∧
    ‖speed v w p.1 p.2 - v (phi u p.1 p.2)‖ < ε}
  have sub : {(0 : ℝ)} ×ˢ Icc a b ⊆ interior N := by
    rintro ⟨s,t⟩ ⟨(rfl : s = 0),_⟩
    have c : Continuous (Function.uncurry (phi u)) := by unfold Function.uncurry phi; fun_prop
    have sp : ContinuousAt (Function.uncurry (speed v w)) (0,t) := by
      have cs : Continuous (Function.uncurry (scale w)) := by unfold Function.uncurry scale; fun_prop
      exact (cs.continuousAt.inv₀ (by simp [scale])).smul (cv.comp continuous_snd).continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    have h1 := ((cx.comp continuous_snd).sub (cx.comp c)).norm.continuousAt (x := (0,t))
    have h2 := (sp.sub (cv.comp c).continuousAt).norm
    filter_upwards [h1.eventually (gt_mem_nhds (by simpa [phi] using he)),
      h2.eventually (gt_mem_nhds (by simpa [speed,scale,phi] using he))] with p hp hq
    exact ⟨hp,hq⟩
  obtain ⟨U,V,ho,_,hs,ht,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior sub
  filter_upwards [ho.mem_nhds (hs (mem_singleton _))] with s hU t hT
  exact interior_subset (h (show (s,t) ∈ U ×ˢ V from ⟨hU,ht hT⟩))

set_option maxHeartbeats 600000 in
lemma changeTime (ab : a < b) (L : Autonomous E) {x v : ℝ → E}
    (cx : Continuous x) (cv : Continuous v)
    (dx : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
    {ε : ℝ} (minim : Minimum a b L x v ε)
    {u w : ℝ → ℝ} (cw : Continuous w) (du : ∀ t, HasDerivAt u (w t) t)
    (left : u a = 0) (right : u b = 0) (s : ℝ) (pos : ∀ t, 0 < scale w s t)
    (near : ∀ t ∈ Icc a b, ‖x t - x (phi u s t)‖ < ε ∧
      ‖speed v w s t - v (phi u s t)‖ < ε) :
    J a b L x v ≤ ∫ t in a..b, integrand L x v w s t := by
  let f := phi u s
  have df (t) : HasDerivAt f (scale w s t) t := (hasDerivAt_id' t).add ((du t).const_mul s)
  have cs : Continuous (scale w s) := by unfold scale; fun_prop
  have smooth : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun t => (df t).differentiableAt,by rw [show deriv f = scale w s from funext fun t => (df t).deriv]; exact cs⟩
  have mono : StrictMono f := strictMono_of_deriv_pos fun t => by rw [(df t).deriv]; exact pos t
  have fa : f a = a := by simp [f,phi,left]
  have fb : f b = b := by simp [f,phi,right]
  have img : f '' Icc a b = Icc a b := by
    rw [smooth.continuous.image_Icc_of_strictMono mono,fa,fb]
  let g := Function.invFun f
  have gf : Function.LeftInverse g f := Function.leftInverse_invFun mono.injective
  have pre (t) (ht : t ∈ Icc a b) : ∃ r ∈ Icc a b, f r = t := by
    change t ∈ f '' Icc a b
    rwa [img]
  have gm : MapsTo g (Icc a b) (Icc a b) := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := pre t ht
    rwa [gf r]
  have dg (t) (ht : t ∈ Icc a b) : HasDerivAt g (scale w s (g t))⁻¹ t := by
    obtain ⟨r,hr,rfl⟩ := pre t ht
    rw [gf r]
    exact ((smooth.contDiffAt.hasStrictDerivAt (df r) (by norm_num)).to_local_left_inverse
      (pos r).ne' (.of_forall gf)).hasDerivAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (dg t ht).continuousAt.continuousWithinAt
  let y := x ∘ g
  let z := speed v w s ∘ g
  have cy : ContinuousOn y (Icc a b) := cx.comp_continuousOn cg
  have cz : ContinuousOn z (Icc a b) :=
    ((cs.inv₀ (fun t => (pos t).ne')).smul cv).comp_continuousOn cg
  have dy (t) (ht : t ∈ Icc a b) : HasDerivWithinAt y (z t) (Icc a b) t :=
    (dx _ (gm ht)).scomp t (dg t ht).hasDerivWithinAt gm
  have bound : J a b L x v ≤ J a b L y z := by
    apply minim y z cy cz dy
    · exact congrArg x (show g a = a by simpa [fa] using gf a)
    · exact congrArg x (show g b = b by simpa [fb] using gf b)
    intro t ht
    obtain ⟨r,hr,rfl⟩ := pre t ht
    simp only [y,z,Function.comp_apply,gf r]
    exact near r hr
  let H := fun t => L.F (y t) (z t)
  have ch : ContinuousOn H (f '' uIcc a b) := by
    rw [uIcc_of_le ab.le,img]
    exact L.cf.comp_continuousOn (cy.prodMk cz)
  have eq := integral_comp_mul_deriv' (fun t _ => df t) cs.continuousOn ch
  rw [fa,fb] at eq
  have res : J a b L y z = ∫ t in a..b, integrand L x v w s t := by
    change (∫ t in a..b, H t) = _
    rw [← eq]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [H,y,z,Function.comp_apply,gf t,integrand]
  exact bound.trans_eq res

/-- ana.variations.energy.proof. Time variations of a C¹ minimizer,
including uniform control on the closed interval. -/
theorem energy (ab : a < b) (L : Autonomous E) {x v : ℝ → E}
    (cx : Continuous x) (cv : Continuous v)
    (dx : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
    {ε : ℝ} (he : 0 < ε) (minim : Minimum a b L x v ε) :
    ∃ c, ∀ t ∈ Icc a b, L.D (x t) (v t) (v t) - L.F (x t) (v t) = c := by
  let h := fun t => L.F (x t) (v t) - L.D (x t) (v t) (v t)
  have ch : Continuous h := (L.cf.comp (cx.prodMk cv)).sub ((L.cd.comp (cx.prodMk cv)).clm_apply cv)
  suffices ∃ c, ∀ t ∈ Icc a b, h t = c by
    obtain ⟨c,hc⟩ := this
    exact ⟨-c,fun t ht => by rw [← hc t ht]; unfold h; ring⟩
  apply Lemma.duBois ab ch.continuousOn
  intro η d test
  obtain ⟨cd,dη,l,r⟩ := test
  let k := fun t => max a (min t b)
  have mk : ∀ t, k t ∈ Icc a b := fun t => ⟨le_max_left _ _,max_le ab.le (min_le_right _ _)⟩
  let w := d ∘ k
  have cw : Continuous w := cd.comp_continuous (by unfold k; fun_prop) mk
  have eq (t) (ht : t ∈ Icc a b) : w t = d t := by simp [w,k,min_eq_left ht.2,max_eq_right ht.1]
  let u := fun t => ∫ r in a..t, w r
  have du (t) : HasDerivAt u (w t) t := integral_hasDerivAt_right
    (cw.intervalIntegrable _ _) (cw.stronglyMeasurableAtFilter _ _) cw.continuousAt
  have cu := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have right : u b = 0 := by
    have ft := integral_eq_sub_of_hasDerivAt_of_le (f := η) (f' := d) ab.le
      (fun t ht => (dη t ht).continuousWithinAt)
      (fun t ht => (dη t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (cd.intervalIntegrable_of_Icc ab.le)
    rw [r,l,sub_zero] at ft
    exact (intervalIntegral.integral_congr (by rw [uIcc_of_le ab.le]; exact eq)).trans ft
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t, 0 < scale w s t := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cd
    have c : Continuous (fun s : ℝ => ‖s‖ * C) := by fun_prop
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ * C < 1))]
      with s hs t
    have lt : |s*w t| < 1 := by
      rw [← Real.norm_eq_abs,norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC _ (mk t)) (norm_nonneg s)) hs
    unfold scale
    linarith [(abs_lt.mp lt).1]
  have localMin : IsLocalMin (fun s => ∫ t in a..b, integrand L x v w s t) 0 := by
    filter_upwards [hp,close cx cv cu cw he a b] with s pos near
    have h0 : integrand L x v w 0 = fun t => L.F (x t) (v t) := by
      ext t; simp [integrand,speed,scale]
    rw [h0]
    exact changeTime ab L cx cv dx minim cw du (by simp [u]) right s pos near
  have zero := localMin.hasDerivAt_eq_zero (differentiate L cx cv cw hp a b)
  refine Eq.trans (intervalIntegral.integral_congr ?_) zero
  rw [uIcc_of_le ab.le]
  intro t ht
  simp only [eq t ht,h]


/-- ana.variations.energy.proof, mechanical specialization of the conserved expression. -/
theorem mechanical {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Autonomous H) (m : ℝ) (V : H → ℝ)
    (form : ∀ x v, L.F x v = m / 2 * ‖v‖ ^ 2 - V x) (x v : H) :
    L.D x v v - L.F x v = m / 2 * ‖v‖ ^ 2 + V x := by
  have line : HasDerivAt (fun s : ℝ => s • v) v 1 := by
    simpa using! (hasDerivAt_id' (1 : ℝ)).smul_const v
  have d : HasFDerivAt (L.F x) (L.D x v) ((1 : ℝ) • v) := by
    rw [one_smul]; exact L.diff _ _
  have one := d.comp_hasDerivAt 1 line
  simp only [Function.comp_def,form] at one
  have eq := one.unique ((line.norm_sq.const_mul (m/2)).sub_const (V x))
  rw [one_smul,real_inner_self_eq_norm_sq] at eq
  rw [eq,form]
  ring

end Arche.Lessons.Variations.Energy
