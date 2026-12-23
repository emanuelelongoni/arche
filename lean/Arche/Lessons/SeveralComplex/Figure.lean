import Mathlib

namespace Arche.Lessons.SeveralComplex.Figure
noncomputable section
open Real Complex Metric Set

def D (r : ℝ) := {p : ℂ × ℂ | ‖p.1‖ < r ∧ ‖p.2‖ < 1}
def H := {p : ℂ × ℂ | p ∈ D 1 ∧ (‖p.2‖ < 1/2 ∨ 1/2 < ‖p.1‖)}

def holo (f : ℂ × ℂ → ℂ) :=
  ContinuousOn f H ∧ ∀ p ∈ H, DifferentiableAt ℂ (fun z => f (z,p.2)) p.1 ∧
    DifferentiableAt ℂ (fun w => f (p.1,w)) p.2

def F (f : ℂ × ℂ → ℂ) (r : ℝ) (z w : ℂ) :=
  (2 * π * I : ℂ)⁻¹ * (∮ t in C(0,r), (t-z)⁻¹ • f (t,w))

variable {r : ℝ} {f : ℂ × ℂ → ℂ} {z w : ℂ}

/-- x.ana.several-complex.figure.solution, step 1 in the first variable. -/
theorem first (hr : 1/2 < r) (hr' : r < 1) (hf : holo f)
    (hz : ‖z‖ < r) (hw : ‖w‖ < 1) :
    DifferentiableAt ℂ (fun u => F f r u w) z := by
  have pos : 0 ≤ r := by linarith
  have maps : MapsTo (fun t => (t,w)) (sphere (0 : ℂ) r) H := by
    intro t ht
    have e : ‖t‖ = r := by simpa [mem_sphere] using ht
    exact ⟨⟨e.trans_lt hr',hw⟩, Or.inr (hr.trans_eq e.symm)⟩
  have hc : ContinuousOn (fun t => f (t,w)) (sphere (0 : ℂ) r) :=
    hf.1.comp (continuous_id.prodMk continuous_const).continuousOn maps
  have off : z ∉ sphere (0 : ℂ) |r| := by
    simpa [mem_sphere, abs_of_nonneg pos] using hz.ne
  exact (Complex.hasDerivAt_circleIntegral_sub_inv_smul
    (hc.circleIntegrable pos) off).differentiableAt.const_mul _

/-- x.ana.several-complex.figure.solution, Cauchy agreement on the strip. -/
theorem strip (hr' : r < 1) (hf : holo f) (hz : ‖z‖ < r) (hw : ‖w‖ < 1/2) :
    F f r z w = f (z,w) := by
  have hd : DifferentiableOn ℂ (fun t => f (t,w)) (closedBall 0 r) := by
    intro t ht
    have ht' : ‖t‖ ≤ r := by simpa [mem_closedBall] using ht
    have mem : (t,w) ∈ H := ⟨⟨ht'.trans_lt hr',by change ‖w‖ < 1; linarith⟩,Or.inl hw⟩
    exact (hf.2 _ mem).1.differentiableWithinAt
  have inside : z ∈ ball (0 : ℂ) r := by simpa [mem_ball] using hz
  rw [F, hd.circleIntegral_sub_inv_smul inside]
  simp [smul_eq_mul, ← mul_assoc, Real.pi_ne_zero]

/-- x.ana.several-complex.figure.solution, move vertically to the central disc. -/
theorem overlap (hr : 1/2 < r) (hr' : r < 1) : IsPreconnected (D r ∩ H) := by
  apply isPreconnected_of_forall ((0,0) : ℂ × ℂ)
  rintro ⟨z,w⟩ ⟨⟨hz,hw⟩,_,alt⟩
  change ‖z‖ < r at hz
  change ‖w‖ < 1 at hw
  change ‖w‖ < 1/2 ∨ 1/2 < ‖z‖ at alt
  let b : ℝ := if 1/2 < ‖z‖ then 1 else 1/2
  have hb : 0 < b := by unfold b; split <;> norm_num
  have wb : ‖w‖ < b := by unfold b; split <;> tauto
  let A := ball (0 : ℂ) r ×ˢ ({0} : Set ℂ)
  let B := ({z} : Set ℂ) ×ˢ ball (0 : ℂ) b
  have ca : IsPreconnected A :=
    (convex_ball (0 : ℂ) r).isPreconnected.prod isPreconnected_singleton
  have cb : IsPreconnected B :=
    isPreconnected_singleton.prod (convex_ball (0 : ℂ) b).isPreconnected
  have az : (z,(0 : ℂ)) ∈ A := by simp [A,mem_ball,hz]
  have bz : (z,(0 : ℂ)) ∈ B := by simp [B,mem_ball,hb]
  refine ⟨A ∪ B, ?_, Or.inl ?_, Or.inr ?_, ca.union _ az bz cb⟩
  · rintro ⟨u,v⟩ h
    simp only [A,B,mem_union,mem_prod,mem_ball,dist_zero_right,mem_singleton_iff] at h
    rcases h with ⟨hu,rfl⟩ | ⟨rfl,hv⟩
    · exact ⟨⟨hu, by simp⟩, ⟨hu.trans hr', by simp⟩, Or.inl (by norm_num)⟩
    · unfold b at hv
      split at hv
      · exact ⟨⟨hz,hv⟩,⟨hz.trans hr',hv⟩,Or.inr (by assumption)⟩
      · have hv' : ‖v‖ < 1 := by linarith
        exact ⟨⟨hz,hv'⟩,⟨hz.trans hr',hv'⟩,Or.inl hv⟩
  · have rp : 0 < r := by linarith
    simp [A,mem_ball,rp]
  · simp [B,mem_ball,wb]

/-- x.ana.several-complex.figure.solution, the domains cover the bidisc. -/
theorem cover (hr : 1/2 < r) (hr' : r < 1) : H ∪ D r = D 1 := by
  ext p
  constructor
  · rintro (h|h)
    · exact h.1
    · exact ⟨h.1.trans hr',h.2⟩
  · intro h
    by_cases hz : ‖p.1‖ < r
    · exact Or.inr ⟨hz,h.2⟩
    · exact Or.inl ⟨h,Or.inr (hr.trans_le (le_of_not_gt hz))⟩

open MeasureTheory
lemma onCircle (hr : 1/2 < r) (hr' : r < 1) {t : ℂ} (ht : t ∈ sphere (0 : ℂ) r)
    (hw : ‖w‖ < 1) : (t,w) ∈ H := by
  have e : ‖t‖ = r := by simpa [mem_sphere] using ht
  exact ⟨⟨e.trans_lt hr',hw⟩, Or.inr (hr.trans_eq e.symm)⟩

lemma kernelNe {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) (hz : ‖z‖ < a) :
    circleMap 0 a θ - z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  rw [← e, norm_circleMap_zero, abs_of_nonneg ha] at hz
  exact lt_irrefl _ hz

lemma joint (hr : 1/2 < r) (hr' : r < 1) (hf : holo f) :
    ContinuousOn (fun p : ℂ × ℂ => F f r p.1 p.2) (D r) := by
  have pos : 0 ≤ r := by linarith
  let G := fun (p : D r) (θ : ℝ) => deriv (circleMap 0 r) θ •
    ((circleMap 0 r θ - p.val.1)⁻¹ • f (circleMap 0 r θ,p.val.2))
  have cg : Continuous G.uncurry := by
    have cf : Continuous (fun q : D r × ℝ => f (circleMap 0 r q.2,q.1.val.2)) :=
      hf.1.comp_continuous (( (continuous_circleMap 0 r).comp continuous_snd).prodMk
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)))
        (fun q => onCircle hr hr' (circleMap_mem_sphere _ pos _) q.1.property.2)
    simp only [G,deriv_circleMap]
    exact (((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const).smul
      ((((continuous_circleMap 0 r).comp continuous_snd).sub
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))).inv₀
          (fun q => kernelNe pos _ q.1.property.1) |>.smul cf)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := G) cg 0 (2*π))

lemma swap {s : ℝ} {g : ℂ → ℂ → ℂ}
    (hc : Continuous (fun q : ℝ × ℝ => g (circleMap 0 r q.1) (circleMap 0 s q.2))) :
    (∮ t in C(0,r), ∮ u in C(0,s), g t u) =
      (∮ u in C(0,s), ∮ t in C(0,r), g t u) := by
  let A := fun x y => deriv (circleMap 0 r) x • (deriv (circleMap 0 s) y •
    g (circleMap 0 r x) (circleMap 0 s y))
  have ca : Continuous A.uncurry := by
    simp only [A,deriv_circleMap]
    exact (((continuous_circleMap 0 r).comp continuous_fst).mul continuous_const).smul
      ((((continuous_circleMap 0 s).comp continuous_snd).mul continuous_const).smul hc)
  have hi : IntegrableOn A.uncurry (uIoc 0 (2*π) ×ˢ uIoc 0 (2*π)) :=
    (ca.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  convert intervalIntegral_intervalIntegral_swap (F := A) hi using 1
  · simp only [A,circleIntegral,intervalIntegral.integral_smul]
  · simp only [A,circleIntegral,smul_eq_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    exact mul_left_comm _ _ _

lemma second (hr : 1/2 < r) (hr' : r < 1) (hf : holo f)
    (hz : ‖z‖ < r) (hw : ‖w‖ < 1) : DifferentiableAt ℂ (F f r z) w := by
  obtain ⟨s,hs,hs'⟩ := exists_between hw
  have sp := (norm_nonneg w).trans hs.le
  have rp := (norm_nonneg z).trans hz.le
  let k := fun t => (t-z)⁻¹
  let B := fun u => ∮ t in C(0,r), k t • f (t,u)
  let c : ℂ := 2 * π * I
  have cn : c ≠ 0 := by simp [c,Real.pi_ne_zero]
  have bc : ContinuousOn B (sphere 0 s) := by
    have hc := (joint hr hr' hf).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun u => (z,u)) (sphere (0 : ℂ) s) (D r) from by
        intro u hu
        exact ⟨hz, (show ‖u‖ = s by simpa [mem_sphere] using hu).trans_lt hs'⟩)
    have eq : B = fun u => c * F f r z u := by
      funext u
      change B u = c * (c⁻¹ * B u)
      rw [mul_inv_cancel_left₀ cn]
    rw [eq]
    exact continuousOn_const.mul hc
  have localEq : ∀ v : ℂ, ‖v‖ < s →
      (∮ u in C(0,s), (u-v)⁻¹ • B u) = c • B v := by
    intro v hv
    let g := fun t u => (u-v)⁻¹ • (k t • f (t,u))
    have cont : Continuous (fun q : ℝ × ℝ => g (circleMap 0 r q.1) (circleMap 0 s q.2)) := by
      have cr := (continuous_circleMap 0 r).comp (continuous_fst (Y := ℝ))
      have cs := (continuous_circleMap 0 s).comp (continuous_snd (X := ℝ))
      have cf := hf.1.comp_continuous (cr.prodMk cs) (fun q =>
        onCircle hr hr' (circleMap_mem_sphere _ rp _) (by
          change ‖circleMap 0 s q.2‖ < 1
          rwa [norm_circleMap_zero,abs_of_nonneg sp]))
      exact ((cs.sub continuous_const).inv₀ (fun q => kernelNe sp _ hv)).smul
        (((cr.sub continuous_const).inv₀ (fun q => kernelNe rp _ hz)).smul cf)
    have sw := swap (g := g) (r := r) (s := s) cont
    simp only [g,circleIntegral.integral_smul] at sw
    unfold B
    rw [← sw, ← circleIntegral.integral_smul]
    apply circleIntegral.integral_congr rp
    intro t ht
    have hd : DifferentiableOn ℂ (fun u => k t • f (t,u)) (closedBall 0 s) := by
      intro u hu
      have hu' : ‖u‖ ≤ s := by simpa [mem_closedBall] using hu
      exact ((hf.2 _ (onCircle hr hr' ht (hu'.trans_lt hs'))).2.const_smul
        (k t)).differentiableWithinAt
    exact hd.circleIntegral_sub_inv_smul (by simpa [mem_ball] using hv)
  have off : w ∉ sphere (0 : ℂ) |s| := by simpa [mem_sphere,abs_of_nonneg sp] using hs.ne
  have diff := (Complex.hasDerivAt_circleIntegral_sub_inv_smul (bc.circleIntegrable sp)
    off).differentiableAt
  have db : DifferentiableAt ℂ B w := by
    apply (diff.const_mul c⁻¹).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hs] with v hv
    change B v = c⁻¹ * (∮ u in C(0,s), (u-v)⁻¹ • B u)
    rw [localEq v hv,smul_eq_mul,inv_mul_cancel_left₀ cn]
  exact db.const_mul c⁻¹


lemma agreement (hr : 1/2 < r) (hr' : r < 1) (hf : holo f) :
    EqOn (fun p => F f r p.1 p.2) f (D r ∩ H) := by
  rintro ⟨z,w⟩ ⟨⟨hz,hw⟩,h⟩
  rcases h.2 with small | big
  · exact strip hr' hf hz small
  let V := {u : ℂ | ‖u‖ < 1}
  have vo : IsOpen V := isOpen_lt continuous_norm continuous_const
  have vc : IsPreconnected V := by
    simpa [V,ball,dist_zero_right] using (convex_ball (0 : ℂ) 1).isPreconnected
  have a : DifferentiableOn ℂ (F f r z) V :=
    fun _ hu => (second hr hr' hf hz hu).differentiableWithinAt
  have b : DifferentiableOn ℂ (fun u => f (z,u)) V := by
    intro u hu
    have mem : (z,u) ∈ H := ⟨⟨h.1.1,hu⟩, Or.inr big⟩
    exact (hf.2 _ mem).2.differentiableWithinAt
  have zero : (0 : ℂ) ∈ V := by simp [V]
  refine (a.analyticOnNhd vo).eqOn_of_preconnected_of_eventuallyEq
    (b.analyticOnNhd vo) vc zero ?_ (show w ∈ V from hw)
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(0 : ℂ)‖ < 1/2 by norm_num)] with u hu
  exact strip hr' hf hz hu

def regular (g : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :=
  ContinuousAt g p ∧ DifferentiableAt ℂ (fun z => g (z,p.2)) p.1 ∧
    DifferentiableAt ℂ (fun w => g (p.1,w)) p.2

open Filter Topology
lemma transfer {p : ℂ × ℂ} {g : ℂ × ℂ → ℂ} (h : regular f p)
    (e : g =ᶠ[𝓝 p] f) : regular g p := by
  have t₁ : Tendsto (fun z : ℂ => (z,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have t₂ : Tendsto (fun w : ℂ => (p.1,w)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact ⟨h.1.congr e.symm,h.2.1.congr_of_eventuallyEq (e.comp_tendsto t₁),
    h.2.2.congr_of_eventuallyEq (e.comp_tendsto t₂)⟩

/-- x.ana.several-complex.figure.solution. Glue the Cauchy integral and
the original function using agreement on every vertical fibre of the overlap. -/
theorem extension (hf : holo f) :
    ∃ g, (∀ p ∈ D 1, regular g p) ∧ EqOn g f H := by
  classical
  let r : ℝ := 3/4
  have hr : 1/2 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  have od : ∀ a, IsOpen (D a) := fun _ =>
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have oh : IsOpen H := by
    change IsOpen (D 1 ∩ ({p : ℂ × ℂ | ‖p.2‖ < 1/2} ∪ {p : ℂ × ℂ | 1/2 < ‖p.1‖}))
    exact (od 1).inter ((isOpen_lt continuous_snd.norm continuous_const).union
      (isOpen_lt continuous_const continuous_fst.norm))
  let g := fun p : ℂ × ℂ => if p ∈ H then f p else F f r p.1 p.2
  have eh : EqOn g f H := fun _ h => by simp [g,h]
  have ed : EqOn g (fun p => F f r p.1 p.2) (D r) := by
    intro p hp
    by_cases h : p ∈ H
    · exact (eh h).trans (agreement hr hr' hf ⟨hp,h⟩).symm
    · simp [g,h]
  refine ⟨g, ?_, eh⟩
  intro p hp
  rw [← cover hr hr'] at hp
  rcases hp with h|h
  · exact transfer (f := f) ⟨hf.1.continuousAt (oh.mem_nhds h),hf.2 p h⟩
      (eh.eventuallyEq_of_mem (oh.mem_nhds h))
  · have m := (od r).mem_nhds h
    exact transfer (f := fun q => F f r q.1 q.2)
      ⟨(joint hr hr' hf).continuousAt m, first hr hr' hf h.1 h.2, second hr hr' hf h.1 h.2⟩
      (ed.eventuallyEq_of_mem m)

end
end Arche.Lessons.SeveralComplex.Figure
