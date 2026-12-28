import Arche.Lessons.Astra.GeoEight1.Paths
open Complex Set MeasureTheory Filter Topology Metric
noncomputable section
namespace Arche.Lessons.Astra.GeoEight1.Deform
open Shared Paths

lemma op : IsOpen H := isOpen_lt continuous_const continuous_im

/-- Transport a primitive from the unit disc to the upper half-plane. -/
lemma primitive {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F H) :
    ∃ G : ℂ → ℂ, ∀ z ∈ H, HasDerivAt G (F z) z := by
  let g : ℂ → ℂ := fun u => I * (1+u)/(1-u)
  let k : ℂ → ℂ := fun z => (z-I)/(z+I)
  let D := ball (0:ℂ) 1
  have gn (u : ℂ) (hu : u ∈ D) : 1-u ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e] at hu
    simp [D] at hu
  have kn (z : ℂ) (hz : z ∈ H) : z+I ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    simp at this
    exact (show 0 < z.im from hz).not_ge (by linarith)
  have gd : DifferentiableOn ℂ g D := by
    intro u hu
    exact DifferentiableAt.differentiableWithinAt (by unfold g; fun_prop (disch := exact gn u hu))
  have gd' := gd.deriv isOpen_ball
  have gm : MapsTo g D H := by
    intro u hu
    change 0 < (g u).im
    have h : ‖u‖ < 1 := by simpa [D] using hu
    have h' : normSq u < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
    simp only [g,div_im, ← sub_div]
    apply div_pos _ (normSq_pos.mpr (gn u hu))
    simp [mul_re,mul_im]
    rw [normSq_apply] at h'
    nlinarith
  have km : MapsTo k H D := by
    intro z hz
    change 0 < z.im at hz
    simp only [D,mem_ball,dist_zero_right,k,norm_div]
    rw [div_lt_one (norm_pos_iff.mpr (kn z hz))]
    have e : normSq (z-I) < normSq (z+I) := by
      simp only [normSq_apply,sub_re,sub_im,add_re,add_im,I_re,I_im]
      nlinarith
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg (z-I),norm_nonneg (z+I)]
  have gk (z) (hz : z ∈ H) : g (k z) = z := by
    have a := gn _ (km hz)
    unfold g
    rw [div_eq_iff a]
    unfold k
    have := kn z hz
    field_simp
    ring
  obtain ⟨G,hG⟩ := ((hf.comp gd gm).mul gd').isExactOn_ball
  refine ⟨G ∘ k, fun z hz => ?_⟩
  have hk : DifferentiableAt ℂ k z := by unfold k; fun_prop (disch := exact kn z hz)
  have id' : deriv g (k z) * deriv k z = 1 := by
    have hc := ((gd.differentiableAt (isOpen_ball.mem_nhds (km hz))).hasDerivAt.comp z hk.hasDerivAt)
    exact hc.unique ((hasDerivAt_id' z).congr_of_eventuallyEq
      ((op.eventually_mem hz).mono fun u hu => gk u hu))
  have hc := (hG _ (km hz)).comp z hk.hasDerivAt
  simpa only [Pi.mul_apply,Function.comp_apply,gk z hz,mul_assoc,id',mul_one] using hc

def cap (b : ℝ) : Set ℂ := H ∩ closedBall ((b:ℂ)+I) 1

lemma member (b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    z ∈ cap b ↔ normSq (z-b) ≤ 2*z.im := by
  have h : z ∈ H := hz
  simp only [cap, mem_inter_iff,h,true_and,mem_closedBall,dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq]
  simp only [normSq_apply,sub_re,sub_im,add_re,add_im,I_re,I_im,ofReal_im,ofReal_re]
  constructor <;> intro e <;> linarith

lemma convex (b : ℝ) : Convex ℝ (cap b) :=
  (convex_halfSpace_im_gt 0).inter (convex_closedBall _ _)

variable {ε : ℂ} {ρ : ℂ → ℂ} {C : ℝ}

def integrand (ε : ℂ) (ρ : ℂ → ℂ) (b : ℝ) (s z : ℂ) : ℂ :=
  Phi ε ρ (z-b) * ker s z

lemma reflect (z : ℂ) : (invS z).im = z.im / normSq z := by
  simp [invS, neg_div]

lemma analytic (d : Data ε ρ C) (b : ℝ) (s : ℂ) :
    DifferentiableOn ℂ (integrand ε ρ b s) H := by
  intro z hz
  have hi : 0 < (z-b).im := by simpa using (show 0 < z.im from hz)
  have hn : z-b ≠ 0 := by intro e; simp [e] at hi
  have hr : invS (z-b) ∈ H := by
    change 0 < (invS (z-b)).im
    rw [reflect]
    exact div_pos hi (normSq_pos.mpr hn)
  have hρ := d.hol.differentiableAt (op.mem_nhds hr)
  apply DifferentiableAt.differentiableWithinAt
  unfold integrand Phi Paths.ker
  unfold invS at hρ ⊢
  fun_prop (disch := exact hn)

lemma small (d : Data ε ρ C) (b s : ℝ) (hs : 0 ≤ s)
    (z : ℂ) (hz : z ∈ cap b) : ‖integrand ε ρ b s z‖ ≤ 4*C := by
  have hi : 0 < z.im := hz.1
  have hb := (member b hi).mp hz
  have hp : (z-b) ≠ 0 := by intro e; rw [sub_eq_zero.mp e] at hi; simp at hi
  have hm : 1/2 ≤ (invS (z-b)).im := by
    rw [reflect, le_div_iff₀ (normSq_pos.mpr hp),sub_im,ofReal_im]
    linarith
  have hn := d.bound _ hm
  have hn' : ‖ρ (invS (z-b))‖ ≤ C := hn.trans
    (mul_le_of_le_one_right d.nonneg (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (by linarith))))
  have hq : normSq (z-b) ≤ 4 := by
    rw [normSq_apply, sub_im, ofReal_im] at hb ⊢
    nlinarith [sq_nonneg (z.re - b), show (z-b).re = z.re - b by simp,
      sq_nonneg ((z-b).re)]
  have he : ‖ε‖ = 1 := by rcases d.sign with e | e <;> simp [e]
  have hk : ‖Paths.ker s z‖ ≤ 1 := by
    rw [Paths.ker,norm_exp,Real.exp_le_one_iff]
    simp [mul_re,mul_im]
    exact mul_nonneg (mul_nonneg Real.pi_pos.le hs) hi.le
  simp only [integrand,Phi,norm_mul,he,one_mul,norm_pow,← normSq_eq_norm_sq]
  exact (mul_le_of_le_one_right (mul_nonneg (normSq_nonneg _) (norm_nonneg _)) hk).trans
    (mul_le_mul hq hn' (norm_nonneg _) (by norm_num))

lemma compare {b : ℝ} {F G : ℂ → ℂ} {M : ℝ}
    (hG : ∀ z ∈ H, HasDerivAt G (F z) z)
    (bound : ∀ z ∈ cap b, ‖F z‖ ≤ M)
    (p q dp dq : ℝ → ℂ)
    (hp : MapsTo p U (cap b)) (hq : MapsTo q U (cap b))
    (p0 : Tendsto p (𝓝[>] 0) (𝓝 (b:ℂ))) (q0 : Tendsto q (𝓝[>] 0) (𝓝 (b:ℂ)))
    (d1 : ∀ t ∈ U, HasDerivAt p (dp t) t) (d2 : ∀ t ∈ U, HasDerivAt q (dq t) t)
    (i1 : IntegrableOn (fun t => dp t * F (p t)) U)
    (i2 : IntegrableOn (fun t => dq t * F (q t)) U) :
    (∫ t in U, dp t * F (p t)) - (∫ t in U, dq t * F (q t)) = G (p 1) - G (q 1) := by
  have der (t) (ht : t ∈ U) :
      HasDerivAt (fun u => G (p u) - G (q u)) (dp t * F (p t) - dq t * F (q t)) t :=
    ((hG _ (hp ht).1).scomp t (d1 t ht)).sub ((hG _ (hq ht).1).scomp t (d2 t ht))
  have start : Tendsto (fun u => G (p u) - G (q u)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u => M * ‖p u - q u‖) ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact (convex b).norm_image_sub_le_of_norm_hasDerivWithin_le (s := cap b) (f := G) (f' := F)
        (fun z hz => (hG z hz.1).hasDerivWithinAt) bound (hq ht) (hp ht)
    · simpa using (p0.sub q0).norm.const_mul M
  have finish := (der 1 ⟨zero_lt_one, le_rfl⟩).continuousAt.continuousWithinAt (s := Iio 1)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun t ht => der t ⟨ht.1,ht.2.le⟩)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (i1.sub i2))
    start finish
  rw [intervalIntegral.integral_of_le zero_le_one, sub_zero] at e
  rw [← integral_sub i1 i2]
  exact e

lemma pathInt (d : Data ε ρ C) (b s : ℝ) (hs : 0 ≤ s)
    (p dp : ℝ → ℂ) (hp : MapsTo p U (cap b)) (cp : ContinuousOn p U)
    (cd : ContinuousOn dp (Icc 0 1)) :
    IntegrableOn (fun t => dp t * integrand ε ρ b s (p t)) U := by
  have c := (analytic d b s).continuousOn.comp cp (fun t ht => (hp ht).1)
  have f := (cd.mono (show U ⊆ Icc 0 1 from Ioc_subset_Icc_self)).mul c
  have i : IntegrableOn (fun t => ‖dp t‖ * (4*C)) (Icc 0 1) :=
    (cd.norm.mul continuousOn_const).integrableOn_Icc
  apply (i.mono_set Ioc_subset_Icc_self).mono' (f.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_left (small d b s hs _ (hp ht)) (norm_nonneg _)

lemma segment (b : ℝ) (hb : |b| ≤ 1) : MapsTo (seg b) U (cap b) := by
  intro t ht
  rw [member b (by simpa [seg] using ht.1 : 0 < (seg b t).im)]
  have he : normSq (seg b t - b) = (b^2+1)*t^2 := by
    simp [seg,normSq_apply]
    ring
  rw [he, show (seg b t).im = t by simp [seg]]
  have ha := sq_le_sq.mpr (by simpa using hb : |b| ≤ |(1:ℝ)|)
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg t), ht.1,ht.2]

lemma derivSeg (b t : ℝ) : HasDerivAt (seg b) (I-b) t := by
  unfold seg
  simpa only [mul_one] using (((hasDerivAt_id' (t:ℂ)).const_mul (I-b)).const_add (b:ℂ)).comp_ofReal

end Arche.Lessons.Astra.GeoEight1.Deform
