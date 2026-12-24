import Arche.Lessons.PlaneFlows.Lienard
import Arche.Lessons.PlaneFlows.Averaging
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The oscillation of van der Pol, `x.ana.plane-flows.van-der-pol.solution`. -/

namespace Arche.Lessons.PlaneFlows.VanDerPol
open Set Filter Topology Metric Function MeasureTheory

noncomputable section

/-- The equation `x'' - μ(1 - x²)x' + x = 0` as a system for `(x, x')`. -/
def vdp (μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2, μ * (1 - p.1 ^ 2) * p.2 - p.1)

/-- The friction. -/
def fr (μ x : ℝ) : ℝ := μ * (x ^ 3 / 3 - x)

lemma fr_deriv (μ x : ℝ) : HasDerivAt (fr μ) (-μ * (1 - x ^ 2)) x := by
  refine ((((hasDerivAt_id x).pow 3).div_const 3).sub (hasDerivAt_id x)).const_mul μ
    |>.congr_deriv ?_
  simp; ring

lemma fr_smooth (μ : ℝ) : ContDiff ℝ 1 (fr μ) := by unfold fr; fun_prop

/-- The map `(x, x') ↦ (x, x' + F(x))`. -/
def θ (μ : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, p.2 + fr μ p.1)
  invFun p := (p.1, p.2 - fr μ p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by unfold fr; fun_prop
  continuous_invFun := by unfold fr; fun_prop

/-- Step 1. The map carries solutions to solutions. -/
lemma sol_iff {μ : ℝ} {z : ℝ → ℝ × ℝ} {J : Set ℝ} :
    IsSol (vdp μ) univ z J ↔ IsSol (Lienard.field (fr μ)) univ (fun t => θ μ (z t)) J := by
  have key (hx : ∀ t ∈ J, HasDerivWithinAt (fun t => (z t).1) (z t).2 J t) :
      IsSol (Lienard.field (fr μ)) univ (fun t => θ μ (z t)) J ↔
        ∀ t ∈ J, HasDerivWithinAt (fun t => (z t).2) (vdp μ (z t)).2 J t := by
    refine (Lienard.equation (fr_smooth μ) hx).trans (forall₂_congr fun t _ => ?_)
    rw [(fr_deriv μ _).deriv]
    simp only [vdp]
    ring_nf
  constructor
  · intro h
    exact (key fun t ht => hasDerivWithinAt_fst (h t ht).2).2 fun t ht =>
      hasDerivWithinAt_snd (h t ht).2
  · intro h
    have hx (t) (ht : t ∈ J) : HasDerivWithinAt (fun t => (z t).1) (z t).2 J t :=
      (hasDerivWithinAt_fst (h t ht).2).congr_deriv (by simp [Lienard.field, θ])
    exact fun t ht => ⟨trivial, (hx t ht).prodMk ((key hx).1 h t ht)⟩

/-- Step 1. Closed orbits correspond to each other. -/
lemma orbit_iff {μ : ℝ} {γ : Set (ℝ × ℝ)} :
    ClosedOrbit (vdp μ) univ γ ↔ ClosedOrbit (Lienard.field (fr μ)) univ (θ μ '' γ) := by
  constructor
  · rintro ⟨x, sx, ⟨P, P0, per⟩, ⟨s, t, st⟩, rfl⟩
    exact ⟨fun t => θ μ (x t), sol_iff.1 sx, ⟨P, P0, fun t => by simp only [per]⟩,
      ⟨s, t, fun e => st ((θ μ).injective e)⟩, by rw [← range_comp]; rfl⟩
  · rintro ⟨x, sx, ⟨P, P0, per⟩, ⟨s, t, st⟩, e⟩
    refine ⟨fun t => (θ μ).symm (x t), sol_iff.2 (by simpa using sx),
      ⟨P, P0, fun t => by simp only [per]⟩, ⟨s, t, fun e => st ((θ μ).symm.injective e)⟩, ?_⟩
    apply (θ μ).injective.image_injective
    rw [e, ← range_comp]
    congr 1; ext1 t; simp

/-- Step 1. Limit sets correspond to each other. -/
lemma omega_map (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (z : ℝ → ℝ × ℝ) : omega (fun t => e (z t)) = e '' omega z := by
  ext y
  constructor
  · rintro ⟨τ, hτ, hy⟩
    exact ⟨e.symm y, ⟨τ, hτ, by simpa [Function.comp_def] using (e.symm.continuous.tendsto y).comp hy⟩, by simp⟩
  · rintro ⟨y, ⟨τ, hτ, hy⟩, rfl⟩
    exact ⟨τ, hτ, (e.continuous.tendsto y).comp hy⟩

/-- A continuous function on `[0, ∞)` whose limit set is compact and not empty tends to it. -/
lemma approach {z : ℝ → ℝ × ℝ} (cz : ContinuousOn z (Ici 0)) (cpt : IsCompact (omega z))
    (ne : (omega z).Nonempty) : Tendsto (fun t => infDist (z t) (omega z)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε ε0
  by_contra hc
  have cd : ContinuousOn (fun t => infDist (z t) (omega z)) (Ici 0) :=
    (continuous_infDist_pt _).comp_continuousOn cz
  -- the distance `ε` occurs at arbitrarily large times
  have ev (k : ℕ) : ∃ t, (k:ℝ) ≤ t ∧ infDist (z t) (omega z) = ε := by
    obtain ⟨y, hy⟩ := ne
    obtain ⟨s, s1, s2⟩ := LimitSets.mem_omega.1 hy ε ε0 k
    obtain ⟨t, t1, t2⟩ : ∃ t, s ≤ t ∧ ε ≤ infDist (z t) (omega z) := by
      by_contra! c
      refine hc (eventually_atTop.2 ⟨s, fun t ht => ?_⟩)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]; exact c t ht
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc t1
      (cd.mono fun r hr => (k.cast_nonneg.trans s1).trans hr.1)
      ⟨((infDist_le_dist_of_mem hy).trans_lt s2).le, t2⟩
    exact ⟨r, s1.trans hr.1, e⟩
  choose τ h1 h2 using ev
  obtain ⟨y, -, s, hs, l⟩ := (cpt.cthickening (r := ε)).tendsto_subseq (x := fun k => z (τ k))
    fun k => by
      rw [mem_cthickening_iff, ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top ne) ε0.le]
      exact (h2 k).le
  have mem : y ∈ omega z :=
    ⟨_, (tendsto_atTop_mono h1 tendsto_natCast_atTop_atTop).comp hs.tendsto_atTop, l⟩
  have := ((continuous_infDist_pt (omega z)).tendsto y).comp l
  simp only [Function.comp_def, h2, infDist_zero_of_mem mem] at this
  exact ε0.ne' (tendsto_nhds_unique tendsto_const_nhds this)

/-- Step 1. Part (a). -/
theorem step1 {μ : ℝ} (m0 : 0 < μ) :
    ∃ γ, ClosedOrbit (vdp μ) univ γ ∧ (∀ γ', ClosedOrbit (vdp μ) univ γ' → γ' = γ) ∧
      ∀ w : ℝ × ℝ, w ≠ (0, 0) → (∃ z, IsSol (vdp μ) univ z (Ici 0) ∧ z 0 = w) ∧
        ∀ z, IsSol (vdp μ) univ z (Ici 0) → z 0 = w →
          omega z = γ ∧ Tendsto (fun t => infDist (z t) γ) atTop (𝓝 0) := by
  have s3 : √3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have p3 : 0 < √(3:ℝ) := by positivity
  have fac (x : ℝ) : fr μ x = μ * x / 3 * (x ^ 2 - √3 ^ 2) := by rw [s3]; unfold fr; ring
  obtain ⟨⟨γ, co, un, all⟩, -⟩ := Lienard.lienard (fr_smooth μ)
    (fun x => by unfold fr; ring) p3
    (fun x x0 hx => by
      rw [fac]; exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 (by gcongr)))
    (fun x hx => by
      have := p3.trans hx
      rw [fac]; exact mul_pos (by positivity) (sub_pos.2 (by gcongr)))
    (by
      have m : MonotoneOn (fr μ) (Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fr_smooth μ).continuous.continuousOn
          (fun x _ => (fr_deriv μ x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [interior_Ici] at hx
        have hx : 1 < x := hx
        rw [(fr_deriv μ x).deriv]
        have := mul_nonneg m0.le (by nlinarith : 0 ≤ x ^ 2 - 1)
        linarith
      exact m.mono (Ici_subset_Ici.2 (Real.one_le_sqrt.2 (by norm_num))))
    (by
      have : Tendsto (fun x : ℝ => μ * (x * (x ^ 2 / 3 - 1))) atTop atTop := by
        refine Tendsto.const_mul_atTop m0 (tendsto_id.atTop_mul_atTop₀ ?_)
        exact tendsto_atTop_add_const_right _ _
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num))
      exact this.congr fun x => by unfold fr; ring)
  have back : θ μ '' ((θ μ).symm '' γ) = γ := by simp [image_image]
  have cγ : ClosedOrbit (vdp μ) univ ((θ μ).symm '' γ) := orbit_iff.2 (by rwa [back])
  refine ⟨(θ μ).symm '' γ, cγ, fun γ' h => ?_, fun w hw => ?_⟩
  · apply (θ μ).injective.image_injective
    rw [back]; exact un _ (orbit_iff.1 h)
  · have hw' : θ μ w ≠ (0, 0) := fun k => hw ((θ μ).injective (k.trans (by simp [θ, fr])))
    obtain ⟨⟨z, hz, z0⟩, lim⟩ := all _ hw'
    refine ⟨⟨fun t => (θ μ).symm (z t), sol_iff.2 (by simpa using hz), by simp [z0]⟩,
      fun z hz z0 => ?_⟩
    have e : omega z = (θ μ).symm '' γ := by
      apply (θ μ).injective.image_injective
      rw [back, ← omega_map]
      exact lim _ (sol_iff.1 hz) (by rw [z0])
    refine ⟨e, ?_⟩
    obtain ⟨x, sx, ⟨P, P0, per⟩, -, eq⟩ := cγ
    have cx : Continuous x := continuousOn_univ.1 sx.continuousOn
    have per : Function.Periodic x P := per
    rw [← e] at eq ⊢
    exact approach hz.continuousOn (eq ▸ per.compact_of_continuous P0.ne' cx)
      (eq ▸ range_nonempty x)

/-! Part (b). -/

/-- The factor `g = (1 - x²)x'` in the coordinates `p, q`. -/
def g (t : ℝ) (w : ℝ × ℝ) : ℝ :=
  (1 - (w.1 * Real.cos t + w.2 * Real.sin t) ^ 2) * (-w.1 * Real.sin t + w.2 * Real.cos t)

/-- The field for `p, q` without the factor `μ`. -/
def rot (t : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (-g t w * Real.sin t, g t w * Real.cos t)

/-- Step 2. The coordinates `p, q` satisfy `p' = -μ g sin t`, `q' = μ g cos t`. -/
lemma step2 {μ : ℝ} {z : ℝ → ℝ × ℝ} {J : Set ℝ} (hz : IsSol (vdp μ) univ z J) :
    Averaging.SolvesOn (fun t w => μ • rot t w) univ (fun t =>
      ((z t).1 * Real.cos t - (z t).2 * Real.sin t, (z t).1 * Real.sin t + (z t).2 * Real.cos t)) J := by
  intro t ht
  have a := hasDerivWithinAt_fst (hz t ht).2
  have b := hasDerivWithinAt_snd (hz t ht).2
  have c := (Real.hasDerivAt_cos t).hasDerivWithinAt (s := J)
  have s := (Real.hasDerivAt_sin t).hasDerivWithinAt (s := J)
  refine ⟨trivial, (((a.mul c).sub (b.mul s)).prodMk ((a.mul s).add (b.mul c))).congr_deriv ?_⟩
  have h := Real.sin_sq_add_cos_sq t
  have e1 : ((z t).1 * Real.cos t - (z t).2 * Real.sin t) * Real.cos t +
      ((z t).1 * Real.sin t + (z t).2 * Real.cos t) * Real.sin t = (z t).1 := by
    linear_combination (z t).1 * h
  have e2 : -((z t).1 * Real.cos t - (z t).2 * Real.sin t) * Real.sin t +
      ((z t).1 * Real.sin t + (z t).2 * Real.cos t) * Real.cos t = (z t).2 := by
    linear_combination (z t).2 * h
  simp only [rot, g, e1, e2, vdp, Prod.smul_mk, smul_eq_mul]
  ext <;> simp only <;> ring

lemma rot_smooth : ContDiff ℝ 2 (uncurry rot) := by
  unfold rot g Function.uncurry; fun_prop

lemma rot_field : Averaging.Field (2 * Real.pi) univ rot fun t w => fderiv ℝ (rot t) w where
  cont := rot_smooth.continuous.continuousOn
  periodic t w _ := by simp only [rot, g, Real.sin_add_two_pi, Real.cos_add_two_pi]
  deriv t w _ := ((rot_smooth.comp (by fun_prop : ContDiff ℝ 2 fun w : ℝ × ℝ => (t, w))).differentiable
    (by norm_num) w).hasFDerivAt
  cont' := by
    have : ContDiff ℝ 1 fun s : ℝ × (ℝ × ℝ) => fderiv ℝ (rot s.1) s.2 :=
      ContDiff.fderiv (m := 2) (f := fun (s : ℝ × (ℝ × ℝ)) w => rot s.1 w)
        (by unfold rot g Function.uncurry; fun_prop)
        contDiff_snd (by norm_num)
    exact this.continuous.continuousOn

/-- Step 3. The average at the points `(r, 0)`. -/
lemma average (r : ℝ) : Averaging.mean (2 * Real.pi) rot (r, 0) = (r / 2 * (1 - r ^ 2 / 4), 0) := by
  have d (t : ℝ) : HasDerivAt (fun t =>
      ((r * (t / 2 - Real.sin t * Real.cos t / 2) - r ^ 3 *
        (t / 8 - Real.sin t * Real.cos t * (Real.cos t ^ 2 - Real.sin t ^ 2) / 8),
        r * (Real.cos t ^ 2 / 2) - r ^ 3 * (Real.cos t ^ 4 / 4)) : ℝ × ℝ)) (rot t (r, 0)) t := by
    have s := Real.hasDerivAt_sin t
    have c := Real.hasDerivAt_cos t
    have i := hasDerivAt_id t
    refine (((((i.div_const 2).sub ((s.mul c).div_const 2)).const_mul r).sub (((i.div_const 8).sub
      (((s.mul c).mul ((c.pow 2).sub (s.pow 2))).div_const 8)).const_mul (r ^ 3))).prodMk
      ((((c.pow 2).div_const 2).const_mul r).sub
        (((c.pow 4).div_const 4).const_mul (r ^ 3)))).congr_deriv ?_
    have h := Real.sin_sq_add_cos_sq t
    simp only [rot, g, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    clear s c i
    generalize Real.sin t = s at *
    generalize Real.cos t = c at *
    have hc : c ^ 2 = 1 - s ^ 2 := by linarith
    ext
    · simp only
      push_cast
      ring_nf
      simp only [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]
      ring
    · simp only
      push_cast
      ring
  rw [Averaging.mean, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((rot_smooth.continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, ((r, 0) : ℝ × ℝ)))
      ).intervalIntegrable _ _)]
  have := Real.pi_ne_zero
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, Prod.mk_sub_mk,
    Prod.smul_mk, smul_eq_mul]
  ext <;> simp only <;> field_simp <;> ring

/-- The averaged equation for the amplitude. -/
def amp (r : ℝ) : ℝ := r / 2 * (1 - r ^ 2 / 4)

/-- Step 3. The function `r` exists for all `τ ≥ 0`, since it stays between `r₀` and `2`. -/
lemma amp_exists {r₀ : ℝ} (r0 : 0 < r₀) :
    ∃ r, IsSol amp univ r (Ici 0) ∧ r 0 = r₀ ∧ ∀ τ, 0 ≤ τ → r τ ∈ uIcc r₀ 2 := by
  have sm : ContDiffOn ℝ 1 amp univ := by unfold amp; fun_prop
  refine exists_forward isOpen_univ sm isCompact_uIcc (subset_univ _) left_mem_uIcc
    fun S S0 x hx x0 => ?_
  have m0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, S0⟩
  have cx := hx.continuousOn
  -- the equilibria `0` and `2` are not reached
  have avoid {c : ℝ} (hc : amp c = 0) (ne : r₀ ≠ c) (t) (ht : t ∈ Icc 0 S) : x t ≠ c := fun e => by
    have k : IsSol amp univ (fun _ => c) (Icc 0 S) := fun t _ => ⟨trivial, by
      rw [hc]; exact hasDerivWithinAt_const _ _ _⟩
    exact ne (x0.symm.trans (hx.eqOn isOpen_univ sm k isPreconnected_Icc ht e m0))
  have d (t) (ht : t ∈ interior (Icc 0 S)) : HasDerivAt x (amp (x t)) t := by
    rw [interior_Icc] at ht
    exact hx.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have pos : ∀ t ∈ Icc 0 S, 0 < x t := Lienard.never continuousOn_const cx
    (fun t ht e => avoid (by simp [amp]) r0.ne' t ht e.symm) m0 (by rwa [x0])
  intro t ht
  rcases lt_trichotomy r₀ 2 with k | k | k
  · have lt : ∀ t ∈ Icc 0 S, x t < 2 := Lienard.never cx continuousOn_const
      (avoid (by norm_num [amp]) k.ne) m0 (by rwa [x0])
    have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 S) cx
      (fun t ht => (d t ht).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(d t ht).deriv]
        have a := pos t (interior_subset ht)
        have b := lt t (interior_subset ht)
        exact mul_nonneg (by linarith) (by nlinarith)
    rw [uIcc_of_le k.le]
    exact ⟨x0 ▸ mono m0 ht ht.1, (lt t ht).le⟩
  · have : IsSol amp univ (fun _ => r₀) (Icc 0 S) := fun t _ => ⟨trivial, by
      rw [show amp r₀ = 0 by rw [k]; norm_num [amp]]; exact hasDerivWithinAt_const _ _ _⟩
    rw [hx.eqOn isOpen_univ sm this isPreconnected_Icc m0 x0 ht]
    exact left_mem_uIcc
  · have gt : ∀ t ∈ Icc 0 S, 2 < x t := Lienard.never continuousOn_const cx
      (fun t ht e => avoid (by norm_num [amp]) k.ne' t ht e.symm) m0 (by rwa [x0])
    have anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 S) cx
      (fun t ht => (d t ht).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(d t ht).deriv]
        have b := gt t (interior_subset ht)
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    rw [uIcc_of_ge k.le]
    exact ⟨(gt t ht).le, x0 ▸ anti m0 ht ht.1⟩

/-- Step 3. Part (b). -/
theorem step3 {r₀ : ℝ} {r : ℝ → ℝ} (hr : IsSol amp univ r (Ici 0)) (r0 : r 0 = r₀)
    {L : ℝ} (L0 : 0 < L) : ∃ C, ∃ μ₀ > 0, ∀ μ, 0 < μ → μ ≤ μ₀ →
      ∀ z, IsSol (vdp μ) univ z (Ici 0) → z 0 = (r₀, 0) →
        ∀ t ∈ Icc 0 (L / μ), |(z t).1 - r (μ * t) * Real.cos t| ≤ C * μ := by
  have hξ : Averaging.SolvesOn (fun _ => Averaging.mean (2 * Real.pi) rot) univ
      (fun τ => (r τ, 0)) (Icc 0 L) := fun τ hτ => ⟨trivial, by
    simp only [average]
    exact ((hr τ hτ.1).2.mono Icc_subset_Ici_self).prodMk (hasDerivWithinAt_const _ _ _)⟩
  obtain ⟨μ₀, m0, C, h⟩ := Averaging.core Real.two_pi_pos isOpen_univ rot_field L0 hξ
  refine ⟨2 * C, μ₀, m0, fun μ mp ml z hz z0 t ht => ?_⟩
  obtain ⟨w, -, -, un, est⟩ := h μ mp ml
  have e := un _ (step2 (hz.mono Icc_subset_Ici_self)) (by simp [z0, r0]) ht
  have k := est t ht
  rw [← e] at k
  simp only [Prod.mk_sub_mk, sub_zero, Prod.norm_mk, Real.norm_eq_abs] at k
  have k1 := (le_max_left _ _).trans k
  have k2 := (le_max_right _ _).trans k
  have id : (z t).1 - r (μ * t) * Real.cos t =
      ((z t).1 * Real.cos t - (z t).2 * Real.sin t - r (μ * t)) * Real.cos t +
      ((z t).1 * Real.sin t + (z t).2 * Real.cos t) * Real.sin t := by
    linear_combination (-(z t).1) * Real.sin_sq_add_cos_sq t
  rw [id]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := mul_le_mul k1 (Real.abs_cos_le_one t) (abs_nonneg _) ((abs_nonneg _).trans k1)
  have := mul_le_mul k2 (Real.abs_sin_le_one t) (abs_nonneg _) ((abs_nonneg _).trans k2)
  linarith

/-- `x.ana.plane-flows.van-der-pol`, with the solution `x.ana.plane-flows.van-der-pol.solution`.
(a) There is exactly one closed orbit; every other start than `0` has a solution for all `t ≥ 0`, its
limit set is the closed orbit, and the distance to it tends to `0`. (b) The function `r` exists, and
it gives the approximation with the error `C μ`. -/
theorem vanDerPol :
    (∀ μ > 0, ∃ γ, ClosedOrbit (vdp μ) univ γ ∧ (∀ γ', ClosedOrbit (vdp μ) univ γ' → γ' = γ) ∧
      ∀ w : ℝ × ℝ, w ≠ (0, 0) → (∃ z, IsSol (vdp μ) univ z (Ici 0) ∧ z 0 = w) ∧
        ∀ z, IsSol (vdp μ) univ z (Ici 0) → z 0 = w →
          omega z = γ ∧ Tendsto (fun t => infDist (z t) γ) atTop (𝓝 0)) ∧
    ∀ r₀ > 0, (∃ r, IsSol (fun r : ℝ => r / 2 * (1 - r ^ 2 / 4)) univ r (Ici 0) ∧ r 0 = r₀) ∧
      ∀ r, IsSol (fun r : ℝ => r / 2 * (1 - r ^ 2 / 4)) univ r (Ici 0) → r 0 = r₀ →
        ∀ L > 0, ∃ C, ∃ μ₀ > 0, ∀ μ, 0 < μ → μ ≤ μ₀ →
          ∀ z, IsSol (vdp μ) univ z (Ici 0) → z 0 = (r₀, 0) →
            ∀ t ∈ Icc 0 (L / μ), |(z t).1 - r (μ * t) * Real.cos t| ≤ C * μ := by
  refine ⟨fun μ m0 => step1 m0, fun r₀ r0 => ⟨?_, fun r hr h0 L L0 => step3 hr h0 L0⟩⟩
  obtain ⟨r, h1, h2, -⟩ := amp_exists r0
  exact ⟨r, h1, h2⟩
end
end Arche.Lessons.PlaneFlows.VanDerPol
