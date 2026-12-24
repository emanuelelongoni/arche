import Arche.Lessons.PlaneFlows.Crossing
import Arche.Lessons.PlaneFlows.LimitSets

/-! Certificate of `ana.plane-flows.transversal.proof`. The plane is `ℂ`. Steps 2 to 4 are carried
out in `Crossing.lean` for a section on the real axis. -/

open Set Filter Topology Metric Complex
namespace Arche.Lessons.PlaneFlows.Transversal
open Shared Crossing
set_option linter.unusedSectionVars false

/-! ### Sections -/

/-- The segment from `p` to `q` is a section with the normal vector `e`. -/
structure IsSection (f : ℂ → ℂ) (U : Set ℂ) (p q e : ℂ) : Prop where
  ne : p ≠ q
  sub : segment ℝ p q ⊆ U
  normal : e ≠ 0
  perp : inner ℝ (q - p) e = 0
  pos : ∀ w ∈ segment ℝ p q, 0 < inner ℝ (f w) e

/-- The coordinate with `p ↦ 0` and `q ↦ 1`. -/
noncomputable def T (p q w : ℂ) : ℂ := (w - p) / (q - p)

/-- In the coordinate `T` the field points upwards on the segment. -/
def Up (f : ℂ → ℂ) (p q : ℂ) : Prop := p ≠ q ∧ ∀ w ∈ segment ℝ p q, 0 < (f w / (q - p)).im

variable {f : ℂ → ℂ} {U : Set ℂ} {p q e : ℂ}

/-- The choice of coordinates: after exchange of the two ends the normal vector is a positive
multiple of `i (q - p)`. -/
lemma IsSection.up (h : IsSection f U p q e) :
    ∃ p' q', Up f p' q' ∧ segment ℝ p' q' = segment ℝ p q ∧
      openSegment ℝ p' q' = openSegment ℝ p q := by
  have d0 : q - p ≠ 0 := sub_ne_zero.2 h.ne.symm
  have key (w : ℂ) : inner ℝ (f w) e * inner ℝ (q-p) (q-p) =
      (f w / (q - p)).im * normSq (q - p) * (e.im * (q-p).re - e.re * (q-p).im) := by
    have hp := h.perp
    have n : normSq (q - p) ≠ 0 := normSq_eq_zero.not.2 d0
    have k : (f w / (q - p)).im * normSq (q - p) =
        (f w).im * (q-p).re - (f w).re * (q-p).im := by
      rw [div_im]; field_simp
    rw [k]
    rw [Complex.inner] at hp ⊢
    rw [Complex.inner]
    simp only [mul_re, conj_re, conj_im] at hp ⊢
    linear_combination ((f w).re * (q-p).re + (f w).im * (q-p).im) * hp
  have np : 0 < inner ℝ (q-p) (q-p) := real_inner_self_pos.2 d0
  have ns : 0 < normSq (q - p) := normSq_pos.2 d0
  rcases le_or_gt 0 (e.im * (q-p).re - e.re * (q-p).im) with hc | hc
  · refine ⟨p, q, ⟨h.ne, fun w hw => ?_⟩, rfl, rfl⟩
    have := mul_pos (h.pos w hw) np
    rw [key] at this
    by_contra! hn
    nlinarith [mul_nonneg ns.le hc]
  · refine ⟨q, p, ⟨h.ne.symm, fun w hw => ?_⟩, segment_symm ℝ _ _, openSegment_symm ℝ _ _⟩
    rw [segment_symm] at hw
    have := mul_pos (h.pos w hw) np
    rw [key] at this
    rw [← neg_sub q p, div_neg, neg_im, neg_pos]
    by_contra! hn
    nlinarith [mul_pos ns (neg_pos.2 hc)]

lemma T_real (hpq : p ≠ q) (s : ℝ) : T p q (p + s • (q - p)) = s := by
  have : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  simp [T, this]

lemma T_inv (hpq : p ≠ q) (w : ℂ) : w = p + T p q w * (q - p) := by
  have : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  rw [T, div_mul_cancel₀ _ this]; ring

lemma T_inj (hpq : p ≠ q) {w w' : ℂ} (h : T p q w = T p q w') : w = w' := by
  rw [T_inv hpq w, T_inv hpq w', h]

lemma mem_seg (hpq : p ≠ q) {w : ℂ} :
    w ∈ segment ℝ p q ↔ (T p q w).im = 0 ∧ (T p q w).re ∈ Icc (0:ℝ) 1 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [T_real hpq]
    exact ⟨ofReal_im s, by simpa using hs⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_⟩
    have e : T p q w = ((T p q w).re : ℂ) := by apply Complex.ext <;> simp [h1]
    change p + (T p q w).re • (q - p) = w
    rw [real_smul, ← e, ← T_inv hpq]

lemma mem_openSeg (hpq : p ≠ q) {w : ℂ} :
    w ∈ openSegment ℝ p q ↔ (T p q w).im = 0 ∧ (T p q w).re ∈ Ioo (0:ℝ) 1 := by
  rw [openSegment_eq_image']
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [T_real hpq]
    exact ⟨ofReal_im s, by simpa using hs⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_⟩
    have e : T p q w = ((T p q w).re : ℂ) := by apply Complex.ext <;> simp [h1]
    change p + (T p q w).re • (q - p) = w
    rw [real_smul, ← e, ← T_inv hpq]

lemma T_cont : Continuous (T p q) := by unfold T; fun_prop

/-- A real function with positive derivative at a zero changes its sign there upwards. -/
lemma sign_change {g : ℝ → ℝ} {S : Set ℝ} {t₀ d : ℝ} (hg : HasDerivWithinAt g d S t₀)
    (h0 : g t₀ = 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[S \ {t₀}] t₀, (t₀ < t → 0 < g t) ∧ (t < t₀ → g t < 0) := by
  filter_upwards [(hasDerivWithinAt_iff_tendsto_slope.1 hg).eventually_const_lt hd] with t ht
  rw [slope_def_field, h0, sub_zero] at ht
  constructor
  · intro h
    exact (div_pos_iff_of_pos_right (by linarith)).1 ht
  · intro h
    by_contra! hn
    exact absurd (div_nonpos_of_nonneg_of_nonpos hn (by linarith)) (not_le.2 ht)

/-- The coordinate along a solution. -/
lemma T_deriv {x : ℝ → ℂ} {I : Set ℝ} (hx : IsSol f U x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun t => T p q (x t)) (f (x t) / (q - p)) I t :=
  ((hx t ht).2.sub_const p).div_const _

lemma sign_im (hup : Up f p q) {x : ℝ → ℂ} {I : Set ℝ} (hx : IsSol f U x I) {t₀ : ℝ}
    (ht : t₀ ∈ I) (hs : x t₀ ∈ segment ℝ p q) :
    ∀ᶠ t in 𝓝[I \ {t₀}] t₀, (t₀ < t → 0 < (T p q (x t)).im) ∧ (t < t₀ → (T p q (x t)).im < 0) :=
  sign_change (g := fun t => (T p q (x t)).im)
    (imCLM.hasFDerivAt.comp_hasDerivWithinAt t₀ (T_deriv hx ht)) ((mem_seg hup.1).1 hs).1
    (hup.2 _ hs)

/-! ### Part (a) -/

/-- Step 1, first claim. -/
lemma exists_section (hU : IsOpen U) (hf : ContinuousOn f U) {z : ℂ} (hz : z ∈ U)
    (h0 : f z ≠ 0) : ∃ p q e, IsSection f U p q e ∧ z ∈ openSegment ℝ p q := by
  have c : ContinuousAt (fun w => inner ℝ (f w) (f z)) z :=
    (hf.continuousAt (hU.mem_nhds hz)).inner continuousAt_const
  have ev := (c.eventually_const_lt (real_inner_self_pos.2 h0)).and (hU.mem_nhds hz)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have nz : 0 < ‖f z‖ := norm_pos_iff.2 h0
  let η : ℝ := r / (2 * ‖f z‖)
  have hη : 0 < η := by positivity
  let d : ℂ := η * (I * f z)
  have hd : ‖d‖ < r := by
    have e1 : ‖d‖ = η * ‖f z‖ := by
      simp only [d, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos hη]
    have e2 : η * ‖f z‖ = r / 2 := by simp only [η]; field_simp
    linarith
  have d0 : d ≠ 0 := mul_ne_zero (by exact_mod_cast hη.ne') (mul_ne_zero I_ne_zero h0)
  have sub : segment ℝ (z - d) (z + d) ⊆ ball z r :=
    (convex_ball z r).segment_subset (by simpa using hd) (by simpa using hd)
  refine ⟨z - d, z + d, f z, ⟨?_, fun w hw => (hb w (sub hw)).2, h0, ?_,
    fun w hw => (hb w (sub hw)).1⟩, ?_⟩
  · intro e
    have : 2 * d = 0 := by linear_combination -e
    simp [d0] at this
  · rw [show z + d - (z - d) = (2 * η : ℝ) • (I * f z) by simp only [d, real_smul]; push_cast; ring,
      real_inner_smul_left, show inner ℝ (I * f z) (f z) = 0 by
        rw [Complex.inner]; simp only [mul_re, conj_re, conj_im, mul_im, I_re, I_im]; ring,
      mul_zero]
  · refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [real_smul]; push_cast; ring

/-- Step 1, second claim: the solutions near an interior point of the section cross it. The time
is found with the intermediate value theorem, which is the implicit function theorem for the
continuous function `(w, t) ↦ Im φ_t(w)` that increases in `t`. -/
lemma near_section (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hup : Up f p q)
    {z : ℂ} (hzU : z ∈ U) (hz : z ∈ openSegment ℝ p q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w, dist w z < δ → ∃ t x, |t| < ε ∧ IsSol f U x (uIcc 0 t) ∧ x 0 = w ∧
      x t ∈ openSegment ℝ p q ∧ dist (x t) z < ε := by
  obtain ⟨h, hh, ψ, hψ, ψ0⟩ := exists_local hU hf hzU
  have zero_mem : (0:ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
  have zz := (mem_openSeg hup.1).1 hz
  -- a disc on whose real points the coordinate is in `(0, 1)`
  have o : {w : ℂ | (T p q w).re ∈ Ioo (0:ℝ) 1} ∈ 𝓝 z :=
    (isOpen_Ioo.preimage (continuous_re.comp T_cont)).mem_nhds zz.2
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem o (ball_mem_nhds z hε))
  have sg := sign_im hup hψ zero_mem (by rw [ψ0]; exact openSegment_subset_segment ℝ _ _ hz)
  have cl : ∀ᶠ t in 𝓝[Icc (-h) h] 0, dist (ψ t) z < ρ / 2 := by
    have := (hψ.continuousOn 0 zero_mem).tendsto
    rw [ψ0] at this
    exact this (ball_mem_nhds z (half_pos hρ))
  obtain ⟨κ, hκ, H⟩ := Metric.mem_nhds_iff.1
    ((mem_nhdsWithin_iff_eventually.1 sg).and (mem_nhdsWithin_iff_eventually.1 cl))
  let τ := min (min h ε) κ / 2
  have hτ : 0 < τ := by simp only [τ]; positivity
  have τh : τ < h := by
    have := (min_le_left (min h ε) κ).trans (min_le_left h ε); simp only [τ] at *; linarith
  have τε : τ < ε := by
    have := (min_le_left (min h ε) κ).trans (min_le_right h ε); simp only [τ] at *; linarith
  have τκ : τ < κ := by have := min_le_right (min h ε) κ; simp only [τ] at *; linarith
  have sub : Icc (-τ) τ ⊆ Icc (-h) h := Icc_subset_Icc (by linarith) (by linarith)
  have Hm {t : ℝ} (ht : t ∈ Icc (-τ) τ) : t ∈ ball (0:ℝ) κ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have mτ : τ ∈ Icc (-τ) τ := ⟨by linarith, le_rfl⟩
  have mτ' : -τ ∈ Icc (-τ) τ := ⟨le_rfl, by linarith⟩
  have p1 : 0 < (T p q (ψ τ)).im := ((H (Hm mτ)).1 ⟨sub mτ, hτ.ne'⟩).1 hτ
  have p2 : (T p q (ψ (-τ))).im < 0 :=
    ((H (Hm mτ')).1 ⟨sub mτ', (neg_lt_zero.2 hτ).ne⟩).2 (by linarith)
  have cT : Continuous fun w => (T p q w).im := continuous_im.comp T_cont
  obtain ⟨r1, hr1, b1⟩ := Metric.mem_nhds_iff.1 (cT.continuousAt.eventually_const_lt p1)
  obtain ⟨r2, hr2, b2⟩ := Metric.mem_nhds_iff.1 (cT.continuousAt.eventually_lt_const p2)
  obtain ⟨δ, hδ, near⟩ := (hψ.mono sub).nearby hU hf (⟨by linarith, hτ.le⟩ : (0:ℝ) ∈ Icc (-τ) τ)
    (ε := min (min r1 r2) (ρ/2)) (by positivity)
  refine ⟨δ, hδ, fun w hw => ?_⟩
  obtain ⟨x, hx, x0, hd⟩ := near w (by rwa [ψ0])
  have q1 : 0 < (T p q (x τ)).im :=
    b1 ((hd τ mτ).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have q2 : (T p q (x (-τ))).im < 0 :=
    b2 ((hd (-τ) mτ').trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith : -τ ≤ τ)
    (cT.comp_continuousOn hx.continuousOn)
    ⟨q2.le, q1.le⟩
  have dz : dist (x t) z < ρ := by
    have h1 := (hd t ht).trans_le (min_le_right _ _)
    have h2 : dist (ψ t) z < ρ / 2 := (H (Hm ht)).2 (sub ht)
    linarith [dist_triangle (x t) (ψ t) z]
  have m := hball dz
  refine ⟨t, x, ?_, hx.mono ?_, x0, (mem_openSeg hup.1).2 ⟨e, m.1⟩, m.2⟩
  · rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  · exact ordConnected_Icc.uIcc_subset ⟨by linarith, hτ.le⟩ ht

/-! ### Part (b) -/

/-- Steps 2 to 4: three successive crossings, in the coordinate `T`. -/
lemma three (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hup : Up f p q) {x : ℝ → ℂ} {I : Set ℝ}
    (hI : I.OrdConnected) (hx : IsSol f U x I) {t₁ t₂ t₃ : ℝ} (m₁ : t₁ ∈ I) (m₃ : t₃ ∈ I)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) (s₁ : x t₁ ∈ segment ℝ p q) (s₂ : x t₂ ∈ segment ℝ p q)
    (s₃ : x t₃ ∈ segment ℝ p q)
    (off : ∀ t ∈ Icc t₁ t₃, x t ∈ segment ℝ p q → t = t₁ ∨ t = t₂ ∨ t = t₃)
    (hne : x t₁ ≠ x t₂) :
    ((T p q (x t₁)).re < (T p q (x t₂)).re ∧ (T p q (x t₂)).re < (T p q (x t₃)).re) ∨
    ((T p q (x t₂)).re < (T p q (x t₁)).re ∧ (T p q (x t₃)).re < (T p q (x t₂)).re) := by
  have sub : Icc t₁ t₃ ⊆ I := hI.out m₁ m₃
  have hx' := hx.mono sub
  have sub12 : Icc t₁ t₂ ⊆ Icc t₁ t₃ := Icc_subset_Icc le_rfl h23.le
  have m1 : t₁ ∈ Icc t₁ t₃ := ⟨le_rfl, (h12.trans h23).le⟩
  have m2 : t₂ ∈ Icc t₁ t₃ := ⟨h12.le, h23.le⟩
  have m3 : t₃ ∈ Icc t₁ t₃ := ⟨(h12.trans h23).le, le_rfl⟩
  let y := fun t => T p q (x t)
  let v := fun t => f (x t) / (q - p)
  have cy : ContinuousOn y (Icc t₁ t₃) := T_cont.comp_continuousOn hx'.continuousOn
  have cv : ContinuousOn v (Icc t₁ t₃) :=
    (hf.continuousOn.comp hx'.continuousOn fun t ht => (hx' t ht).1).div_const _
  have harc : Arc y v t₁ t₂ :=
    ⟨h12.le, cv.mono sub12, fun t ht => (T_deriv hx' (sub12 ht)).mono sub12⟩
  obtain ⟨i₁, r₁⟩ := (mem_seg hup.1).1 s₁
  obtain ⟨i₂, r₂⟩ := (mem_seg hup.1).1 s₂
  obtain ⟨i₃, r₃⟩ := (mem_seg hup.1).1 s₃
  have real {w : ℂ} (h : w.im = 0) : w = (w.re : ℂ) := by apply Complex.ext <;> simp [h]
  have e₁ := real i₁
  have e₂ := real i₂
  have e₃ := real i₃
  have rne : (T p q (x t₁)).re ≠ (T p q (x t₂)).re := fun e =>
    hne (T_inj hup.1 (by rw [e₁, e₂, e]))
  -- a return to a point of the first arc would give a period that contradicts `x t₁ ≠ x t₂`
  have ret {s t : ℝ} (hs : s ∈ Icc t₁ t₂) (ht : t ∈ Ioc t₂ t₃) (e : x t = x s)
      (hlt : t₁ + (t - s) < t₃) : False := by
    have hpos : 0 < t - s := by linarith [hs.2, ht.1]
    have m : t₁ + (t - s) ∈ Icc t₁ t₃ := ⟨by linarith, hlt.le⟩
    have e' : x (t₁ + (t - s)) = x t₁ := hx'.repeats hU hf ordConnected_Icc (sub12 hs)
      (by rw [add_sub_cancel]; exact ⟨h12.le.trans ht.1.le, ht.2⟩) (by rw [add_sub_cancel, e]) m1 m
    rcases off _ m (by rw [e']; exact s₁) with h | h | h
    · linarith
    · exact hne (by rw [← h, e'])
    · linarith
  have simple : ∀ t ∈ Ioo t₂ t₃, x t ∉ x '' Icc t₁ t₂ := by
    rintro t ht ⟨s, hs, e⟩
    exact ret hs ⟨ht.1, ht.2.le⟩ e.symm (by linarith [hs.1, ht.2])
  have last : x t₃ ≠ x t₂ := fun e => ret ⟨h12.le, le_rfl⟩ ⟨h23, le_rfl⟩ e (by linarith)
  have rne' : (T p q (x t₃)).re ≠ (T p q (x t₂)).re := fun e =>
    last (T_inj hup.1 (by rw [e₃, e₂, e]))
  have offr {t : ℝ} (ht : t ∈ Icc t₁ t₃) (n1 : t ≠ t₁) (n2 : t ≠ t₂) (n3 : t ≠ t₃) :
      ¬((y t).im = 0 ∧ (y t).re ∈ Icc (0:ℝ) 1) := fun h => by
    rcases off t ht ((mem_seg hup.1).2 h) with h | h | h
    exacts [n1 h, n2 h, n3 h]
  have g12 {t : ℝ} (ht : t ∈ Ioo t₁ t₂) := offr (t := t) ⟨ht.1.le, by linarith [ht.2]⟩
    ht.1.ne' ht.2.ne (by linarith [ht.2])
  have g23 {t : ℝ} (ht : t ∈ Ioo t₂ t₃) := offr (t := t) ⟨by linarith [ht.1], ht.2.le⟩
    (by linarith [ht.1]) ht.1.ne' ht.2.ne
  have up {t₀ b : ℝ} (h0 : t₀ ∈ Icc t₁ t₃) (hs : x t₀ ∈ segment ℝ p q) (hb : t₀ < b)
      (hb' : b ≤ t₃) : ∀ᶠ t in 𝓝[>] t₀, 0 < (y t).im := by
    have := (sign_im hup hx' h0 hs).filter_mono (nhdsWithin_mono t₀ (s := Ioo t₀ b)
      fun t (ht : t ∈ Ioo t₀ b) => show t ∈ Icc t₁ t₃ \ {t₀} from
        ⟨⟨h0.1.trans ht.1.le, ht.2.le.trans hb'⟩, ht.1.ne'⟩)
    rw [nhdsWithin_Ioo_eq_nhdsGT hb] at this
    filter_upwards [this, self_mem_nhdsWithin] with t h1 h2 using h1.1 h2
  have dn {t₀ b : ℝ} (h0 : t₀ ∈ Icc t₁ t₃) (hs : x t₀ ∈ segment ℝ p q) (hb : b < t₀)
      (hb' : t₁ ≤ b) : ∀ᶠ t in 𝓝[<] t₀, (y t).im < 0 := by
    have := (sign_im hup hx' h0 hs).filter_mono (nhdsWithin_mono t₀ (s := Ioo b t₀)
      fun t (ht : t ∈ Ioo b t₀) => show t ∈ Icc t₁ t₃ \ {t₀} from
        ⟨⟨hb'.trans ht.1.le, ht.2.le.trans h0.2⟩, ht.2.ne⟩)
    rw [nhdsWithin_Ioo_eq_nhdsLT hb] at this
    filter_upwards [this, self_mem_nhdsWithin] with t h1 h2 using h1.2 h2
  rcases lt_or_gt_of_ne rne with hab | hab
  · left
    refine ⟨hab, crossing (y := y) (v := v) (α := 0) (β := 1) harc h12 h23
      (cy.mono (Icc_subset_Icc h12.le le_rfl)) e₁ e₂ e₃ r₁ r₂ r₃ hab ?_ ?_
      (up m1 s₁ h12 h23.le) (dn m2 s₂ h12 le_rfl) (up m2 s₂ h23 le_rfl) (dn m3 s₃ h23 h12.le)
      ?_ rne'⟩
    · intro t ht s hs e
      exact g12 ht (by rw [e]; exact ⟨ofReal_im s, by simpa using hs⟩)
    · intro t ht s hs e
      exact g23 ht (by rw [e]; exact ⟨ofReal_im s, by simpa using hs⟩)
    · rintro t ht ⟨s, hs, e⟩
      exact simple t ht ⟨s, hs, T_inj hup.1 e⟩
  · -- reflect the plane in the imaginary axis
    right
    let σ : ℂ → ℂ := fun w => -(starRingEnd ℂ w)
    have σi (w : ℂ) : (σ w).im = w.im := by simp [σ]
    have σr (w : ℂ) : (σ w).re = -w.re := by simp [σ]
    have σinj {w w' : ℂ} (e : σ w = σ w') : w = w' := by
      apply Complex.ext
      · have := congrArg re e; rw [σr, σr] at this; linarith
      · have := congrArg im e; rwa [σi, σi] at this
    have cσ : Continuous σ := by fun_prop
    have σe {w : ℂ} {s : ℝ} (e : w = (s:ℂ)) : σ w = ((-s : ℝ) : ℂ) := by rw [e]; simp [σ]
    have harc' : Arc (fun t => σ (y t)) (fun t => σ (v t)) t₁ t₂ :=
      ⟨h12.le, cσ.comp_continuousOn harc.cont, fun t ht => by
        have := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
          (harc.deriv t ht)).neg
        exact this⟩
    have res := crossing (α := -1) (β := 0) harc' h12 h23
      (cσ.comp_continuousOn (cy.mono (Icc_subset_Icc h12.le le_rfl))) (σe e₁) (σe e₂) (σe e₃)
      ⟨by linarith [r₁.2], by linarith [r₁.1]⟩ ⟨by linarith [r₂.2], by linarith [r₂.1]⟩
      ⟨by linarith [r₃.2], by linarith [r₃.1]⟩ (by linarith) ?_ ?_
      (by simpa only [σi] using up m1 s₁ h12 h23.le) (by simpa only [σi] using dn m2 s₂ h12 le_rfl)
      (by simpa only [σi] using up m2 s₂ h23 le_rfl) (by simpa only [σi] using dn m3 s₃ h23 h12.le)
      ?_ (fun h => rne' (by linarith))
    · exact ⟨hab, by linarith⟩
    · intro t ht s hs e
      refine g12 ht ⟨by rw [← σi, e, ofReal_im], ?_⟩
      have := congrArg re e
      rw [σr, ofReal_re] at this
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · intro t ht s hs e
      refine g23 ht ⟨by rw [← σi, e, ofReal_im], ?_⟩
      have := congrArg re e
      rw [σr, ofReal_re] at this
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · rintro t ht ⟨s, hs, e⟩
      exact simple t ht ⟨s, hs, T_inj hup.1 (σinj e)⟩

/-! ### Part (c) -/

/-- A closed set of isolated times that is not bounded above is a sequence that tends to
infinity. -/
lemma enumerate {C : Set ℝ} (hC : IsClosed C) (h0 : ∀ t ∈ C, 0 ≤ t) (hu : ∀ S : ℝ, ∃ t ∈ C, S ≤ t)
    (iso : ∀ t ∈ C, ∀ᶠ s in 𝓝[≠] t, s ∉ C) :
    ∃ τ : ℕ → ℝ, (∀ k, τ k ∈ C) ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
      (∀ c ∈ C, ∃ k, τ k = c) ∧ ∀ k, ∀ c ∈ C, τ k < c → τ (k+1) ≤ c := by
  have least {D : Set ℝ} (hD : IsClosed D) (ne : D.Nonempty) (hs : D ⊆ C) :
      ∃ t ∈ D, ∀ s ∈ D, t ≤ s := by
    have bd : BddBelow D := ⟨0, fun t ht => h0 t (hs ht)⟩
    exact ⟨sInf D, hD.csInf_mem ne bd, fun s h => csInf_le bd h⟩
  have next (t : C) : ∃ t' : C, (t:ℝ) < t' ∧ ∀ c ∈ C, (t:ℝ) < c → t' ≤ c := by
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (iso t t.2))
    obtain ⟨u, hu, hub⟩ := hu (t + δ)
    obtain ⟨t', h1, h2⟩ := least (D := C ∩ Ici ((t:ℝ) + δ)) (hC.inter isClosed_Ici) ⟨u, hu, hub⟩
      inter_subset_left
    have h3 : (t:ℝ) + δ ≤ t' := h1.2
    refine ⟨⟨t', h1.1⟩, by simp only; linarith, fun c hc hl => h2 c ⟨hc, ?_⟩⟩
    by_contra hn
    rw [mem_Ici, not_le] at hn
    exact H (y := c) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hl.ne' hc
  choose nx n1 n2 using next
  obtain ⟨u0, hu0, -⟩ := hu 0
  obtain ⟨m, hm, hmin⟩ := least hC ⟨u0, hu0⟩ subset_rfl
  let τ : ℕ → C := fun k => nx^[k] ⟨m, hm⟩
  have τs (k : ℕ) : τ (k+1) = nx (τ k) := Function.iterate_succ_apply' _ _ _
  have mono : StrictMono fun k => (τ k : ℝ) := strictMono_nat_of_lt_succ fun k => by
    rw [τs]; exact n1 _
  have lim : Tendsto (fun k => (τ k : ℝ)) atTop atTop := by
    refine (tendsto_atTop_of_monotone mono.monotone).resolve_right ?_
    rintro ⟨l, hl⟩
    have hlC : l ∈ C := hC.mem_of_tendsto hl (Eventually.of_forall fun k => (τ k).2)
    have ltl (k) : (τ k : ℝ) < l :=
      (mono (Nat.lt_succ_self k)).trans_le (mono.monotone.ge_of_tendsto hl (k+1))
    have : Tendsto (fun k => (τ k : ℝ)) atTop (𝓝[≠] l) :=
      tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun k => (ltl k).ne⟩
    obtain ⟨k, hk⟩ := (this.eventually (iso l hlC)).exists
    exact hk (τ k).2
  have nxt (k) (c) (hc : c ∈ C) (h : (τ k : ℝ) < c) : (τ (k+1) : ℝ) ≤ c := by
    rw [τs]; exact n2 _ c hc h
  refine ⟨fun k => τ k, fun k => (τ k).2, mono, lim, fun c hc => ?_, nxt⟩
  by_contra! hn
  have all (k : ℕ) : (τ k : ℝ) < c := by
    induction k with
    | zero => exact lt_of_le_of_ne (hmin c hc) (hn 0)
    | succ k ih => exact lt_of_le_of_ne (nxt k c hc ih) (hn (k+1))
  obtain ⟨k, hk⟩ := (lim.eventually_ge_atTop c).exists
  exact absurd (all k) (not_lt.2 hk)

/-- Step 5: if there are arbitrarily large crossing times, they form a sequence that tends to
infinity, and the crossing points are all equal or move strictly in one direction. -/
lemma crossings (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hup : Up f p q) {x : ℝ → ℂ}
    (hx : IsSol f U x (Ici 0)) (hu : ∀ S : ℝ, ∃ t, S ≤ t ∧ 0 ≤ t ∧ x t ∈ segment ℝ p q) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ (∀ k, 0 ≤ τ k ∧ x (τ k) ∈ segment ℝ p q) ∧
      (∀ t, 0 ≤ t → x t ∈ segment ℝ p q → ∃ k, τ k = t) ∧
      ((∀ k, x (τ k) = x (τ 0)) ∨ StrictMono (fun k => (T p q (x (τ k))).re) ∨
        StrictAnti (fun k => (T p q (x (τ k))).re)) := by
  let C := {t : ℝ | 0 ≤ t ∧ x t ∈ segment ℝ p q}
  have hC : IsClosed C := by
    have : IsClosed (segment ℝ p q) := by
      rw [segment_eq_image']
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    exact hx.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici this
  have iso : ∀ t ∈ C, ∀ᶠ s in 𝓝[≠] t, s ∉ C := by
    intro t ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds
        (mem_nhdsWithin_iff_eventually.1 (sign_im hup hx (mem_Ici.2 ht.1) ht.2)),
      self_mem_nhdsWithin] with s h1 h2 h3
    have h4 := h1 ⟨mem_Ici.2 h3.1, h2⟩
    have h5 := ((mem_seg hup.1).1 h3.2).1
    rcases lt_or_gt_of_ne h2 with hl | hl
    · linarith [h4.2 hl]
    · linarith [h4.1 hl]
  obtain ⟨τ, hτC, mono, lim, all, nxt⟩ := enumerate hC (fun t ht => ht.1)
    (fun S => let ⟨t, a, b⟩ := hu S; ⟨t, b, a⟩) iso
  refine ⟨τ, lim, hτC, fun t h0 hs => all t ⟨h0, hs⟩, ?_⟩
  -- between two successive times there is no crossing
  have three' (k : ℕ) := three hU hf hup ordConnected_Ici hx (mem_Ici.2 (hτC k).1)
    (mem_Ici.2 (hτC (k+2)).1) (mono (Nat.lt_succ_self k)) (mono (Nat.lt_succ_self (k+1)))
    (hτC k).2 (hτC (k+1)).2 (hτC (k+2)).2 (fun t ht hs => by
      have tC : t ∈ C := ⟨(hτC k).1.trans ht.1, hs⟩
      rcases ht.1.eq_or_lt with h | h
      · exact .inl h.symm
      rcases (nxt k t tC h).eq_or_lt with h | h
      · exact .inr (.inl h.symm)
      · exact .inr (.inr (le_antisymm ht.2 (nxt (k+1) t tC h))))
  have eqstep (k : ℕ) (e : x (τ k) = x (τ (k+1))) : x (τ (k+1)) = x (τ (k+2)) := by
    let P := τ (k+1) - τ k
    have hP : 0 < P := by have := mono (Nat.lt_succ_self k); simp only [P]; linarith
    have rep {t : ℝ} (h1 : 0 ≤ t) (h2 : 0 ≤ t + P) : x (t + P) = x t :=
      hx.repeats hU hf ordConnected_Ici (s := τ k) (mem_Ici.2 (hτC k).1)
        (by simp only [P, add_sub_cancel]; exact mem_Ici.2 (hτC (k+1)).1)
        (by simp only [P, add_sub_cancel]; exact e.symm) (mem_Ici.2 h1) (mem_Ici.2 h2)
    have n0 := (hτC (k+1)).1
    have h1 := rep n0 (by linarith)
    have h2 : τ (k+2) ≤ τ (k+1) + P :=
      nxt (k+1) _ ⟨by linarith, by rw [h1]; exact (hτC (k+1)).2⟩ (by linarith)
    have h3 : τ (k+1) < τ (k+2) := mono (Nat.lt_succ_self (k+1))
    have n1 := (hτC k).1
    have h4 : x (τ (k+2)) = x (τ (k+2) - P) := by
      rw [← rep (t := τ (k+2) - P) (by simp only [P]; linarith) (by linarith), sub_add_cancel]
    have h5 : τ (k+1) ≤ τ (k+2) - P := nxt k _
      ⟨by simp only [P]; linarith, by rw [← h4]; exact (hτC (k+2)).2⟩ (by simp only [P]; linarith)
    rw [show τ (k+2) = τ (k+1) + P by linarith, h1]
  by_cases h01 : x (τ 0) = x (τ 1)
  · left
    have step (k : ℕ) : x (τ k) = x (τ (k+1)) := by
      induction k with
      | zero => exact h01
      | succ k ih => exact eqstep k ih
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← step, ih]
  · right
    rcases three' 0 h01 with h | h
    · left
      have step (k : ℕ) : (T p q (x (τ k))).re < (T p q (x (τ (k+1)))).re := by
        induction k with
        | zero => exact h.1
        | succ k ih =>
          rcases three' k (fun e => by rw [e] at ih; exact lt_irrefl _ ih) with h | h
          · exact h.2
          · linarith [h.1]
      exact strictMono_nat_of_lt_succ step
    · right
      have step (k : ℕ) : (T p q (x (τ (k+1)))).re < (T p q (x (τ k))).re := by
        induction k with
        | zero => exact h.1
        | succ k ih =>
          rcases three' k (fun e => by rw [e] at ih; exact lt_irrefl _ ih) with h | h
          · linarith [h.1]
          · exact h.2
      exact strictAnti_nat_of_succ_lt step

/-- Step 6: the limit set has at most one point in the interior of the section. -/
lemma limit_point (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hup : Up f p q)
    (hsub : segment ℝ p q ⊆ U) {x : ℝ → ℂ} (hx : IsSol f U x (Ici 0)) :
    (omega x ∩ openSegment ℝ p q).Subsingleton := by
  -- there are crossings at arbitrarily large times arbitrarily close to a limit point
  have big {z : ℂ} (hz : z ∈ omega x ∩ openSegment ℝ p q) {ε : ℝ} (hε : 0 < ε) (S : ℝ) :
      ∃ t, S ≤ t ∧ 0 ≤ t ∧ x t ∈ segment ℝ p q ∧ dist (x t) z < ε := by
    obtain ⟨δ, hδ, H⟩ := near_section hU hf hup
      (hsub (openSegment_subset_segment ℝ _ _ hz.2)) hz.2 (lt_min hε one_pos)
    obtain ⟨s, hs, hd⟩ := LimitSets.mem_omega.1 hz.1 δ hδ (max S 0 + 1)
    obtain ⟨t, u, ht, hu, u0, h1, h2⟩ := H _ hd
    have ht' := abs_lt.1 (ht.trans_le (min_le_right _ _))
    have m1 := le_max_left S 0
    have m2 := le_max_right S 0
    have e : x (t + s) = u t := by
      refine (hx.shift (J := uIcc 0 t) s fun r hr => ?_).eqOn hU hf hu isPreconnected_uIcc
        left_mem_uIcc (by simp [u0]) right_mem_uIcc
      rcases mem_uIcc.1 hr with h | h <;> exact mem_Ici.2 (by linarith [h.1])
    refine ⟨t + s, by linarith, by linarith, ?_, ?_⟩
    · rw [e]; exact openSegment_subset_segment ℝ _ _ h1
    · rw [e]; exact h2.trans_le (min_le_left _ _)
  have bound {z z' : ℂ} (hz : z ∈ omega x ∩ openSegment ℝ p q)
      (hz' : z' ∈ omega x ∩ openSegment ℝ p q) : (T p q z').re ≤ (T p q z).re := by
    obtain ⟨τ, lim, hτ, all, dir⟩ := crossings hU hf hup hx fun S => by
      obtain ⟨t, h1, h2, h3, -⟩ := big hz one_pos S
      exact ⟨t, h1, h2, h3⟩
    -- both points are limits of crossing points at late times
    have near {z : ℂ} (hz : z ∈ omega x ∩ openSegment ℝ p q) {η : ℝ} (hη : 0 < η) (n : ℕ) :
        ∃ k, n ≤ k ∧ |(T p q (x (τ k))).re - (T p q z).re| < η := by
      have c : ContinuousAt (fun w => (T p q w).re) z :=
        (continuous_re.comp T_cont).continuousAt
      obtain ⟨ε, hε, hc⟩ := Metric.continuousAt_iff.1 c η hη
      let S := (Finset.range (n+1)).sup' Finset.nonempty_range_add_one τ
      obtain ⟨t, h1, h2, h3, h4⟩ := big hz hε (S + 1)
      obtain ⟨k, rfl⟩ := all t h2 h3
      refine ⟨k, ?_, hc h4⟩
      by_contra! hl
      have := Finset.le_sup' τ (Finset.mem_range.2 (by omega : k < n + 1))
      linarith
    by_contra! hlt
    let η := ((T p q z').re - (T p q z).re) / 2
    have hη : 0 < η := by simp only [η]; linarith
    rcases dir with h | h | h
    · obtain ⟨k, -, h1⟩ := near hz hη 0
      obtain ⟨l, -, h2⟩ := near hz' hη 0
      rw [h k] at h1
      rw [h l] at h2
      rw [abs_lt] at h1 h2
      simp only [η] at h1 h2
      linarith [h1.2, h2.1]
    · obtain ⟨l, -, h2⟩ := near hz' hη 0
      obtain ⟨k, hk, h1⟩ := near hz hη l
      have := h.monotone hk
      rw [abs_lt] at h1 h2
      simp only [η] at h1 h2 this
      linarith [h1.2, h2.1]
    · obtain ⟨k, -, h1⟩ := near hz hη 0
      obtain ⟨l, hl, h2⟩ := near hz' hη k
      have := h.antitone hl
      rw [abs_lt] at h1 h2
      simp only [η] at h1 h2 this
      linarith [h1.2, h2.1]
  intro z hz z' hz'
  refine T_inj hup.1 (Complex.ext (le_antisymm (bound hz' hz) (bound hz hz')) ?_)
  rw [((mem_openSeg hup.1).1 hz.2).1, ((mem_openSeg hup.1).1 hz'.2).1]

lemma between (hpq : p ≠ q) {w₁ w₂ w₃ : ℂ} (s₁ : w₁ ∈ segment ℝ p q) (s₂ : w₂ ∈ segment ℝ p q)
    (s₃ : w₃ ∈ segment ℝ p q)
    (h : ((T p q w₁).re < (T p q w₂).re ∧ (T p q w₂).re < (T p q w₃).re) ∨
      ((T p q w₂).re < (T p q w₁).re ∧ (T p q w₃).re < (T p q w₂).re)) :
    w₁ ≠ w₃ ∧ w₂ ∈ openSegment ℝ w₁ w₃ := by
  have i₁ := ((mem_seg hpq).1 s₁).1
  have i₂ := ((mem_seg hpq).1 s₂).1
  have i₃ := ((mem_seg hpq).1 s₃).1
  have w13 : w₁ ≠ w₃ := by
    rintro rfl
    rcases h with h | h <;> linarith [h.1, h.2]
  refine ⟨w13, ?_⟩
  set a := (T p q w₁).re with ha
  set b := (T p q w₂).re with hb
  set c := (T p q w₃).re with hc
  have hca : c - a ≠ 0 := by rcases h with h | h <;> intro e <;> linarith [h.1, h.2]
  rw [openSegment_eq_image']
  refine ⟨(b - a) / (c - a), ⟨?_, ?_⟩, ?_⟩
  · rcases h with h | h
    · exact div_pos (by linarith [h.1]) (by linarith [h.1, h.2])
    · exact div_pos_of_neg_of_neg (by linarith [h.1]) (by linarith [h.1, h.2])
  · rcases h with h | h
    · rw [div_lt_one (by linarith [h.1, h.2])]; linarith [h.2]
    · rw [div_lt_one_of_neg (by linarith [h.1, h.2])]; linarith [h.2]
  · have e {w : ℂ} (hw : (T p q w).im = 0) : w = p + ((T p q w).re : ℂ) * (q - p) := by
      conv_lhs => rw [T_inv hpq w]
      congr 2
      apply Complex.ext <;> simp [hw]
    have hca' : (c:ℂ) - a ≠ 0 := by exact_mod_cast hca
    change w₁ + ((b - a) / (c - a) : ℝ) • (w₃ - w₁) = w₂
    rw [e i₁, e i₂, e i₃, real_smul, ← ha, ← hb, ← hc]
    push_cast
    field_simp
    ring

/-- `ana.plane-flows.transversal.proof`: parts (a), (b) and (c). -/
theorem transversal (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    (∀ z ∈ U, f z ≠ 0 → ∃ p q e, IsSection f U p q e ∧ z ∈ openSegment ℝ p q) ∧
    ∀ p q e, IsSection f U p q e →
      (∀ z ∈ openSegment ℝ p q, ∀ ε > 0, ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∃ (t : ℝ) (x : ℝ → ℂ), |t| < ε ∧
        IsSol f U x (uIcc 0 t) ∧ x 0 = w ∧ x t ∈ segment ℝ p q ∧ dist (x t) z < ε) ∧
      (∀ (x : ℝ → ℂ) (I : Set ℝ), I.OrdConnected → IsSol f U x I →
        ∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ t₃ ∈ I, t₁ < t₂ → t₂ < t₃ → x t₁ ∈ segment ℝ p q →
        x t₂ ∈ segment ℝ p q → x t₃ ∈ segment ℝ p q →
        (∀ t ∈ Icc t₁ t₃, t ≠ t₁ → t ≠ t₂ → t ≠ t₃ → x t ∉ segment ℝ p q) → x t₁ ≠ x t₂ →
        x t₁ ≠ x t₃ ∧ x t₂ ∈ openSegment ℝ (x t₁) (x t₃)) ∧
      (∀ x : ℝ → ℂ, IsSol f U x (Ici 0) → (omega x ∩ openSegment ℝ p q).Subsingleton) := by
  refine ⟨fun z hz h0 => exists_section hU hf.continuousOn hz h0, fun p q e hs => ?_⟩
  obtain ⟨p', q', hup, es, eo⟩ := hs.up
  refine ⟨fun z hz ε hε => ?_, ?_, fun x hx => ?_⟩
  · rw [← eo] at hz
    obtain ⟨δ, hδ, H⟩ := near_section hU hf hup
      (hs.sub (es ▸ openSegment_subset_segment ℝ _ _ hz)) hz hε
    refine ⟨ball z δ, ball_mem_nhds z hδ, fun w hw => ?_⟩
    obtain ⟨t, x, h1, h2, h3, h4, h5⟩ := H w hw
    exact ⟨t, x, h1, h2, h3, es ▸ openSegment_subset_segment ℝ _ _ h4, h5⟩
  · intro x I hI hx t₁ m₁ t₂ _ t₃ m₃ h12 h23 s₁ s₂ s₃ off hne
    rw [← es] at s₁ s₂ s₃ off
    refine between hup.1 s₁ s₂ s₃ (three hU hf hup hI hx m₁ m₃ h12 h23 s₁ s₂ s₃ ?_ hne)
    intro t ht h
    by_contra! hn
    exact off t ht hn.1 hn.2.1 hn.2.2 h
  · rw [← eo]
    exact limit_point hU hf hup (es ▸ hs.sub) hx

end Arche.Lessons.PlaneFlows.Transversal
