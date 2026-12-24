import Arche.Lessons.PlaneFlows.SharedB

/-! Liénard's equation: the flow for `t ≥ 0`, and Step 1 of `ana.plane-flows.lienard.proof`. -/

namespace Arche.Lessons.PlaneFlows.Lienard
open Set Filter Topology Metric
noncomputable section

/-- The system `x' = y - F(x)`, `y' = -x`. -/
def field (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2 - F p.1, -p.1)

/-- The hypotheses on `F` that are used: the third condition of the text is not needed. -/
structure Friction (F : ℝ → ℝ) (a : ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  odd : ∀ x, F (-x) = -F x
  a0 : 0 < a
  neg : ∀ x, 0 < x → x < a → F x < 0
  pos : ∀ x, a < x → 0 < F x
  mono : MonotoneOn F (Ici a)

variable {F : ℝ → ℝ} {a : ℝ}

lemma Friction.zero (h : Friction F a) : F 0 = 0 := by have := h.odd 0; simp at this; linarith

lemma Friction.at_a (h : Friction F a) : F a = 0 := by
  have c := h.smooth.continuous.continuousAt (x := a)
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio a))) ?_
    filter_upwards [Ioo_mem_nhdsLT h.a0] with x hx using (h.neg x hx.1 hx.2).le
  · refine ge_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (h.pos x hx).le

lemma Friction.nonneg (h : Friction F a) {x : ℝ} (hx : a ≤ x) : 0 ≤ F x := by
  rcases hx.eq_or_lt with e | e
  · rw [← e, h.at_a]
  · exact (h.pos x e).le

lemma Friction.nonpos (h : Friction F a) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ a) : F x ≤ 0 := by
  rcases h0.eq_or_lt with e | e
  · rw [← e, h.zero]
  rcases hx.eq_or_lt with e' | e'
  · rw [e', h.at_a]
  · exact (h.neg x e e').le

/-- `F` is bounded below on `[0, ∞)`. -/
lemma Friction.below (h : Friction F a) : ∃ m, 0 ≤ m ∧ ∀ x, 0 ≤ x → -m ≤ F x := by
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 a)
    h.smooth.continuous.continuousOn
  refine ⟨|m|, abs_nonneg m, fun x hx => ?_⟩
  rcases le_total x a with e | e
  · exact neg_le_of_abs_le ((hm x ⟨hx, e⟩).trans (le_abs_self m))
  · exact (neg_nonpos.2 (abs_nonneg m)).trans (h.nonneg e)

lemma Friction.field_smooth (h : Friction F a) : ContDiffOn ℝ 1 (field F) univ :=
  ((contDiff_snd.sub (h.smooth.comp contDiff_fst)).prodMk contDiff_fst.neg).contDiffOn

/-! Monotone functions on parts of `[0, ∞)`. -/

section Mono
variable {g g' : ℝ → ℝ} {p q : ℝ}

lemma smono (d : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t) (hp : 0 ≤ p)
    (pos : ∀ t ∈ Ioo p q, 0 < g' t) : StrictMonoOn g (Icc p q) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc p q)
    (fun t ht => (d t (hp.trans ht.1)).continuousWithinAt.mono fun s hs => hp.trans hs.1)
    fun t ht => ?_
  rw [interior_Icc] at ht
  rw [((d t (hp.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (hp.trans_lt ht.1))).deriv]
  exact pos t ht

lemma wmono (d : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t) (hp : 0 ≤ p)
    (pos : ∀ t ∈ Ioo p q, 0 ≤ g' t) : MonotoneOn g (Icc p q) := by
  have e (t) (ht : t ∈ Ioo p q) :=
    (d t (hp.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (hp.trans_lt ht.1))
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun t ht => (d t (hp.trans ht.1)).continuousWithinAt.mono fun s hs => hp.trans hs.1)
    (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Icc] at ht
  · exact (e t ht).differentiableAt.differentiableWithinAt
  · rw [(e t ht).deriv]; exact pos t ht

lemma santi (d : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t) (hp : 0 ≤ p)
    (neg : ∀ t ∈ Ioo p q, g' t < 0) : StrictAntiOn g (Icc p q) := by
  intro s hs t ht st
  have := smono (g := fun t => -g t) (fun t ht => (d t ht).neg) hp
    (fun t ht => neg_pos.2 (neg t ht)) hs ht st
  simpa using this

lemma wanti (d : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t) (hp : 0 ≤ p)
    (neg : ∀ t ∈ Ioo p q, g' t ≤ 0) : AntitoneOn g (Icc p q) := by
  intro s hs t ht st
  have := wmono (g := fun t => -g t) (fun t ht => (d t ht).neg) hp
    (fun t ht => neg_nonneg.2 (neg t ht)) hs ht st
  simpa using this

/-- A function whose derivative is at most `-k < 0` from some time on becomes negative. -/
lemma falls (d : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t) (hp : 0 ≤ p) {k : ℝ}
    (hk : 0 < k) (neg : ∀ t, p < t → g' t ≤ -k) (C : ℝ) : ∃ t ≥ p, g t < C := by
  have d' (t) (ht : 0 ≤ t) : HasDerivWithinAt (fun t => g t + k * t) (g' t + k * 1) (Ici 0) t :=
    (d t ht).add ((hasDerivWithinAt_id t _).const_mul k)
  let q := p + (|g p - C| + 1) / k
  have pq : p ≤ q := by
    have : 0 ≤ (|g p - C| + 1) / k := by positivity
    simp only [q]; linarith
  have := wanti d' hp (q := q) (fun t ht => by linarith [neg t ht.1]) ⟨le_rfl, pq⟩ ⟨pq, le_rfl⟩ pq
  have e : k * q = k * p + (|g p - C| + 1) := by simp only [q]; field_simp
  refine ⟨q, pq, ?_⟩
  simp only at this
  linarith [le_abs_self (g p - C)]
end Mono

/-! The flow for `t ≥ 0`. -/

section Solution
variable {z : ℝ → ℝ × ℝ}

lemma dx (hz : IsSol (field F) univ z (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => (z t).1) ((z t).2 - F (z t).1) (Ici 0) t :=
  hasDerivWithinAt_fst (hz t ht).2

lemma dy (hz : IsSol (field F) univ z (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => (z t).2) (-(z t).1) (Ici 0) t :=
  hasDerivWithinAt_snd (hz t ht).2

/-- The energy. -/
def en (p : ℝ × ℝ) : ℝ := 1 / 2 * (p.1 ^ 2 + p.2 ^ 2)

lemma dE {J : Set ℝ} (hz : IsSol (field F) univ z J) (t : ℝ) (ht : t ∈ J) :
    HasDerivWithinAt (fun t => en (z t)) (-((z t).1 * F (z t).1)) J t := by
  have a := hasDerivWithinAt_fst (hz t ht).2
  have b := hasDerivWithinAt_snd (hz t ht).2
  refine (((a.pow 2).add (b.pow 2)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp [field]; ring
end Solution

/-- The energy is gained at a bounded rate. -/
lemma Friction.rate (h : Friction F a) : ∃ C, 0 ≤ C ∧ ∀ x, -(x * F x) ≤ C := by
  have c : Continuous fun x => x * F x := continuous_id.mul h.smooth.continuous
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 a) c.continuousOn
  have key (x) (hx : 0 ≤ x) : -(x * F x) ≤ |m| := by
    rcases le_total x a with e | e
    · exact (neg_le_abs _).trans ((hm x ⟨hx, e⟩).trans (le_abs_self m))
    · exact (neg_nonpos.2 (mul_nonneg hx (h.nonneg e))).trans (abs_nonneg m)
  refine ⟨|m|, abs_nonneg m, fun x => ?_⟩
  rcases le_total 0 x with e | e
  · exact key x e
  · have := key (-x) (by linarith)
    rw [h.odd] at this; linarith

/-- Every solution exists for all `t ≥ 0`, because the energy grows at most linearly. -/
lemma Friction.exists (h : Friction F a) (w : ℝ × ℝ) :
    ∃ z, IsSol (field F) univ z (Ici 0) ∧ z 0 = w := by
  obtain ⟨C, C0, hC⟩ := h.rate
  refine exists_of_finite isOpen_univ h.field_smooth fun T hT => ?_
  let R := en w + C * T + 1
  have cen : Continuous en := by unfold en; fun_prop
  have cK : IsCompact {p | en p ≤ R} := by
    refine isCompact_of_isClosed_isBounded (isClosed_le cen continuous_const)
      ((isBounded_closedBall (x := (0:ℝ × ℝ)) (r := √(2 * R))).subset fun p hp => ?_)
    have hp : en p ≤ R := hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
    · rw [Real.norm_eq_abs, sq_abs]; simp only [en] at hp; nlinarith [sq_nonneg p.2]
    · rw [Real.norm_eq_abs, sq_abs]; simp only [en] at hp; nlinarith [sq_nonneg p.1]
  obtain ⟨M⟩ := exists_model isOpen_univ h.field_smooth cK (subset_univ _)
  have ce : Continuous fun t => en (M.φ t w) := cen.comp (M.cont_time w)
  -- the energy on a part where the new field is the old one
  have grow (s) (hs : 0 ≤ s) (hR : ∀ t ∈ Icc 0 s, en (M.φ t w) ≤ R) :
      en (M.φ s w) ≤ en w + C * s := by
    have sol : IsSol (field F) univ (fun t => M.φ t w) (Icc 0 s) :=
      M.isSol fun t ht => M.sub (hR t ht)
    have := (convex_Icc 0 s).image_sub_le_mul_sub_of_deriv_le (C := C) ce.continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        exact ((dE sol t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [((dE sol t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
        exact hC _) 0 ⟨le_rfl, hs⟩ s ⟨hs, le_rfl⟩ hs
    rw [M.zero, sub_zero] at this
    linarith
  have all : ∀ t ∈ Icc 0 T, en (M.φ t w) ≤ R := by
    by_contra! c
    obtain ⟨t, ht, far⟩ := c
    have cB : IsCompact (Icc 0 t ∩ {t | R - 1 / 2 ≤ en (M.φ t w)}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const ce)
    obtain ⟨s, ⟨hs, hs'⟩, least⟩ := cB.exists_isLeast ⟨t, ⟨ht.1, le_rfl⟩, by
      change R - 1 / 2 ≤ _; linarith⟩
    have hs' : R - 1 / 2 ≤ en (M.φ s w) := hs'
    have before (r) (hr : r ∈ Ico 0 s) : en (M.φ r w) ≤ R - 1 / 2 := by
      by_contra! c
      exact hr.2.not_ge (least ⟨⟨hr.1, hr.2.le.trans hs.2⟩, c.le⟩)
    have sT := hs.2.trans ht.2
    have m : C * s ≤ C * T := by gcongr
    have at_s : en (M.φ s w) ≤ R - 1 / 2 := by
      rcases hs.1.eq_or_lt with e | e
      · rw [← e, M.zero]; have := mul_nonneg C0 hT; simp only [R]; linarith
      · refine le_of_tendsto (ce.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s))) ?_
        filter_upwards [Ioo_mem_nhdsLT e] with r hr using before r ⟨hr.1.le, hr.2⟩
    have := grow s hs.1 fun r hr => by
      rcases hr.2.eq_or_lt with e | e
      · rw [e]; linarith
      · linarith [before r ⟨hr.1, e⟩]
    simp only [R] at hs'
    linarith
  exact ⟨_, M.isSol fun t ht => M.sub (all t ht), M.zero w⟩

/-- `φ t w` is the solution with the start `w`, for `t ≥ 0`. -/
structure Flow (F : ℝ → ℝ) (φ : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  sol : ∀ w, IsSol (field F) univ (fun t => φ t w) (Ici 0)
  zero : ∀ w, φ 0 w = w
  smooth : ContDiffOn ℝ 1 (field F) univ
  odd : ∀ x, F (-x) = -F x

lemma Friction.flow (h : Friction F a) : ∃ φ, Flow F φ := by
  choose φ h1 h2 using h.exists
  exact ⟨fun t w => φ w t, h1, h2, h.field_smooth, h.odd⟩

section FlowSection
variable {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (H : Flow F φ)
include H

lemma Flow.unique {z : ℝ → ℝ × ℝ} (hz : IsSol (field F) univ z (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    z t = φ t (z 0) :=
  hz.eqOn isOpen_univ H.smooth (H.sol _) isPreconnected_Ici self_mem_Ici (H.zero _).symm ht

lemma Flow.add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (w : ℝ × ℝ) : φ (s + t) w = φ t (φ s w) := by
  have := H.unique ((H.sol w).shift (J := Ici 0) s fun t ht => add_nonneg ht hs) ht
  simp only [zero_add] at this
  rwa [add_comm]

/-- Orbits do not cross. -/
lemma Flow.inj {t : ℝ} (ht : 0 ≤ t) {v w : ℝ × ℝ} (h : φ t v = φ t w) : v = w := by
  have := (H.sol v).eqOn isOpen_univ H.smooth (H.sol w) isPreconnected_Ici (s := t) ht h self_mem_Ici
  simpa only [H.zero] using this

/-- The symmetry. -/
lemma Flow.neg {t : ℝ} (ht : 0 ≤ t) (w : ℝ × ℝ) : φ t (-w) = -φ t w := by
  have s : IsSol (field F) univ (fun t => -φ t w) (Ici 0) := fun t ht => ⟨trivial, by
    refine ((H.sol w) t ht).2.neg.congr_deriv ?_
    simp only [field, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg, H.odd]
    congr 1; ring⟩
  have := H.unique s ht
  simp only [H.zero] at this
  exact this.symm

lemma Flow.fix {t : ℝ} (ht : 0 ≤ t) (h0 : F 0 = 0) : φ t 0 = 0 := by
  have s : IsSol (field F) univ (fun _ => (0:ℝ × ℝ)) (Ici 0) := fun t _ => ⟨trivial, by
    have : field F 0 = 0 := by simp [field, h0]
    rw [this]; exact hasDerivWithinAt_const _ _ _⟩
  exact (H.unique s ht).symm

lemma Flow.near (w : ℝ × ℝ) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (e0 : 0 < ε) :
    ∃ δ > 0, ∀ v, dist v w < δ → ∀ t ∈ Icc 0 T, dist (φ t v) (φ t w) < ε := by
  obtain ⟨δ, d0, h⟩ := ((H.sol w).mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)).nearby isOpen_univ
    H.smooth ⟨le_rfl, hT⟩ e0
  refine ⟨δ, d0, fun v hv t ht => ?_⟩
  obtain ⟨z, hz, z0, hz2⟩ := h v (by rwa [H.zero])
  have := ((H.sol v).mono Icc_subset_Ici_self).eqOn isOpen_univ H.smooth hz isPreconnected_Icc
    ⟨le_rfl, hT⟩ ((H.zero v).trans z0.symm) ht
  simp only at this
  rw [this]; exact hz2 t ht
end FlowSection

/-! Step 1. -/

section Step1
variable {z : ℝ → ℝ × ℝ}

/-- The first time at which a continuous function on `[0, ∞)` is at most `0`. -/
lemma first {g : ℝ → ℝ} (cg : ContinuousOn g (Ici 0)) (h0 : 0 < g 0) (h : ∃ t, 0 ≤ t ∧ g t ≤ 0) :
    ∃ t > 0, g t = 0 ∧ ∀ s ∈ Ico 0 t, 0 < g s := by
  obtain ⟨t, ht, gt⟩ := h
  have c : ContinuousOn g (Icc 0 t) := cg.mono Icc_subset_Ici_self
  have cB : IsCompact (Icc 0 t ∩ g ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨s, ⟨hs, gs⟩, least⟩ := cB.exists_isLeast ⟨t, ⟨ht, le_rfl⟩, gt⟩
  have before (r) (hr : r ∈ Ico 0 s) : 0 < g r := by
    by_contra! k
    exact hr.2.not_ge (least ⟨⟨hr.1, hr.2.le.trans hs.2⟩, k⟩)
  have s0 : 0 < s := hs.1.lt_of_ne fun e => by
    rw [← e] at gs; exact h0.not_ge gs
  refine ⟨s, s0, le_antisymm gs ?_, before⟩
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc' hs.1 (c.mono (Icc_subset_Icc_right hs.2))
    ⟨gs, h0.le⟩
  rcases hr.2.eq_or_lt with k | k
  · rw [← k, e]
  · exact absurd e (before r ⟨hr.1, k⟩).ne'

/-- The rising part: from a point with `x ≥ 0` and `y > F(x)` the curve `y = F(x)` is reached. -/
lemma rise (h : Friction F a) (hz : IsSol (field F) univ z (Ici 0)) (x0 : 0 ≤ (z 0).1)
    (y0 : F (z 0).1 < (z 0).2) :
    ∃ t₁ > 0, (∀ t ∈ Ico 0 t₁, F (z t).1 < (z t).2) ∧ (z t₁).2 = F (z t₁).1 ∧
      ∀ t ∈ Ioc 0 t₁, 0 < (z t).1 := by
  have cg : ContinuousOn (fun t => (z t).2 - F (z t).1) (Ici 0) :=
    (continuous_snd.comp_continuousOn hz.continuousOn).sub
      (h.smooth.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hz.continuousOn))
  have ex : ∃ t, 0 ≤ t ∧ (z t).2 - F (z t).1 ≤ 0 := by
    by_contra! c
    obtain ⟨m, m0, hm⟩ := h.below
    have up (s t : ℝ) (hs : 0 ≤ s) (st : s < t) : (z s).1 < (z t).1 :=
      smono (dx hz) hs (fun r hr => c r (hs.trans hr.1.le)) ⟨le_rfl, st.le⟩ ⟨st.le, le_rfl⟩ st
    have k0 : 0 < (z 1).1 := x0.trans_lt (up 0 1 le_rfl one_pos)
    obtain ⟨t, ht, low⟩ := falls (dy hz) zero_le_one k0
      (fun t ht => neg_le_neg (up 1 t zero_le_one ht).le) (-m)
    have t0 : 0 ≤ t := zero_le_one.trans ht
    have : 0 ≤ (z t).1 := by
      rcases ht.eq_or_lt with e | e
      · rw [← e]; exact k0.le
      · exact k0.le.trans (up 1 t zero_le_one e).le
    linarith [c t t0, hm _ this]
  obtain ⟨t₁, t0, e, before⟩ := first cg (sub_pos.2 y0) ex
  refine ⟨t₁, t0, fun t ht => sub_pos.1 (before t ht), sub_eq_zero.1 e, fun t ht => ?_⟩
  exact x0.trans_lt (smono (dx hz) le_rfl (fun r hr => before r ⟨hr.1.le, hr.2⟩)
    ⟨le_rfl, t0.le⟩ ⟨ht.1.le, ht.2⟩ ht.1)

/-- Below the curve `y = F(x)` the solution stays below it as long as `x > 0`: at the curve the
derivative of `y - F(x)` is `-x < 0`. -/
lemma below_curve (h : Friction F a) (hz : IsSol (field F) univ z (Ici 0))
    (y0 : (z 0).2 ≤ F (z 0).1) {T : ℝ} (pos : ∀ t ∈ Ico 0 T, 0 < (z t).1) :
    ∀ t ∈ Ioo 0 T, (z t).2 < F (z t).1 := by
  intro t ht
  by_contra! c
  have cz1 : ContinuousOn (fun t => (z t).1) (Ici 0) :=
    continuous_fst.comp_continuousOn hz.continuousOn
  let k := fun t => deriv F (z (max t 0)).1
  have ck : Continuous k := (h.smooth.continuous_deriv le_rfl).comp
    (cz1.comp_continuous (by fun_prop) fun t => le_max_right t 0)
  let A := fun t => ∫ s in (0:ℝ)..t, k s
  have dA (t) : HasDerivAt A (k t) t := (ck.integral_hasStrictDerivAt 0 t).hasDerivAt
  have dg (t) (ht : 0 ≤ t) : HasDerivWithinAt (fun t => ((z t).2 - F (z t).1) * Real.exp (A t))
      (-(z t).1 * Real.exp (A t)) (Ici 0) t := by
    have dF := ((h.smooth.differentiable (by simp)) (z t).1).hasDerivAt.comp_hasDerivWithinAt t
      (dx hz t ht)
    refine (((dy hz t ht).sub dF).mul (dA t).hasDerivWithinAt.exp).congr_deriv ?_
    simp only [k, max_eq_left ht, Function.comp, Pi.sub_apply]
    ring
  have := santi dg le_rfl (q := t) (fun s hs => by
    have := mul_pos (pos s ⟨hs.1.le, hs.2.trans ht.2⟩) (Real.exp_pos (A s))
    linarith) ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  have p1 : 0 ≤ ((z t).2 - F (z t).1) * Real.exp (A t) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have p2 : ((z 0).2 - F (z 0).1) * Real.exp (A 0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  simp only at this
  linarith

/-- The falling part: from a point with `x > 0` and `y ≤ F(x)` the lower half of the axis `x = 0`
is reached. -/
lemma fall (h : Friction F a) (hz : IsSol (field F) univ z (Ici 0)) (x0 : 0 < (z 0).1)
    (y0 : (z 0).2 ≤ F (z 0).1) :
    ∃ T > 0, (∀ t ∈ Ico 0 T, 0 < (z t).1) ∧ (∀ t ∈ Ioc 0 T, (z t).2 < F (z t).1) ∧
      (z T).1 = 0 ∧ (z T).2 < 0 := by
  have cz1 : ContinuousOn (fun t => (z t).1) (Ici 0) :=
    continuous_fst.comp_continuousOn hz.continuousOn
  have cz2 : ContinuousOn (fun t => (z t).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hz.continuousOn
  have ex : ∃ t, 0 ≤ t ∧ (z t).1 ≤ 0 := by
    by_contra! c
    have low (t) (ht : 0 < t) : (z t).2 < F (z t).1 :=
      below_curve h hz y0 (T := t + 1) (fun s hs => c s hs.1) t ⟨ht, by linarith⟩
    have anti : AntitoneOn (fun t => (z t).1) (Ici 0) := fun s hs t ht st =>
      wanti (dx hz) hs (fun r hr => by linarith [low r (lt_of_le_of_lt hs hr.1)])
        ⟨le_rfl, st⟩ ⟨st, le_rfl⟩ st
    obtain ⟨l, l0, hl, lim⟩ := tendsto_of_antitone anti (b := 0) fun t ht => (c t ht).le
    obtain ⟨m, m0, hm⟩ := h.below
    have ydec (s t : ℝ) (hs : 0 ≤ s) (st : s < t) : (z t).2 < (z s).2 :=
      santi (dy hz) hs (fun r hr => neg_neg_of_pos (c r (hs.trans hr.1.le)))
        ⟨le_rfl, st.le⟩ ⟨st.le, le_rfl⟩ st
    rcases l0.eq_or_lt with e | e
    · -- `x → 0`
      rw [← e] at lim
      have ypos (t) (ht : 0 ≤ t) : 0 < (z t).2 := by
        by_contra! k
        obtain ⟨ε, he⟩ : ∃ ε, ε = -(z (t + 1)).2 := ⟨_, rfl⟩
        have e0 : 0 < ε := by linarith [ydec t (t + 1) ht (by linarith)]
        have lF : Tendsto (fun t => F (z t).1) atTop (𝓝 0) := by
          have := (h.smooth.continuous.tendsto 0).comp lim
          rwa [h.zero] at this
        obtain ⟨S, hS⟩ := eventually_atTop.1 (lF.eventually_const_lt (show -(ε / 2) < 0 by linarith))
        obtain ⟨r, hr, neg⟩ := falls (dx hz) (p := max S (t + 1))
          ((by linarith : 0 ≤ t + 1).trans (le_max_right _ _)) (half_pos e0) (fun r hr => by
            have h1 := hS r ((le_max_left _ _).trans hr.le)
            have h2 := ydec (t + 1) r (by linarith) ((le_max_right _ _).trans_lt hr)
            linarith) 0
        exact (c r (((by linarith : 0 ≤ t + 1).trans (le_max_right _ _)).trans hr)).not_gt neg
      obtain ⟨S, hS⟩ := eventually_atTop.1 (lim.eventually_lt_const h.a0)
      have s0 : 0 < max S 1 := one_pos.trans_le (le_max_right _ _)
      have := h.neg _ (c _ s0.le) (hS (max S 1) (le_max_left _ _))
      linarith [low _ s0, ypos _ s0.le]
    · -- `x → l > 0`
      obtain ⟨t, t0, ht⟩ := falls (dy hz) le_rfl e (fun t ht => neg_le_neg (hl t ht.le)) (-m - 1)
      obtain ⟨r, hr, neg⟩ := falls (dx hz) (p := t) t0 one_pos (fun r hr => by
        linarith [ydec t r t0 hr, hm _ (c r (t0.trans hr.le)).le]) 0
      exact (c r (le_trans t0 hr)).not_gt neg
  obtain ⟨T, T0, e, before⟩ := first cz1 x0 ex
  have low := below_curve h hz y0 before
  have yT : (z T).2 ≤ 0 := by
    have sub : Ioo 0 T ⊆ Ici 0 := fun s hs => hs.1.le
    have := le_of_tendsto_of_tendsto
      ((cz2 T T0.le).tendsto.mono_left (nhdsWithin_mono T sub))
      ((h.smooth.continuous.continuousAt.tendsto.comp (cz1 T T0.le).tendsto).mono_left
        (nhdsWithin_mono T sub))
      (f := fun t => (z t).2) (g := F ∘ fun t => (z t).1) (hb := ?_) (h := ?_)
    · simpa [e, h.zero] using this
    · rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo T0.ne]; exact ⟨T0.le, le_rfl⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht using (low t ht).le
  have yT' : (z T).2 < 0 := by
    refine yT.lt_of_ne fun k => ?_
    have zT : z T = 0 := Prod.ext e k
    have s : IsSol (field F) univ (fun _ => (0:ℝ × ℝ)) (Ici 0) := fun t _ => ⟨trivial, by
      have : field F 0 = 0 := by simp [field, h.zero]
      rw [this]; exact hasDerivWithinAt_const _ _ _⟩
    have := hz.eqOn isOpen_univ h.field_smooth s isPreconnected_Ici (s := T) T0.le zT self_mem_Ici
    rw [this] at x0
    exact lt_irrefl _ x0
  refine ⟨T, T0, before, fun t ht => ?_, e, yT'⟩
  rcases ht.2.eq_or_lt with k | k
  · rw [k, e, h.zero]; exact yT'
  · exact low t ⟨ht.1, k⟩

/-- An arc: the solution `z` starts at `(0, η)`, it reaches the curve `y = F(x)` at the time `t₁` and
the axis `x = 0` at the time `T`. -/
structure Arc (F : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (η t₁ T : ℝ) : Prop where
  sol : IsSol (field F) univ z (Ici 0)
  start : z 0 = (0, η)
  t0 : 0 < t₁
  tT : t₁ < T
  xpos : ∀ t ∈ Ioo 0 T, 0 < (z t).1
  above : ∀ t ∈ Ico 0 t₁, F (z t).1 < (z t).2
  top : (z t₁).2 = F (z t₁).1
  under : ∀ t ∈ Ioc t₁ T, (z t).2 < F (z t).1
  xT : (z T).1 = 0
  yT : (z T).2 < 0

/-- Step 1. Each solution that starts in `(0, η)` with `η > 0` describes an arc. -/
theorem step1 (h : Friction F a) (hz : IsSol (field F) univ z (Ici 0)) {η : ℝ} (e0 : 0 < η)
    (z0 : z 0 = (0, η)) : ∃ t₁ T, Arc F z η t₁ T := by
  obtain ⟨t₁, t0, ab, top, xp⟩ := rise h hz (by rw [z0]) (by rw [z0]; simpa [h.zero] using e0)
  have hz' := hz.shift (J := Ici 0) t₁ fun t ht => add_nonneg ht t0.le
  obtain ⟨S, S0, xp', un, xT, yT⟩ := fall h hz' (by simpa using xp t₁ ⟨t0, le_rfl⟩)
    (by simpa using top.le)
  refine ⟨t₁, S + t₁, hz, z0, t0, by linarith, fun t ht => ?_, ab, top, fun t ht => ?_, xT, yT⟩
  · rcases le_total t t₁ with k | k
    · exact xp t ⟨ht.1, k⟩
    · simpa using xp' (t - t₁) ⟨by linarith, by linarith [ht.2]⟩
  · simpa using un (t - t₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Step 1. Each solution with `x(0) > 0` reaches the lower half of the axis `x = 0`. -/
theorem step1' (h : Friction F a) (hz : IsSol (field F) univ z (Ici 0)) (x0 : 0 < (z 0).1) :
    ∃ T > 0, (z T).1 = 0 ∧ (z T).2 < 0 := by
  rcases le_or_gt (z 0).2 (F (z 0).1) with k | k
  · obtain ⟨T, T0, -, -, r⟩ := fall h hz x0 k
    exact ⟨T, T0, r⟩
  · obtain ⟨t₁, t0, -, top, xp⟩ := rise h hz x0.le k
    have hz' := hz.shift (J := Ici 0) t₁ fun t ht => add_nonneg ht t0.le
    obtain ⟨S, S0, -, -, r⟩ := fall h hz' (by simpa using xp t₁ ⟨t0, le_rfl⟩) (by simpa using top.le)
    exact ⟨S + t₁, by linarith, r⟩
end Step1
end
end Arche.Lessons.PlaneFlows.Lienard
