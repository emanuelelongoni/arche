import Arche.Lessons.PlaneFlows.LienardMap

/-! Liénard's equation: the return map is continuous, small arcs stay in `x < a` (Step 2), and large
arcs lose energy (Step 4 of `ana.plane-flows.lienard.proof`). -/

namespace Arche.Lessons.PlaneFlows.Lienard
open Set Filter Topology Metric
noncomputable section

variable {F : ℝ → ℝ} {a : ℝ} {φ : ℝ → ℝ × ℝ → ℝ × ℝ} {t₁ T : ℝ → ℝ}

/-- The arcs for all `η > 0`. -/
def Arcs (F : ℝ → ℝ) (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (t₁ T : ℝ → ℝ) : Prop :=
  ∀ η, 0 < η → Arc F (fun t => φ t (0, η)) η (t₁ η) (T η)

/-- `π(η)`, the height of the next crossing. -/
def ret (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (T : ℝ → ℝ) (η : ℝ) : ℝ := -(φ (T η) (0, η)).2

/-- `Δ(η)`, the gain of energy in half a turn. -/
def gn (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (T : ℝ → ℝ) (η : ℝ) : ℝ := 1 / 2 * (ret φ T η ^ 2 - η ^ 2)

lemma dist_axis (η η' : ℝ) : dist ((0, η') : ℝ × ℝ) (0, η) = |η' - η| := by
  simp [Prod.dist_eq, Real.dist_eq]

lemma fst_near {p q : ℝ × ℝ} {ε : ℝ} (h : dist p q < ε) : |p.1 - q.1| < ε :=
  (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using h)

lemma snd_near {p q : ℝ × ℝ} {ε : ℝ} (h : dist p q < ε) : |p.2 - q.2| < ε :=
  (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using h)

section Continuity
variable (h : Friction F a) (H : Flow F φ) (A : Arcs F φ t₁ T)
include h H A

/-- Step 2. The time of the crossing is continuous. -/
lemma time_near {η : ℝ} (e0 : 0 < η) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ δ > 0, ∀ η', 0 < η' → |η' - η| < δ → |T η' - T η| < ε := by
  have B := A η e0
  have TT := B.T0
  have cx : ContinuousOn (fun t => (φ t (0, η)).1) (Ici 0) :=
    continuous_fst.comp_continuousOn (H.sol _).continuousOn
  have cy : ContinuousOn (fun t => (φ t (0, η)).2) (Ici 0) :=
    continuous_snd.comp_continuousOn (H.sol _).continuousOn
  -- a time shortly after `T η` with `x < 0`
  obtain ⟨s, s1, s2, sx⟩ : ∃ s, T η < s ∧ s < T η + ε ∧ (φ s (0, η)).1 < 0 := by
    have cv : ContinuousOn (fun t => (φ t (0, η)).2 - F (φ t (0, η)).1) (Ici 0) :=
      cy.sub (h.smooth.continuous.comp_continuousOn cx)
    have neg : (φ (T η) (0, η)).2 - F (φ (T η) (0, η)).1 < 0 := sub_neg.2 (B.under _ ⟨B.tT, le_rfl⟩)
    have ev := (cv.continuousAt (Ici_mem_nhds TT)).eventually_lt_const neg
    obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1 ev
    let s := T η + min d ε / 2
    have m0 : 0 < min d ε := lt_min d0 ε0
    refine ⟨s, by simp only [s]; linarith, by simp only [s]; linarith [min_le_right d ε], ?_⟩
    have ss : T η < s := by simp only [s]; linarith
    have := santi (dx (H.sol (0, η))) TT.le (q := s) (fun t ht => hd (by
      rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
      have := ht.2; simp only [s] at this; linarith [min_le_left d ε])) ⟨le_rfl, ss.le⟩
      ⟨ss.le, le_rfl⟩ ss
    have e := B.xT
    simp only at this e
    linarith
  -- a time before which `y > η / 2`
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ t ∈ Icc 0 r, η / 2 < (φ t (0, η)).2 := by
    have := (cy 0 self_mem_Ici).eventually_const_lt (show η / 2 < (φ 0 (0, η)).2 by
      rw [H.zero]; exact half_lt_self e0)
    obtain ⟨d, d0, hd⟩ := Metric.mem_nhdsWithin_iff.1 this
    refine ⟨d / 2, by linarith, fun t ht => hd ⟨?_, ht.1⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  -- in between `x` has a positive minimum
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ t ∈ Icc r (T η - ε), m ≤ (φ t (0, η)).1 := by
    rcases (Icc r (T η - ε)).eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, by simp [e]⟩
    · obtain ⟨u, hu, least⟩ := isCompact_Icc.exists_isMinOn ne
        (cx.mono fun t ht => r0.le.trans ht.1)
      exact ⟨_, B.xpos u ⟨r0.trans_le hu.1, by linarith [hu.2]⟩, fun t ht => least ht⟩
  obtain ⟨δ, d0, near⟩ := H.near (0, η) (T := s) (TT.trans s1).le
    (lt_min (half_pos e0) (lt_min m0 (neg_pos.2 sx)))
  refine ⟨δ, d0, fun η' e0' hη => ?_⟩
  have near := near (0, η') (by rwa [dist_axis])
  have B' := A η' e0'
  have up : T η' < s := by
    by_contra! c
    have n := (fst_near (near s ⟨(TT.trans s1).le, le_rfl⟩)).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    have := B'.x_nonneg ⟨(TT.trans s1).le, c⟩
    linarith [(abs_lt.1 n).2]
  have n := near (T η') ⟨B'.T0.le, up.le⟩
  have lo1 : r < T η' := by
    by_contra! c
    have := hr _ ⟨B'.T0.le, c⟩
    have k := (snd_near n).trans_le (min_le_left _ _)
    have := B'.yT
    linarith [(abs_lt.1 k).1]
  have lo2 : T η - ε < T η' := by
    by_contra! c
    have := hm _ ⟨lo1.le, c⟩
    have k := (fst_near n).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have := B'.xT
    linarith [(abs_lt.1 k).1]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

lemma time_cont : ContinuousOn T (Ioi 0) := by
  intro η e0
  rw [Metric.continuousWithinAt_iff]
  intro ε ε0
  obtain ⟨δ, d0, hd⟩ := time_near h H A e0 ε0
  exact ⟨δ, d0, fun {η'} e0' hη => hd η' e0' hη⟩

/-- Step 2. `π` is continuous. -/
lemma ret_cont : ContinuousOn (ret φ T) (Ioi 0) := by
  intro η e0
  rw [Metric.continuousWithinAt_iff]
  intro ε ε0
  have TT := (A η e0).T0
  have cy : ContinuousOn (fun t => (φ t (0, η)).2) (Ici 0) :=
    continuous_snd.comp_continuousOn (H.sol _).continuousOn
  obtain ⟨d, d0, hd⟩ := Metric.continuousAt_iff.1 (cy.continuousAt (Ici_mem_nhds TT)) _ (half_pos ε0)
  obtain ⟨δ, δ0, hδ⟩ := time_near h H A e0 (lt_min d0 one_pos)
  obtain ⟨δ', δ0', near⟩ := H.near (0, η) (T := T η + 1) (by linarith) (half_pos ε0)
  refine ⟨min δ δ', lt_min δ0 δ0', fun {η'} e0' hη => ?_⟩
  have t := hδ η' e0' (hη.trans_le (min_le_left _ _))
  have k1 := hd (x := T η') (t.trans_le (min_le_left _ _))
  have k2 := snd_near (near (0, η') (by rw [dist_axis]; exact hη.trans_le (min_le_right _ _)) (T η')
    ⟨(A η' e0').T0.le, by linarith [(abs_lt.1 (t.trans_le (min_le_right _ _))).2]⟩)
  rw [Real.dist_eq] at k1 ⊢
  simp only [ret]
  rw [abs_lt] at *
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

lemma gn_cont : ContinuousOn (gn φ T) (Ioi 0) :=
  continuousOn_const.mul (((ret_cont h H A).pow 2).sub (continuousOn_id.pow 2))
end Continuity

lemma gn_eq (A : Arcs F φ t₁ T) {η : ℝ} (e0 : 0 < η) :
    en (φ (T η) (0, η)) - en (φ 0 (0, η)) = gn φ T η := (A η e0).gain

/-- `|F(x)| ≤ C x` on `[0, a]`. -/
lemma Friction.linear (h : Friction F a) : ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc 0 a, -F x ≤ C * x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 a)
    (h.smooth.continuous_deriv le_rfl).continuousOn
  have m : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl, h.a0.le⟩
  refine ⟨C, (norm_nonneg _).trans (hC 0 m), fun x hx => ?_⟩
  have := (convex_Icc 0 a).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (h.smooth.differentiable (by simp)) x) hC m hx
  rw [h.zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1] at this
  exact (neg_le_abs _).trans this

/-- Step 2. For small `η` the arc stays in the zone `x < a`. -/
lemma small (h : Friction F a) (A : Arcs F φ t₁ T) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → (φ (t₁ η) (0, η)).1 < a := by
  obtain ⟨C, C0, hC⟩ := h.linear
  refine ⟨a * Real.exp (-(Real.pi * C / 2)), mul_pos h.a0 (Real.exp_pos _), fun η e0 lt => ?_⟩
  by_contra! c
  have B := A η e0
  obtain ⟨z, hz⟩ : ∃ z, z = fun t => φ t (0, η) := ⟨_, rfl⟩
  rw [← hz] at B
  have c : a ≤ (z (t₁ η)).1 := by rw [hz]; exact c
  -- the first time with `x = a`
  obtain ⟨-, -, -, sur⟩ := B.upper
  obtain ⟨s, hs, es⟩ := sur a ⟨h.a0.le, c⟩
  have s0 : 0 < s := hs.1.lt_of_ne fun e => by rw [← e, B.x0] at es; exact h.a0.ne es
  have sT : s < T η := hs.2.trans_lt B.tT
  have xa (t) (ht : t ∈ Icc 0 s) : (z t).1 ∈ Icc 0 a :=
    ⟨B.x_nonneg ⟨ht.1, (ht.2.trans_lt sT).le⟩, by
      have := B.up.monotoneOn ⟨ht.1, ht.2.trans hs.2⟩ hs ht.2
      rwa [es] at this⟩
  have xp (t) (ht : t ∈ Ioo 0 s) : 0 < (z t).1 := B.xpos t ⟨ht.1, ht.2.trans sT⟩
  have ys : 0 ≤ (z s).2 := by
    rcases hs.2.eq_or_lt with e | e
    · have := B.top; rw [← e, es, h.at_a] at this; exact this.ge
    · have := B.above s ⟨s0.le, e⟩; rw [es, h.at_a] at this; exact this.le
  have yp (t) (ht : t ∈ Ico 0 s) : 0 < (z t).2 := ys.trans_lt
    (B.ydown ⟨ht.1, (ht.2.trans sT).le⟩ ⟨s0.le, sT.le⟩ ht.2)
  -- the angle turns with a speed of at least `1`
  have ang (r) (hr : r ∈ Ioo 0 s) : r < Real.pi / 2 := by
    have cz (t) (ht : 0 ≤ t) := (dx B.sol t ht)
    have cw (t) (ht : 0 ≤ t) := (dy B.sol t ht)
    have yr (t) (ht : t ∈ Icc 0 r) := yp t ⟨ht.1, ht.2.trans_lt hr.2⟩
    have ca : ContinuousOn (fun t => Real.arctan ((z t).1 / (z t).2)) (Icc 0 r) :=
      Real.continuous_arctan.comp_continuousOn (((B.cx.mono (Icc_subset_Icc_right
        (hr.2.trans sT).le)).div (B.cy.mono (Icc_subset_Icc_right (hr.2.trans sT).le)))
        fun t ht => (yr t ht).ne')
    have da (t) (ht : t ∈ Ioo 0 r) : HasDerivAt (fun t => Real.arctan ((z t).1 / (z t).2))
        (1 - (z t).2 * F (z t).1 / ((z t).1 ^ 2 + (z t).2 ^ 2)) t := by
      have y0 := yr t (Ioo_subset_Icc_self ht)
      have d1 := (cz t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
      have d2 := (cw t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
      refine ((d1.div d2 y0.ne').arctan).congr_deriv ?_
      have : (z t).1 ^ 2 + (z t).2 ^ 2 ≠ 0 := by positivity
      have : (z t).2 ^ 2 + (z t).1 ^ 2 ≠ 0 := by positivity
      simp only [Pi.div_apply]
      field_simp
      ring
    have := (convex_Icc 0 r).mul_sub_le_image_sub_of_le_deriv (C := 1) ca
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (da t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(da t ht).deriv]
        have ht' : t ∈ Icc 0 s := ⟨ht.1.le, (ht.2.trans hr.2).le⟩
        have k := mul_nonneg (yr t (Ioo_subset_Icc_self ht)).le
          (neg_nonneg.2 (h.nonpos (xa t ht').1 (xa t ht').2))
        have : (z t).2 * F (z t).1 / ((z t).1 ^ 2 + (z t).2 ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith) 0 ⟨le_rfl, hr.1.le⟩ r ⟨hr.1.le, le_rfl⟩ hr.1.le
    simp only [B.x0, zero_div, Real.arctan_zero, sub_zero, one_mul] at this
    exact this.trans_lt (Real.arctan_lt_pi_div_two _)
  have sp : s ≤ Real.pi / 2 := le_of_forall_lt_imp_le_of_dense fun r hr => by
    rcases le_or_gt r 0 with k | k
    · exact k.trans (by positivity)
    · exact (ang r ⟨k, hr⟩).le
  -- in this time the energy grows at most by the factor `e^{πC}`
  have dg (t) (ht : 0 ≤ t) : HasDerivWithinAt (fun t => en (z t) * Real.exp (-(2 * C) * t))
      ((-((z t).1 * F (z t).1) - 2 * C * en (z t)) * Real.exp (-(2 * C) * t)) (Ici 0) t := by
    refine ((dE B.sol t ht).mul
      ((hasDerivWithinAt_id t _).const_mul (-(2 * C))).exp).congr_deriv ?_
    simp only [id]; ring
  have := wanti dg le_rfl (q := s) (fun t ht => by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have x := xa t (Ioo_subset_Icc_self ht)
    have k := mul_le_mul_of_nonneg_left (hC _ x) x.1
    have := mul_nonneg C0 (sq_nonneg (z t).2)
    simp only [en]; nlinarith) ⟨le_rfl, s0.le⟩ ⟨s0.le, le_rfl⟩ s0.le
  simp only [mul_zero, Real.exp_zero, mul_one] at this
  have e1 : en (z 0) = 1 / 2 * η ^ 2 := by simp [en, B.start]
  have e2 : 1 / 2 * a ^ 2 ≤ en (z s) := by
    simp only [en, es]; nlinarith [sq_nonneg (z s).2]
  have e3 : Real.exp (-(Real.pi * C)) ≤ Real.exp (-(2 * C) * s) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left sp C0])
  have e4 : η ^ 2 < a ^ 2 * Real.exp (-(Real.pi * C)) := by
    calc η ^ 2 < (a * Real.exp (-(Real.pi * C / 2))) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have e5 : 1 / 2 * a ^ 2 * Real.exp (-(Real.pi * C)) ≤ en (z s) * Real.exp (-(2 * C) * s) :=
    mul_le_mul e2 e3 (Real.exp_pos _).le ((by positivity : (0:ℝ) ≤ 1 / 2 * a ^ 2).trans e2)
  rw [e1] at this
  linarith

/-- Step 4. A large arc reaches the line `x = b` with `y ≥ η - b²`, and there `x ≥ b` for a while. -/
lemma far (h : Friction F a) {z : ℝ → ℝ × ℝ} {η t₁ T b m : ℝ} (B : Arc F z η t₁ T) (hb : a < b)
    (hm : ∀ x ∈ Icc 0 b, |F x| ≤ m) (large : b ^ 2 + m + 1 < η) :
    b < (z t₁).1 ∧ ∀ s₁ s₂, s₁ ∈ Ioo 0 t₁ → s₂ ∈ Ioo t₁ T → (z s₁).1 = b → (z s₂).1 = b →
      (∀ t ∈ Icc s₁ s₂, b ≤ (z t).1) →
      en (z s₂) - en (z s₁) ≤ -(F b * (η - b ^ 2 - F b)) := by
  have b0 := h.a0.trans hb
  have low (t) (ht : t ∈ Icc 0 t₁) (xb : (z t).1 ≤ b) : η - b ^ 2 ≤ (z t).2 := by
    by_contra! c
    obtain ⟨v, v1, v2⟩ := exists_between (max_lt (by linarith : m + 1 < η - b ^ 2) c)
    have v3 : v < η := by nlinarith [sq_nonneg b]
    obtain ⟨s, hs, es⟩ := intermediate_value_Icc' ht.1
      (B.cy.mono (Icc_subset_Icc_right (ht.2.trans B.tT.le)))
      ⟨((le_max_right _ _).trans_lt v1).le, by rw [B.y0]; exact v3.le⟩
    have es : (z s).2 = v := es
    have sT : s ≤ T := hs.2.trans (ht.2.trans B.tT.le)
    have xs (r) (hr : r ∈ Icc 0 s) : (z r).1 ∈ Icc 0 b := ⟨B.x_nonneg ⟨hr.1, hr.2.trans sT⟩,
      (B.up.monotoneOn ⟨hr.1, (hr.2.trans hs.2).trans ht.2⟩ ht (hr.2.trans hs.2)).trans xb⟩
    have := wmono (fun r hr => (dy B.sol r hr).add ((dx B.sol r hr).const_mul b)) le_rfl (q := s)
      (fun r hr => by
        have x := xs r (Ioo_subset_Icc_self hr)
        have y := B.ydown.antitoneOn ⟨hr.1.le, hr.2.le.trans sT⟩ ⟨hs.1, sT⟩ hr.2.le
        have f := (le_abs_self _).trans (hm _ x)
        simp only [es] at y
        have : m + 1 < v := (le_max_left _ _).trans_lt v1
        have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ (z r).2 - F (z r).1) b0.le
        linarith [x.2]) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    simp only [Pi.add_apply, B.x0, B.y0, es] at this
    have := mul_le_mul_of_nonneg_left (xs s ⟨hs.1, le_rfl⟩).2 b0.le
    nlinarith
  refine ⟨?_, fun s₁ s₂ m1 m2 e1 e2 out => ?_⟩
  · by_contra! c
    have k := low t₁ ⟨B.t0.le, le_rfl⟩ c
    have := (le_abs_self _).trans (hm _ ⟨B.c0.le, c⟩)
    rw [B.top] at k; linarith
  · have k1 := low s₁ ⟨m1.1.le, m1.2.le⟩ e1.le
    have k2 := B.under s₂ ⟨m2.1, m2.2.le⟩
    rw [e2] at k2
    have s12 := (m1.2.trans m2.1).le
    have := wanti (fun r hr => (dE B.sol r hr).sub ((dy B.sol r hr).const_mul (F b))) m1.1.le
      (q := s₂) (fun r hr => by
        have x := out r (Ioo_subset_Icc_self hr)
        have f := h.mono hb.le (hb.le.trans x) x
        have := mul_nonneg (b0.le.trans x) (sub_nonneg.2 f)
        linarith) ⟨le_rfl, s12⟩ ⟨s12, le_rfl⟩ s12
    simp only [Pi.sub_apply] at this
    have := mul_le_mul_of_nonneg_left (by linarith : η - b ^ 2 - F b ≤ (z s₁).2 - (z s₂).2)
      (h.pos b hb).le
    linarith

/-- Step 3. Beyond `c(η) > a` the gain of energy is strictly decreasing. -/
lemma gn_lt (h : Friction F a) (H : Flow F φ) (A : Arcs F φ t₁ T) {η η' : ℝ} (e0 : 0 < η)
    (lt : η < η') (c : a < (φ (t₁ η) (0, η)).1) : gn φ T η' < gn φ T η := by
  have B := A η e0
  have B' := A η' (e0.trans lt)
  obtain ⟨s₁, s₂, m1, m2, e1, e2, -, out, -⟩ := B.cross h.a0 c
  obtain ⟨s₁', s₂', m1', m2', e1', e2', -, out', -⟩ := B'.cross h.a0 (c.trans (c_lt H B B' e0 lt))
  obtain ⟨p1, p2, p3⟩ := parts h H B B' e0 lt m1 m2 e1 e2 m1' m2' e1' e2' out out'
  rw [← gn_eq A e0, ← gn_eq A (e0.trans lt)]
  linarith

/-- Step 4. `Δ(η) → -∞`. -/
lemma gn_tendsto (h : Friction F a) (H : Flow F φ) (A : Arcs F φ t₁ T) :
    Tendsto (gn φ T) atTop atBot := by
  obtain ⟨b, hb⟩ : ∃ b, b = a + 1 := ⟨_, rfl⟩
  have ab : a < b := by linarith
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 b)
    h.smooth.continuous.continuousOn
  have m0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨le_rfl, (h.a0.trans ab).le⟩)
  obtain ⟨η₀, he⟩ : ∃ η₀, η₀ = b ^ 2 + m + 2 := ⟨_, rfl⟩
  have e0 : 0 < η₀ := by rw [he]; positivity
  have B := A η₀ e0
  obtain ⟨c, -⟩ := far h B ab hm (by linarith)
  obtain ⟨s₁, s₂, m1, m2, e1, e2, -, out, -⟩ := B.cross h.a0 (ab.trans c)
  obtain ⟨K, hK⟩ : ∃ K, K = en (φ s₁ (0, η₀)) - en (φ 0 (0, η₀)) +
    (en (φ (T η₀) (0, η₀)) - en (φ s₂ (0, η₀))) := ⟨_, rfl⟩
  have lin : Tendsto (fun η => K + -(F b * (η - b ^ 2 - F b))) atTop atBot := by
    refine tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp ?_)
    refine Tendsto.const_mul_atTop (h.pos b ab) ?_
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine tendsto_atBot_mono' _ ?_ lin
  filter_upwards [eventually_gt_atTop η₀] with η lt
  have B' := A η (e0.trans lt)
  obtain ⟨c', mid⟩ := far h B' ab hm (by linarith)
  obtain ⟨s₁', s₂', m1', m2', e1', e2', in1, out', in2⟩ := B'.cross h.a0 (ab.trans c')
  obtain ⟨r₁, r₂, n1, n2, d1, d2, -, far', -⟩ := B'.cross (h.a0.trans ab) c'
  obtain ⟨p1, -, p3⟩ := parts h H B B' e0 lt m1 m2 e1 e2 m1' m2' e1' e2' out out'
  have mid := mid r₁ r₂ n1 n2 d1 d2 far'
  have o1 : s₁' ≤ r₁ := by
    by_contra! k
    have := in1 r₁ ⟨n1.1.le, k.le⟩; rw [d1] at this; linarith
  have o2 : r₂ ≤ s₂' := by
    by_contra! k
    have := in2 r₂ ⟨k.le, n2.2.le⟩; rw [d2] at this; linarith
  have o3 : r₁ < r₂ := n1.2.trans n2.1
  -- on the parts between `a` and `b` energy is lost
  have loss (t) (ht : t ∈ Icc s₁' s₂') : -((φ t (0, η)).1 * F (φ t (0, η)).1) ≤ 0 := by
    have x := out' t ht
    have := mul_nonneg (h.a0.le.trans x) (h.nonneg x)
    linarith
  have l1 := wanti (dE B'.sol) m1'.1.le (q := r₁)
    (fun t ht => loss t ⟨ht.1.le, (ht.2.trans o3).le.trans o2⟩) ⟨le_rfl, o1⟩ ⟨o1, le_rfl⟩ o1
  have l2 := wanti (dE B'.sol) (B'.t0.trans n2.1).le (p := r₂) (q := s₂')
    (fun t ht => loss t ⟨(o1.trans o3.le).trans ht.1.le, ht.2.le⟩) ⟨le_rfl, o2⟩ ⟨o2, le_rfl⟩ o2
  rw [← gn_eq A (e0.trans lt), hK]
  simp only at l1 l2 mid
  linarith
end
end Arche.Lessons.PlaneFlows.Lienard
