import Arche.Lessons.HardySpaces.Shared
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Arcs of the circle and the maximal function

The arc `{η : |η - ζ| < s}` is the ball of radius `s` around `ζ` in `Circle`. This file computes
the measure of an arc, writes an open set of the circle as a disjoint union of arcs, and bounds the
maximal function on the circle by the one on the line. It is used by `Carleson.lean`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Arcs
noncomputable section

lemma dist_exp (t c : ℝ) : dist (Circle.exp t) (Circle.exp c) = 2 * |Real.sin ((t - c) / 2)| := by
  have h : (Circle.exp t : ℂ) - Circle.exp c = Circle.exp ((t + c) / 2) * (2 * Real.sin ((t - c) / 2) * I) := by
    have e1 : (Circle.exp t : ℂ) = Circle.exp ((t + c) / 2) * Circle.exp ((t - c) / 2) := by
      rw [← Circle.coe_mul, ← Circle.exp_add]; congr 2; ring
    have e2 : (Circle.exp c : ℂ) = Circle.exp ((t + c) / 2) * Circle.exp (-((t - c) / 2)) := by
      rw [← Circle.coe_mul, ← Circle.exp_add]; congr 2; ring
    rw [e1, e2, ← mul_sub]
    congr 1
    rw [Circle.coe_exp, Circle.coe_exp, exp_mul_I, exp_mul_I, ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ofReal_sin]
    ring
  change dist (Circle.exp t : ℂ) (Circle.exp c) = _
  rw [Complex.dist_eq, h, norm_mul, Circle.norm_coe]
  simp [-ofReal_sin]

lemma back (η : Circle) (a : ℝ) :
    Circle.exp (a + arg ((η : ℂ) * (Circle.exp (-a) : Circle))) = η := by
  have h : Circle.exp (arg ((η : ℂ) * (Circle.exp (-a) : Circle))) = η * Circle.exp (-a) := by
    simpa only [Circle.coe_mul] using Circle.exp_arg (η * Circle.exp (-a))
  rw [Circle.exp_add, h, mul_left_comm, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]

instance : LocallyConnectedSpace Circle :=
  have := (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
    Circle.exp_surjective).locallyPathConnectedSpace
  inferInstance

lemma abs_sin {x : ℝ} (hx : |x| ≤ π) : |Real.sin (x / 2)| = Real.sin (|x| / 2) := by
  rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  · rw [h, neg_div, Real.sin_neg, abs_of_nonpos]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

/-- For `|x| ≤ π` and `0 ≤ l ≤ π`: the chord of `x` is shorter than that of `l` iff `|x| < l`. -/
lemma chord {x l : ℝ} (hx : |x| ≤ π) (h0 : 0 ≤ l) (hl : l ≤ π) :
    2 * |Real.sin (x / 2)| < 2 * Real.sin (l / 2) ↔ |x| < l := by
  have p := abs_nonneg x
  rw [abs_sin hx, mul_lt_mul_iff_right₀ two_pos, Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

/-- Half of the length of the arc of radius `s`. -/
def len (s : ℝ) : ℝ := 2 * Real.arcsin (s / 2)

variable {s : ℝ}

lemma len_sin (h0 : 0 ≤ s) (h2 : s ≤ 2) : 2 * Real.sin (len s / 2) = s := by
  rw [len, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) (by linarith)]; ring

lemma len_le_pi (s : ℝ) : len s ≤ π := by
  have := Real.arcsin_le_pi_div_two (s / 2)
  rw [len]; linarith

lemma le_len (h0 : 0 ≤ s) (h2 : s ≤ 2) : s ≤ len s := by
  have := Real.sin_le (x := len s / 2) (by
    have := Real.arcsin_nonneg.mpr (show 0 ≤ s / 2 by linarith)
    rw [len]; linarith)
  linarith [len_sin h0 h2]

lemma len_le (h0 : 0 ≤ s) (h2 : s ≤ 2) : len s ≤ π * s / 2 := by
  have p := le_len h0 h2
  have := Real.mul_le_sin (x := len s / 2) (by linarith) (by linarith [len_le_pi s])
  have e := len_sin h0 h2
  have pp := Real.pi_pos
  have : 2 / π * (len s / 2) * π ≤ s / 2 * π := by gcongr; linarith
  have : 2 / π * (len s / 2) * π = len s := by field_simp
  linarith

lemma mem_arc {t c : ℝ} (h : |t - c| ≤ π) (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    Circle.exp t ∈ ball (Circle.exp c) s ↔ |t - c| < len s := by
  rw [mem_ball, dist_exp]
  conv_lhs => rw [← len_sin h0 h2]
  exact chord h (h0.trans (le_len h0 h2)) (len_le_pi s)

/-- The integral over the circle, on any interval of length `2π`. -/
lemma lintegral_m {g : Circle → ℝ≥0∞} (a : ℝ) :
    ∫⁻ ζ, g ζ ∂m = ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ t in Ioc a (a + 2 * π), g (Circle.exp t) := by
  rw [← mpCircle.lintegral_comp_emb emb]
  have v := AddCircle.volume_eq_smul_haarAddCircle (T := 2 * π)
  have := AddCircle.lintegral_preimage (2 * π) a fun t => g (AddCircle.homeomorphCircle' t)
  rw [v, lintegral_smul_measure] at this
  change ∫⁻ t in Ioc a (a + 2 * π), g (Circle.exp t) = _ at this
  rw [this, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- The integral over an arc. -/
lemma lintegral_arc {g : Circle → ℝ≥0∞} (c : ℝ) (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    ∫⁻ ζ in ball (Circle.exp c) s, g ζ ∂m =
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ t in ball c (len s), g (Circle.exp t) := by
  rw [← lintegral_indicator isOpen_ball.measurableSet, lintegral_m (c - π),
    ← lintegral_indicator isOpen_ball.measurableSet, ← lintegral_indicator measurableSet_Ioc]
  congr 1
  refine lintegral_congr_ae ?_
  have ne : ∀ᵐ t : ℝ, t ≠ c - π := by simp [ae_iff, measure_singleton]
  filter_upwards [ne] with t ht
  have lp := len_le_pi s
  by_cases h : t ∈ Ioc (c - π) (c - π + 2 * π)
  · rw [indicator_of_mem h]
    have := mem_arc (t := t) (c := c) (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩) h0 h2
    simp only [indicator, this, mem_ball, Real.dist_eq]
  · rw [indicator_of_notMem h, indicator_of_notMem]
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact fun k => h ⟨by linarith, by linarith⟩

lemma arc_meas (ζ : Circle) (h0 : 0 ≤ s) (h2 : s ≤ 2) : m (ball ζ s) = ENNReal.ofReal (len s / π) := by
  obtain ⟨c, rfl⟩ := Circle.exp_surjective ζ
  have := lintegral_arc (g := fun _ => 1) c h0 h2
  simp only [lintegral_one, Measure.restrict_apply_univ, Real.volume_ball] at this
  rw [this, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

lemma arc_le (ζ : Circle) (h0 : 0 ≤ s) : m (ball ζ s) ≤ ENNReal.ofReal (s / 2) := by
  rcases le_or_gt s 2 with h2 | h2
  · rw [arc_meas ζ h0 h2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ Real.pi_pos]
    linarith [len_le h0 h2]
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)

lemma le_arc (ζ : Circle) (h0 : 0 ≤ s) (h2 : s ≤ 2) : ENNReal.ofReal (s / π) ≤ m (ball ζ s) := by
  rw [arc_meas ζ h0 h2]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_len h0 h2) Real.pi_pos.le)

/-! ### Open sets -/

/-- A nonempty open connected set of the circle, not the whole circle, is an arc. -/
lemma arc_of_connected {I : Set Circle} (o : IsOpen I) (c : IsPreconnected I) (ne : I.Nonempty)
    (nu : I ≠ univ) : ∃ ζ : Circle, ∃ h : ℝ, 0 < h ∧ h ≤ 2 ∧ I = ball ζ h := by
  obtain ⟨u, hu⟩ := (ne_univ_iff_exists_notMem I).mp nu
  obtain ⟨v, rfl⟩ := Circle.exp_surjective u
  -- the parameter `t` in `(-π, π)` for the point `exp (v + π + t)`
  let e : ℝ → Circle := fun t => Circle.exp (v + π + t)
  have ce : Continuous e := by fun_prop
  let φ : Circle → ℝ := fun η => arg (η * Circle.exp (-(v + π)))
  have eφ (η : Circle) : e (φ η) = η := back η (v + π)
  have ends (η : Circle) (h : η ∈ I) : φ η ∈ Ioo (-π) π := by
    refine ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) fun k => hu ?_⟩
    have := eφ η
    rw [k] at this
    simp only [e] at this
    rw [show v + π + π = v + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one] at this
    rwa [this]
  have φe (t : ℝ) (h : t ∈ Ioo (-π) π) : φ (e t) = t := by
    have : e t * Circle.exp (-(v + π)) = Circle.exp t := by
      simp only [e]; rw [← Circle.exp_add]; congr 1; ring
    simp only [φ]
    rw [← Circle.coe_mul, this]
    exact Circle.arg_exp h.1 h.2.le
  have cφ : ContinuousOn φ I := by
    intro η h
    have s : (η * Circle.exp (-(v + π)) : ℂ) ∈ slitPlane :=
      mem_slitPlane_iff_arg.mpr ⟨(ends η h).2.ne, by simp⟩
    exact ((continuousAt_arg s).comp (f := fun η : Circle => (η * Circle.exp (-(v + π)) : ℂ))
      (by fun_prop)).continuousWithinAt
  let J := φ '' I
  have J_eq : J = Ioo (-π) π ∩ e ⁻¹' I := by
    ext t; constructor
    · rintro ⟨η, h, rfl⟩; exact ⟨ends η h, by simpa [eφ η] using h⟩
    · rintro ⟨h, k⟩; exact ⟨e t, k, φe t h⟩
  have oJ : IsOpen J := by rw [J_eq]; exact isOpen_Ioo.inter (o.preimage ce)
  have cJ : IsPreconnected J := c.image φ cφ
  have nJ : J.Nonempty := ne.image φ
  have lb : BddBelow J := ⟨-π, fun t h => (J_eq ▸ h).1.1.le⟩
  have ub : BddAbove J := ⟨π, fun t h => (J_eq ▸ h).1.2.le⟩
  set a := sInf J
  set b := sSup J
  have Jab : J = Ioo a b := by
    refine Subset.antisymm (fun t h => ⟨?_, ?_⟩) (IsConnected.Ioo_csInf_csSup_subset ⟨nJ, cJ⟩ lb ub)
    · refine lt_of_le_of_ne (csInf_le lb h) fun k => ?_
      have near : ∀ᶠ x in 𝓝[<] t, x ∈ J := mem_nhdsWithin_of_mem_nhds (oJ.mem_nhds h)
      obtain ⟨x, hx, hxt⟩ := (near.and self_mem_nhdsWithin).exists
      exact absurd (csInf_le lb hx) (by simpa [← k] using hxt)
    · refine lt_of_le_of_ne (le_csSup ub h) fun k => ?_
      have near : ∀ᶠ x in 𝓝[>] t, x ∈ J := mem_nhdsWithin_of_mem_nhds (oJ.mem_nhds h)
      obtain ⟨x, hx, hxt⟩ := (near.and self_mem_nhdsWithin).exists
      exact absurd (le_csSup ub hx) (by simpa [k] using hxt)
  obtain ⟨t₀, ht₀⟩ := nJ
  have ab : a < b := by rw [Jab] at ht₀; exact ht₀.1.trans ht₀.2
  have a1 : -π ≤ a := le_csInf ⟨t₀, ht₀⟩ fun t h => (J_eq ▸ h).1.1.le
  have b1 : b ≤ π := csSup_le ⟨t₀, ht₀⟩ fun t h => (J_eq ▸ h).1.2.le
  have pp := Real.pi_pos
  refine ⟨e ((a + b) / 2), 2 * Real.sin ((b - a) / 2 / 2), ?_, by linarith [Real.sin_le_one ((b - a) / 2 / 2)], ?_⟩
  · have := Real.sin_pos_of_pos_of_lt_pi (x := (b - a) / 2 / 2) (by linarith) (by linarith)
    linarith
  ext η
  rw [mem_ball]
  constructor
  · intro h
    have : φ η ∈ Ioo a b := Jab ▸ mem_image_of_mem φ h
    rw [← eφ η, dist_exp, chord _ (by linarith) (by linarith)]
    · rw [abs_lt]; constructor <;> linarith [this.1, this.2]
    · rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · intro h
    -- `η = e (c + x)` with `x` in `(-π, π]`
    let x := arg (η * Circle.exp (-(v + π + (a + b) / 2)))
    have hx : e ((a + b) / 2 + x) = η := by
      simp only [e]
      rw [← add_assoc]
      exact back η (v + π + (a + b) / 2)
    rw [← hx, dist_exp, show v + π + ((a + b) / 2 + x) - (v + π + (a + b) / 2) = x by ring,
      chord (abs_arg_le_pi _) (by linarith) (by linarith), abs_lt] at h
    have : (a + b) / 2 + x ∈ J := by rw [Jab]; constructor <;> linarith [h.1, h.2]
    rw [J_eq] at this
    exact hx ▸ this.2

/-- A closed arc of radius at most `2` is connected. -/
lemma closed_arc (ξ : Circle) (h0 : 0 ≤ s) (h2 : s ≤ 2) : IsPreconnected (closedBall ξ s) := by
  obtain ⟨c, rfl⟩ := Circle.exp_surjective ξ
  have : closedBall (Circle.exp c) s = Circle.exp '' Icc (c - len s) (c + len s) := by
    ext η; constructor
    · intro h
      let x := arg (η * Circle.exp (-c))
      have hx : Circle.exp (c + x) = η := back η c
      refine ⟨c + x, ?_, hx⟩
      have : |x| ≤ len s := by
        by_contra k
        push Not at k
        have := (chord (x := len s) (l := |x|) (by
          rw [abs_of_nonneg (h0.trans (le_len h0 h2))]; exact len_le_pi s) (abs_nonneg _)
          (abs_arg_le_pi _)).mpr (by rwa [abs_of_nonneg (h0.trans (le_len h0 h2))])
        have e1 : 2 * |Real.sin (len s / 2)| = s := by
          rw [abs_of_nonneg, len_sin h0 h2]; linarith [len_sin h0 h2]
        have e2 : 2 * Real.sin (|x| / 2) = 2 * |Real.sin (x / 2)| := by
          rw [abs_sin (abs_arg_le_pi _)]
        rw [mem_closedBall, ← hx, dist_exp, add_sub_cancel_left] at h
        linarith
      rw [abs_le] at this
      constructor <;> linarith [this.1, this.2]
    · rintro ⟨t, h, rfl⟩
      rw [mem_closedBall, dist_exp]
      by_contra k
      push Not at k
      have at' : |t - c| ≤ len s := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      have l0 := h0.trans (le_len h0 h2)
      rw [abs_sin (at'.trans (len_le_pi s))] at k
      have mo : Real.sin (|t - c| / 2) ≤ Real.sin (len s / 2) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [abs_nonneg (t - c), Real.pi_pos], by linarith [len_le_pi s]⟩
          ⟨by linarith [Real.pi_pos], by linarith [len_le_pi s]⟩ (by linarith)
      linarith [len_sin h0 h2]
  rw [this]
  exact isPreconnected_Icc.image _ (by fun_prop)

/-- If the closed arc of radius `δ ≤ 1` lies in an arc of radius `h`, then `δ ≤ h`. -/
lemma radius_le {ξ ζ : Circle} {δ h : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (sub : closedBall ξ δ ⊆ ball ζ h) : δ ≤ h := by
  -- one of the two end points of the closed arc has at least the distance `δ` from `ζ`
  obtain ⟨c, rfl⟩ := Circle.exp_surjective ξ
  obtain ⟨y, hy⟩ := Circle.exp_surjective (ζ * Circle.exp (-c))
  have key : ∃ l : ℝ, 2 * |Real.sin (l / 2)| = δ ∧ δ ≤ dist (Circle.exp (c + l)) ζ := by
    have hζ : ζ = Circle.exp (c + y) := by
      rw [Circle.exp_add, hy, mul_comm, mul_assoc, ← Circle.exp_add]; simp
    let l := len δ
    have sl := len_sin h0 (by linarith)
    have dl : 2 * |Real.sin (l / 2)| = δ := by rw [abs_of_nonneg, sl]; linarith
    -- `4 sin l/2 cos y/2 ...`: the larger of the two chords
    have cl : √3 / 2 ≤ Real.cos (l / 2) := by
      have := Real.sin_sq_add_cos_sq (l / 2)
      have c0 : 0 ≤ Real.cos (l / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [h0.trans (le_len h0 (by linarith)), Real.pi_pos]) (by linarith [len_le_pi δ])
      apply le_of_sq_le_sq _ c0
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    by_contra no
    push Not at no
    have a := no l dl
    have b := no (-l) (by rw [neg_div, Real.sin_neg, abs_neg, dl])
    rw [hζ, dist_exp] at a b
    rw [show (c + l - (c + y)) / 2 = l / 2 - y / 2 by ring, Real.sin_sub] at a
    rw [show (c + -l - (c + y)) / 2 = -(l / 2 + y / 2) by ring, Real.sin_neg, abs_neg, Real.sin_add] at b
    set S := Real.sin (l / 2)
    set K := Real.cos (l / 2)
    have t := Real.sin_sq_add_cos_sq (y / 2)
    have t' := Real.sin_sq_add_cos_sq (l / 2)
    have a2 : (S * Real.cos (y / 2) - K * Real.sin (y / 2)) ^ 2 < S ^ 2 := by
      apply sq_lt_sq'  <;> linarith [abs_lt.mp (show |S * Real.cos (y / 2) - K * Real.sin (y / 2)| < S by linarith)]
    have b2 : (S * Real.cos (y / 2) + K * Real.sin (y / 2)) ^ 2 < S ^ 2 := by
      apply sq_lt_sq'  <;> linarith [abs_lt.mp (show |S * Real.cos (y / 2) + K * Real.sin (y / 2)| < S by linarith)]
    have k1 : S ^ 2 ≤ K ^ 2 := by
      have : S ≤ 1 / 2 := by linarith
      have : 0 ≤ S := by linarith
      nlinarith
    have : (S * Real.cos (y / 2)) ^ 2 + (K * Real.sin (y / 2)) ^ 2 < S ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right k1 (sq_nonneg (Real.sin (y / 2)))]
  obtain ⟨l, h1, h2⟩ := key
  exact h2.trans (mem_ball.mp (sub (by rw [mem_closedBall, dist_exp, add_sub_cancel_left, h1]))).le

/-- An open set of the circle, not the whole circle, is a disjoint union of countably many arcs,
and each connected subset lies in one of them. -/
lemma arcs {E : Set Circle} (o : IsOpen E) (nu : E ≠ univ) :
    ∃ (T : Set (Set Circle)) (ζ : Set Circle → Circle) (h : Set Circle → ℝ), T.Countable ∧
      (∀ I ∈ T, 0 < h I ∧ h I ≤ 2 ∧ I = ball (ζ I) (h I)) ∧ T.PairwiseDisjoint id ∧ ⋃₀ T = E ∧
      ∀ A ⊆ E, A.Nonempty → IsPreconnected A → ∃ I ∈ T, A ⊆ I := by
  let T : Set (Set Circle) := (fun ξ => connectedComponentIn E ξ) '' E
  have ne : ∀ I ∈ T, I.Nonempty := by
    rintro _ ⟨ξ, h, rfl⟩; exact ⟨ξ, mem_connectedComponentIn h⟩
  have op : ∀ I ∈ T, IsOpen I := by
    rintro _ ⟨ξ, h, rfl⟩; exact o.connectedComponentIn
  have ar : ∀ I : Set Circle, ∃ (ζ : Circle) (h : ℝ), I ∈ T → 0 < h ∧ h ≤ 2 ∧ I = ball ζ h := by
    intro I
    by_cases hI : I ∈ T
    · have c : IsPreconnected I := by
        obtain ⟨ξ, h, rfl⟩ := hI; exact isPreconnected_connectedComponentIn
      have s : I ⊆ E := by obtain ⟨ξ, h, rfl⟩ := hI; exact connectedComponentIn_subset E ξ
      obtain ⟨ζ, h, k⟩ := arc_of_connected (op I hI) c (ne I hI) fun e =>
        nu (univ_subset_iff.mp (e ▸ s))
      exact ⟨ζ, h, fun _ => k⟩
    · exact ⟨1, 0, fun h => absurd h hI⟩
  choose ζ h k using ar
  have dis : T.PairwiseDisjoint id := by
    rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩ n
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra x
    obtain ⟨y, y1, y2⟩ := ne_empty_iff_nonempty.mp x
    exact n ((connectedComponentIn_eq y1).trans (connectedComponentIn_eq y2).symm)
  refine ⟨T, ζ, h, dis.countable_of_isOpen op ne, k, dis, ?_, fun A s n c => ?_⟩
  · refine Subset.antisymm (sUnion_subset ?_) fun ξ h => ⟨_, mem_image_of_mem _ h, mem_connectedComponentIn h⟩
    rintro _ ⟨ξ, h, rfl⟩; exact connectedComponentIn_subset E ξ
  · obtain ⟨ξ, hξ⟩ := n
    exact ⟨_, mem_image_of_mem _ (s hξ), c.subset_connectedComponentIn hξ s⟩

end
end Arche.Lessons.HardySpaces.Arcs
