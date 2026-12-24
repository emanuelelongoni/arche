import Arche.Lessons.PlaneFlows.SharedB
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Arche.Lessons.PlaneFlows.Predator
open Set Filter Topology Real
noncomputable section

/-- The field of Lotka and Volterra. -/
def field (a b c d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * (a - b * p.2), p.2 * (d * p.1 - c))

/-- The open quadrant. -/
def Q : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}

/-- The function `H`. -/
def H (a b c d : ℝ) (p : ℝ × ℝ) : ℝ := d * p.1 - c * log p.1 + b * p.2 - a * log p.2

variable {a b c d : ℝ}

lemma isOpen_Q : IsOpen Q :=
  (isOpen_lt continuous_const continuous_fst : IsOpen {p : ℝ × ℝ | 0 < p.1}).inter
    (isOpen_lt continuous_const continuous_snd : IsOpen {p : ℝ × ℝ | 0 < p.2})

lemma smooth : ContDiffOn ℝ 1 (field a b c d) Q := by
  unfold field; exact ContDiff.contDiffOn (by fun_prop)

/-- Step 1. Part (a). -/
lemma step1 {z : ℝ → ℝ × ℝ} {J : Set ℝ} (hz : IsSol (field a b c d) Q z J) (hJ : Convex ℝ J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : H a b c d (z t) = H a b c d (z s) := by
  refine const_of_deriv_zero (g := fun t => H a b c d (z t)) hJ (fun t ht => ?_) hs ht
  obtain ⟨⟨x0, y0⟩, dz⟩ := hz t ht
  have dx := hasDerivWithinAt_fst dz
  have dy := hasDerivWithinAt_snd dz
  refine ((((dx.const_mul d).sub ((dx.log x0.ne').const_mul c)).add (dy.const_mul b)).sub
    ((dy.log y0.ne').const_mul a)).congr_deriv ?_
  simp only [field]
  field_simp
  ring

/-- Step 2, one variable: `k x - c log x` increases strictly to the right of `c / k`. -/
lemma increasing {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    StrictMonoOn (fun x => k * x - c * log x) (Ici (c / k)) := by
  have p : 0 < c / k := div_pos hc hk
  have dd (x) (hx : 0 < x) : HasDerivAt (fun x => k * x - c * log x) (k - c / x) x := by
    refine (((hasDerivAt_id x).const_mul k).sub ((hasDerivAt_log hx.ne').const_mul c)).congr_deriv ?_
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x hx => (dd x (p.trans_le hx)).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(dd x (p.trans hx)).deriv, sub_pos, div_lt_iff₀ (p.trans hx)]
  rwa [div_lt_iff₀' hk] at hx

lemma decreasing {k c : ℝ} (hk : 0 < k) :
    StrictAntiOn (fun x => k * x - c * log x) (Ioc 0 (c / k)) := by
  have dd (x) (hx : 0 < x) : HasDerivAt (fun x => k * x - c * log x) (k - c / x) x := by
    refine (((hasDerivAt_id x).const_mul k).sub ((hasDerivAt_log hx.ne').const_mul c)).congr_deriv ?_
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun x hx => (dd x hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioc] at hx
  rw [(dd x hx.1).deriv, sub_neg, lt_div_iff₀ hx.1]
  have := hx.2; rwa [lt_div_iff₀' hk] at this

lemma least {k c : ℝ} (hk : 0 < k) (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    k * (c / k) - c * log (c / k) ≤ k * x - c * log x ∧
      (k * (c / k) - c * log (c / k) = k * x - c * log x → x = c / k) := by
  have p : 0 < c / k := div_pos hc hk
  rcases lt_trichotomy x (c / k) with h | h | h
  · have := decreasing hk ⟨hx, h.le⟩ ⟨p, le_rfl⟩ h
    simp only at this
    exact ⟨this.le, fun e => absurd e this.ne⟩
  · subst h; simp
  · have := increasing hk hc self_mem_Ici h.le h
    simp only at this
    exact ⟨this.le, fun e => absurd e this.ne⟩

/-- Step 2, one variable: the function is large near `0` and for large `x`. -/
lemma confined {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (C : ℝ) :
    ∃ m M, 0 < m ∧ ∀ x, 0 < x → k * x - c * log x ≤ C → m ≤ x ∧ x ≤ M := by
  refine ⟨exp (-C / c), 2 * (C - c * (1 + log (k / (2 * c)))) / k, exp_pos _, fun x hx h => ⟨?_, ?_⟩⟩
  · rw [← le_log_iff_exp_le hx, div_le_iff₀ hc]
    nlinarith [mul_pos hk hx]
  · have e := log_le_sub_one_of_pos (show 0 < k / (2 * c) * x by positivity)
    rw [log_mul (by positivity) hx.ne'] at e
    have := mul_le_mul_of_nonneg_left e hc.le
    have r : c * (k / (2 * c) * x - 1) = k * x / 2 - c := by field_simp
    rw [r] at this
    rw [le_div_iff₀ hk]
    nlinarith

variable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
include ha hb hc hd

/-- Step 2. `H` has a strict minimum at the equilibrium, which is the only one. -/
lemma minimum : (∀ p ∈ Q, p ≠ (c / d, a / b) → H a b c d (c / d, a / b) < H a b c d p) ∧
    ∀ p ∈ Q, field a b c d p = 0 ↔ p = (c / d, a / b) := by
  constructor
  · rintro ⟨x, y⟩ ⟨x0, y0⟩ ne
    obtain ⟨l1, e1⟩ := least hd hc x0
    obtain ⟨l2, e2⟩ := least hb ha y0
    simp only [H]
    by_contra! h
    exact ne (Prod.ext (e1 (by linarith)) (e2 (by linarith)))
  · rintro ⟨x, y⟩ ⟨x0, y0⟩
    simp only [field, Prod.mk_eq_zero, Prod.mk.injEq, mul_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      have h1 := h1.resolve_left x0.ne'
      have h2 := h2.resolve_left y0.ne'
      exact ⟨by rw [eq_div_iff hd.ne']; linarith, by rw [eq_div_iff hb.ne']; linarith⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨Or.inr (by field_simp; ring), Or.inr (by field_simp; ring)⟩

/-- Step 2. The level sets lie in compact boxes in the quadrant. -/
lemma box (h : ℝ) : ∃ m M : ℝ, 0 < m ∧ ∀ p ∈ Q, H a b c d p = h → p ∈ Icc m M ×ˢ Icc m M := by
  obtain ⟨m1, M1, p1, h1⟩ := confined hd hc (h - (b * (a / b) - a * log (a / b)))
  obtain ⟨m2, M2, p2, h2⟩ := confined hb ha (h - (d * (c / d) - c * log (c / d)))
  refine ⟨min m1 m2, max M1 M2, lt_min p1 p2, ?_⟩
  rintro ⟨x, y⟩ ⟨x0, y0⟩ e
  simp only [H] at e
  have a1 := h1 x x0 (by linarith [(least hb ha y0).1])
  have a2 := h2 y y0 (by linarith [(least hd hc x0).1])
  exact ⟨⟨(min_le_left _ _).trans a1.1, a1.2.trans (le_max_left _ _)⟩,
    ⟨(min_le_right _ _).trans a2.1, a2.2.trans (le_max_right _ _)⟩⟩

/-- Step 2. Every solution in the quadrant exists for all real times. -/
lemma global {w : ℝ × ℝ} (hw : w ∈ Q) :
    ∃ z, IsSol (field a b c d) Q z univ ∧ z 0 = w := by
  obtain ⟨m, M, m0, h⟩ := box ha hb hc hd (H a b c d w)
  obtain ⟨z, hz, z0, -⟩ := exists_global isOpen_Q (smooth (a := a) (b := b) (c := c) (d := d))
    (isCompact_Icc.prod isCompact_Icc) (K := Icc m M ×ˢ Icc m M)
    (fun p hp => ⟨m0.trans_le hp.1.1, m0.trans_le hp.2.1⟩) (h w hw rfl)
    (fun T hT x hx x0 t ht => h _ (hx t ht).1 (by
      rw [← x0]; exact step1 hx (convex_Icc _ _) ⟨le_rfl, hT⟩ ht))
    (fun T hT x hx x0 t ht => h _ (hx t ht).1 (by
      rw [← x0]; exact step1 hx (convex_Icc _ _) ⟨by linarith, le_rfl⟩ ht))
  exact ⟨z, hz, z0⟩

/-- Step 3. A solution that is not at the equilibrium meets the ray `y = a/b, x > c/d` at
arbitrarily large times. -/
lemma step3 {z : ℝ → ℝ × ℝ} (hz : IsSol (field a b c d) Q z univ) (ne : z 0 ≠ (c / d, a / b)) (t₀ : ℝ) :
    ∃ t > t₀, (z t).2 = a / b ∧ c / d < (z t).1 := by
  obtain ⟨m, M, m0, h⟩ := box ha hb hc hd (H a b c d (z 0))
  have hbox (t) := h _ (hz t trivial).1 (step1 hz convex_univ (mem_univ 0) (mem_univ t))
  have cz : Continuous z := continuousOn_univ.1 hz.continuousOn
  let X := fun t => (z t).1 - c / d
  let Y := fun t => (z t).2 - a / b
  have dX (t) : HasDerivAt X (-(b * (z t).1 * Y t)) t := by
    have := (hasDerivWithinAt_fst (hz t trivial).2).hasDerivAt univ_mem
    refine (this.sub_const _).congr_deriv ?_
    simp only [field, Y]; field_simp; ring
  have dY (t) : HasDerivAt Y (d * (z t).2 * X t) t := by
    have := (hasDerivWithinAt_snd (hz t trivial).2).hasDerivAt univ_mem
    refine (this.sub_const _).congr_deriv ?_
    simp only [field, X]; field_simp
  have pos (t) : 0 < X t ^ 2 + Y t ^ 2 := by
    by_contra! hn
    have h1 : X t = 0 := by nlinarith [sq_nonneg (X t), sq_nonneg (Y t)]
    have h2 : Y t = 0 := by nlinarith [sq_nonneg (X t), sq_nonneg (Y t)]
    have e : z t = (c / d, a / b) := Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
    have f0 := ((minimum ha hb hc hd).2 _ (hz t trivial).1).2 e
    have k : IsSol (field a b c d) Q (fun _ => z t) univ := fun s _ =>
      ⟨(hz t trivial).1, by rw [f0]; exact hasDerivWithinAt_const _ _ _⟩
    exact ne ((hz.eqOn isOpen_Q smooth k isPreconnected_univ (mem_univ t) rfl (mem_univ 0)).trans e)
  obtain ⟨θ, dθ, hθ⟩ := exists_angle dX dY (by fun_prop) (by fun_prop) fun t => (pos t).ne'
  let k := min (d * m) (b * m)
  have k0 : 0 < k := lt_min (mul_pos hd m0) (mul_pos hb m0)
  have speed (t) : k ≤ (X t * (d * (z t).2 * X t) - Y t * -(b * (z t).1 * Y t)) /
      (X t ^ 2 + Y t ^ 2) := by
    rw [le_div_iff₀ (pos t)]
    have h1 : k ≤ d * (z t).2 := (min_le_left _ _).trans (by gcongr; exact (hbox t).2.1)
    have h2 : k ≤ b * (z t).1 := (min_le_right _ _).trans (by gcongr; exact (hbox t).1.1)
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (X t)),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg (Y t))]
  have cθ : Continuous θ := continuous_iff_continuousAt.2 fun t => (dθ t).continuousAt
  have mono : Monotone fun t => θ t - k * t := by
    refine monotone_of_deriv_nonneg (fun t => ((dθ t).sub ((hasDerivAt_id t).const_mul k)).differentiableAt)
      fun t => ?_
    have := ((dθ t).sub ((hasDerivAt_id t).const_mul k)).deriv
    change deriv (θ - fun y => k * id y) t ≥ 0
    rw [this]
    linarith [speed t]
  -- the angle takes a value in `2πℤ` after the time `t₀`
  obtain ⟨n, hn⟩ := exists_nat_gt (θ t₀ / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hn
  let T := t₀ + (n * (2 * π) - θ t₀) / k
  have T0 : t₀ ≤ T := by
    have : 0 ≤ (n * (2 * π) - θ t₀) / k := div_nonneg (by linarith) k0.le
    simp only [T]; linarith
  have far : n * (2 * π) ≤ θ T := by
    have := mono T0
    simp only at this
    have e : k * T = k * t₀ + (n * (2 * π) - θ t₀) := by simp only [T]; field_simp
    linarith
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc T0 cθ.continuousOn ⟨hn.le, far⟩
  refine ⟨t, ht.1.lt_of_ne ?_, ?_, ?_⟩
  · rintro rfl; exact hn.ne e
  · have := (hθ t).2
    rw [e, show (n:ℝ) * (2 * π) = (2 * n : ℕ) * π by push_cast; ring, sin_nat_mul_pi,
      mul_zero] at this
    exact sub_eq_zero.1 this
  · have := (hθ t).1
    rw [e, cos_nat_mul_two_pi, mul_one] at this
    have h := sqrt_pos.2 (pos t)
    rw [← this] at h
    exact sub_pos.1 h

/-- Step 4. Part (b). -/
lemma step4 {z : ℝ → ℝ × ℝ} (hz : IsSol (field a b c d) Q z univ) (ne : z 0 ≠ (c / d, a / b)) :
    ClosedOrbit (field a b c d) Q (range z) := by
  obtain ⟨s, -, s2, s1⟩ := step3 ha hb hc hd hz ne 0
  obtain ⟨t, st, t2, t1⟩ := step3 ha hb hc hd hz ne s
  have e : z s = z t := by
    have := step1 hz convex_univ (mem_univ s) (mem_univ t)
    simp only [H, s2, t2] at this
    exact Prod.ext ((increasing hd hc).injOn s1.le t1.le (by linarith)) (s2.trans t2.symm)
  have f0 : field a b c d (z s) ≠ 0 := fun h => by
    have := ((minimum ha hb hc hd).2 _ (hz s trivial).1).1 h
    rw [this] at s1
    exact lt_irrefl _ s1
  have := hz.closedOrbit isOpen_Q smooth ordConnected_univ (mem_univ s) (mem_univ t) st e f0
  rwa [image_univ] at this

omit ha hc in
/-- Step 5. Part (c). -/
lemma step5 {z : ℝ → ℝ × ℝ} (hz : IsSol (field a b c d) Q z univ) {P : ℝ} (P0 : 0 < P)
    (hP : ∀ t, z (t + P) = z t) :
    1 / P * ∫ t in (0:ℝ)..P, (z t).1 = c / d ∧ 1 / P * ∫ t in (0:ℝ)..P, (z t).2 = a / b := by
  have cz : Continuous z := continuousOn_univ.1 hz.continuousOn
  have e : z P = z 0 := by simpa using hP 0
  have i1 : IntervalIntegrable (fun t => (z t).1) MeasureTheory.volume 0 P :=
    (continuous_fst.comp cz).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => (z t).2) MeasureTheory.volume 0 P :=
    (continuous_snd.comp cz).intervalIntegrable _ _
  have d1 (t) : HasDerivAt (fun t => log (z t).1) (a - b * (z t).2) t := by
    have p := (hz t trivial).1.1
    refine (((hasDerivWithinAt_fst (hz t trivial).2).hasDerivAt univ_mem).log p.ne').congr_deriv ?_
    simp only [field]; field_simp
  have d2 (t) : HasDerivAt (fun t => log (z t).2) (d * (z t).1 - c) t := by
    have p := (hz t trivial).1.2
    refine (((hasDerivWithinAt_snd (hz t trivial).2).hasDerivAt univ_mem).log p.ne').congr_deriv ?_
    simp only [field]; field_simp
  have j1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := P) (fun t _ => d1 t)
    ((intervalIntegrable_const).sub (i2.const_mul b))
  have j2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := P) (fun t _ => d2 t)
    ((i1.const_mul d).sub intervalIntegrable_const)
  rw [e, sub_self, intervalIntegral.integral_sub intervalIntegrable_const (i2.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at j1
  rw [e, sub_self, intervalIntegral.integral_sub (i1.const_mul d) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at j2
  simp only [sub_zero, smul_eq_mul] at j1 j2
  constructor
  · field_simp; linarith
  · field_simp; linarith

/-- ana.plane-flows.predator.proof. Parts (a), (b) and (c). -/
theorem predator :
    (∀ (z : ℝ → ℝ × ℝ) (J : Set ℝ), J.OrdConnected → IsSol (field a b c d) Q z J →
      ∀ s ∈ J, ∀ t ∈ J, H a b c d (z t) = H a b c d (z s)) ∧
    (∀ p, Equilibrium (field a b c d) Q p ↔ p = (c / d, a / b)) ∧
    (∀ w ∈ Q, ∃ z, IsSol (field a b c d) Q z univ ∧ z 0 = w) ∧
    (∀ z, IsSol (field a b c d) Q z univ → z 0 ≠ (c / d, a / b) →
      ClosedOrbit (field a b c d) Q (range z)) ∧
    ∀ z, IsSol (field a b c d) Q z univ → ∀ P, 0 < P → (∀ t, z (t + P) = z t) →
      1 / P * ∫ t in (0:ℝ)..P, (z t).1 = c / d ∧ 1 / P * ∫ t in (0:ℝ)..P, (z t).2 = a / b := by
  refine ⟨fun z J hJ hz s hs t ht => step1 hz hJ.convex hs ht, fun p => ⟨fun h =>
    ((minimum ha hb hc hd).2 p h.1).1 h.2, ?_⟩, fun w hw => global ha hb hc hd hw,
    fun z hz ne => step4 ha hb hc hd hz ne, fun z hz P P0 hP => step5 hb hd hz P0 hP⟩
  rintro rfl
  have m : (c / d, a / b) ∈ Q := ⟨div_pos hc hd, div_pos ha hb⟩
  exact ⟨m, ((minimum ha hb hc hd).2 _ m).2 rfl⟩
end
end Arche.Lessons.PlaneFlows.Predator
