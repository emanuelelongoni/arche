import Arche.Lessons.LinearOde.Sturm

namespace Arche.Lessons.PlaneFlows.Oscillation
open Set Filter Topology Real
open Arche.Lessons.LinearOde.Sturm
open private unique adjacent from Arche.Lessons.LinearOde.Sturm
noncomputable section

/-- `y` solves `y'' + q y = 0` on `[1,∞)`, and `v` is its derivative. -/
def Solves (q y v : ℝ → ℝ) : Prop := ∀ t ∈ Ici (1:ℝ),
  HasDerivWithinAt y (v t) (Ici 1) t ∧ HasDerivWithinAt v (-(q t * y t)) (Ici 1) t

/-- The zeros of `y` in `[1,∞)`. -/
def zeros (y : ℝ → ℝ) : Set ℝ := {t | 1 ≤ t ∧ y t = 0}

variable {q y v : ℝ → ℝ}

lemma Solves.sol (h : Solves q y v) : Sol (Ici 1) 0 q y v := fun t ht =>
  ⟨(h t ht).1, by simpa using (h t ht).2⟩

/-- Step 1. With finitely many zeros the logarithmic derivative lies below minus the integral of
its square. -/
lemma step1 (cq : ContinuousOn q (Ici 1)) (h : Solves q y v)
    (lim : Tendsto (fun T => ∫ t in (1:ℝ)..T, q t) atTop atTop) (fin : (zeros y).Finite) :
    ∃ (t₀ t₁ : ℝ) (w : ℝ → ℝ), t₀ < t₁ ∧ 1 ≤ t₁ ∧ ContinuousOn w (Ioi t₀) ∧
      ∀ t ≥ t₁, w t < -∫ s in t₁..t, w s ^ 2 := by
  obtain ⟨B, hB⟩ := fin.bddAbove
  let c := max B 1
  have cB : B ≤ c := le_max_left ..
  have c1 : 1 ≤ c := le_max_right ..
  have ny (t) (ht : c < t) : y t ≠ 0 := fun e => (cB.trans_lt ht).not_ge (hB ⟨c1.trans ht.le, e⟩)
  let w := fun t => v t / y t
  have dw (t) (ht : c < t) : HasDerivAt w (-q t - w t ^ 2) t := by
    have m : Ici (1:ℝ) ∈ 𝓝 t := Ici_mem_nhds (c1.trans_lt ht)
    have a := h t (c1.trans ht.le)
    convert (a.2.hasDerivAt m).div (a.1.hasDerivAt m) (ny t ht) using 1
    have := ny t ht
    simp only [w]; field_simp
  have cw : ContinuousOn w (Ioi c) := fun t ht => (dw t ht).continuousAt.continuousWithinAt
  let t₀ := c + 1
  have h0 : c < t₀ := by simp [t₀]
  have iq (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : IntervalIntegrable q MeasureTheory.volume a b :=
    (cq.mono (show uIcc a b ⊆ Ici 1 from fun x hx => (le_min ha hb).trans hx.1)).intervalIntegrable
  have iw (a b : ℝ) (ha : c < a) (hb : c < b) :
      IntervalIntegrable (fun s => w s ^ 2) MeasureTheory.volume a b :=
    ((cw.pow 2).mono (show uIcc a b ⊆ Ioi c from fun x hx =>
      (lt_min ha hb).trans_le hx.1)).intervalIntegrable
  have eq (t) (ht : t₀ ≤ t) : w t = w t₀ - (∫ s in t₀..t, q s) - ∫ s in t₀..t, w s ^ 2 := by
    have i1 := iq t₀ t (c1.trans h0.le) (c1.trans (h0.le.trans ht))
    have i2 := iw t₀ t h0 (h0.trans_le ht)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t) (f := w)
      (fun x hx => dw x (h0.trans_le (by rw [uIcc_of_le ht] at hx; exact hx.1))) (i1.neg.sub i2)
    rw [show (∫ s in t₀..t, (-q s - w s ^ 2)) = -(∫ s in t₀..t, q s) - ∫ s in t₀..t, w s ^ 2 by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_sub i1.neg i2] at this
    linarith
  have large : ∀ᶠ t in atTop, w t₀ + (∫ s in (1:ℝ)..t₀, q s) < ∫ s in (1:ℝ)..t, q s :=
    lim.eventually_gt_atTop _
  obtain ⟨T, hT⟩ := eventually_atTop.mp large
  refine ⟨c, max T t₀, w, h0.trans_le (le_max_right ..), c1.trans (h0.le.trans (le_max_right ..)),
    cw, ?_⟩
  intro t ht
  have t0t := (le_max_right T t₀).trans ht
  have a := hT t ((le_max_left ..).trans ht)
  have b := intervalIntegral.integral_add_adjacent_intervals
    (iq 1 t₀ le_rfl (c1.trans h0.le)) (iq t₀ t (c1.trans h0.le) (c1.trans (h0.le.trans t0t)))
  have d := intervalIntegral.integral_add_adjacent_intervals
    (iw t₀ (max T t₀) h0 (h0.trans_le (le_max_right ..)))
    (iw (max T t₀) t (h0.trans_le (le_max_right ..)) (h0.trans_le t0t))
  have e : 0 ≤ ∫ s in t₀..(max T t₀), w s ^ 2 :=
    intervalIntegral.integral_nonneg (le_max_right ..) fun _ _ => sq_nonneg _
  rw [eq t t0t]
  linarith

/-- Step 2. Part (a). -/
lemma step2 (cq : ContinuousOn q (Ici 1)) (h : Solves q y v)
    (lim : Tendsto (fun T => ∫ t in (1:ℝ)..T, q t) atTop atTop) : (zeros y).Infinite := by
  intro fin
  obtain ⟨t₀, t₁, w, h01, -, cw, hw⟩ := step1 cq h lim fin
  let R := fun t => ∫ s in t₁..t, w s ^ 2
  have R0 (t) (ht : t₁ ≤ t) : 0 ≤ R t :=
    intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
  have wR (t) (ht : t₁ ≤ t) : R t ^ 2 < w t ^ 2 := by
    have a : w t < -R t := hw t ht
    nlinarith [R0 t ht]
  have ii (t) (ht : t₁ ≤ t) : IntervalIntegrable (fun s => w s ^ 2) MeasureTheory.volume t₁ t :=
    ((cw.pow 2).mono fun x hx => by
      rw [uIcc_of_le ht] at hx; exact h01.trans_le hx.1).intervalIntegrable
  have dR (t) (ht : t₁ ≤ t) : HasDerivAt R (w t ^ 2) t :=
    intervalIntegral.integral_hasDerivAt_right (ii t ht)
      ((cw.pow 2).stronglyMeasurableAtFilter isOpen_Ioi t (h01.trans_le ht))
      ((cw.pow 2).continuousAt (Ioi_mem_nhds (h01.trans_le ht)))
  have Rpos (t) (ht : t₁ < t) : 0 < R t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (ii t ht.le)
      (fun x hx => (sq_nonneg _).trans_lt (wR x hx.1.le)) ht
  let t₂ := t₁ + 1
  have h12 : t₁ < t₂ := by simp [t₂]
  have dg (t) (ht : t₂ ≤ t) : HasDerivAt (fun t => -(R t)⁻¹ - t) (w t ^ 2 / R t ^ 2 - 1) t := by
    convert ((dR t (h12.le.trans ht)).inv (Rpos t (h12.trans_le ht)).ne').neg.sub
      (hasDerivAt_id t) using 1
    · rfl
    · ring
  have mono : MonotoneOn (fun t => -(R t)⁻¹ - t) (Ici t₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht := interior_subset ht
    rw [(dg t ht).deriv, sub_nonneg, one_le_div (by have := Rpos t (h12.trans_le ht); positivity)]
    exact (wR t (h12.le.trans ht)).le
  have p2 := Rpos t₂ h12
  have big : t₂ ≤ t₂ + (R t₂)⁻¹ := by have := inv_pos.mpr p2; linarith
  have m := mono (self_mem_Ici) big big
  have := inv_pos.mpr (Rpos _ (h12.trans_le big))
  simp only at m
  linarith

/-- The comparison function `√t` of Step 3. -/
lemma sqrtSolves : Solves (fun t => 1 / (4 * t ^ 2)) (fun t => √t) (fun t => 1 / (2 * √t)) := by
  intro t ht
  have t0 : 0 < t := one_pos.trans_le ht
  have s0 := sqrt_pos.mpr t0
  have d := hasDerivAt_sqrt t0.ne'
  refine ⟨d.hasDerivWithinAt, HasDerivAt.hasDerivWithinAt ?_⟩
  convert ((hasDerivAt_const t (1:ℝ)).div (d.const_mul 2) (by positivity)) using 1
  have e := sq_sqrt t0.le
  have : t ^ 2 = √t ^ 4 := by rw [show √t ^ 4 = (√t ^ 2) ^ 2 by ring, e]
  simp only []
  rw [this]; field_simp; ring

/-- Step 3. Part (b). -/
lemma step3 (cq : ContinuousOn q (Ici 1)) (h : Solves q y v) (nz : ∃ t ≥ 1, y t ≠ 0)
    (le : ∀ t ≥ 1, q t ≤ 1 / (4 * t ^ 2)) : (zeros y).Subsingleton := by
  have simple (t) (ht : t ∈ Ici (1:ℝ)) (yt : y t = 0) : v t ≠ 0 := fun vt => by
    obtain ⟨b, hb, ne⟩ := nz
    exact ne (unique ordConnected_Ici continuousOn_const cq h.sol ht yt vt b hb)
  have key (s t : ℝ) (hs : s ∈ zeros y) (ht : t ∈ zeros y) (st : s < t) : False := by
    obtain ⟨a, b, sa, -, adj⟩ := adjacent (J := Ici 1) st (fun x hx => hs.1.trans hx.1)
      h.sol hs.2 ht.2 simple
    have a1 : 1 ≤ a := hs.1.trans sa
    have cQ : ContinuousOn (fun t : ℝ => 1 / (4 * t ^ 2)) (Ici 1) := by
      have c4 : Continuous fun t : ℝ => 4 * t ^ 2 := by fun_prop
      refine (continuousOn_const (c := (1:ℝ))).div c4.continuousOn fun x hx => ?_
      have : (0:ℝ) < x := one_pos.trans_le hx
      positivity
    rcases (sturm ordConnected_Ici cq a1 (a1.trans adj.1.le) adj).2 _ cQ h.sol sqrtSolves.sol le
      with ⟨r, hr, e⟩ | ⟨-, c, e⟩
    · exact (sqrt_pos.mpr (one_pos.trans_le (a1.trans hr.1.le))).ne' e
    · have := e (left_mem_Icc.mpr adj.1.le)
      simp only [adj.2.1, mul_zero] at this
      exact (sqrt_pos.mpr (one_pos.trans_le a1)).ne' this
  intro s hs t ht
  exact le_antisymm (not_lt.mp fun l => key t s ht hs l) (not_lt.mp fun l => key s t hs ht l)

/-- The example that shows that `1/4` is best possible. -/
lemma sharp {c : ℝ} (hc : 1 / 4 < c) :
    ∃ v, Solves (fun t => c / t ^ 2) (fun t => √t * sin (√(c - 1 / 4) * log t)) v ∧
      (zeros fun t => √t * sin (√(c - 1 / 4) * log t)).Infinite := by
  set k := √(c - 1 / 4) with hk
  have k0 : 0 < k := sqrt_pos.mpr (by linarith)
  have k2 : k ^ 2 = c - 1 / 4 := sq_sqrt (by linarith)
  refine ⟨fun t => (sin (k * log t) / 2 + k * cos (k * log t)) / √t, ?_, ?_⟩
  · intro t ht
    have t0 : 0 < t := one_pos.trans_le ht
    have s0 := sqrt_pos.mpr t0
    have d := hasDerivAt_sqrt t0.ne'
    have dl := (hasDerivAt_log t0.ne').const_mul k
    have e := sq_sqrt t0.le
    have ti : t⁻¹ = (√t ^ 2)⁻¹ := by rw [e]
    have t2 : t ^ 2 = √t ^ 4 := by rw [show √t ^ 4 = (√t ^ 2) ^ 2 by ring, e]
    constructor
    · apply HasDerivAt.hasDerivWithinAt
      convert d.mul dl.sin using 1
      rw [ti]; field_simp
    · apply HasDerivAt.hasDerivWithinAt
      convert ((dl.sin.div_const 2).add (dl.cos.const_mul k)).div d s0.ne' using 1
      have hc' : c = k ^ 2 + 1 / 4 := by linarith
      simp only [Pi.add_apply]
      rw [ti, t2, hc']; field_simp; ring
  · refine infinite_of_injective_forall_mem (f := fun n : ℕ => exp (n * π / k)) ?_ ?_
    · intro m n e
      have := exp_injective e
      field_simp at this
      exact_mod_cast this
    · intro n
      refine ⟨one_le_exp (by positivity), ?_⟩
      simp only [log_exp]
      rw [show k * (n * π / k) = n * π by field_simp, sin_nat_mul_pi, mul_zero]

/-- ana.plane-flows.oscillation.proof. The theorems of Wintner and Leighton and of Kneser, and the
equation that shows that the constant `1/4` cannot be improved. -/
theorem oscillation :
    (∀ q y v : ℝ → ℝ, ContinuousOn q (Ici 1) → Solves q y v → (∃ t ≥ 1, y t ≠ 0) →
      (Tendsto (fun T => ∫ t in (1:ℝ)..T, q t) atTop atTop → (zeros y).Infinite) ∧
      ((∀ t ≥ 1, q t ≤ 1 / (4 * t ^ 2)) → (zeros y).Subsingleton)) ∧
    (∀ c : ℝ, 1 / 4 < c →
      ∃ v, Solves (fun t => c / t ^ 2) (fun t => √t * sin (√(c - 1 / 4) * log t)) v ∧
        (zeros fun t => √t * sin (√(c - 1 / 4) * log t)).Infinite) :=
  ⟨fun _ _ _ cq h nz => ⟨step2 cq h, step3 cq h nz⟩, fun _ hc => sharp hc⟩
end
end Arche.Lessons.PlaneFlows.Oscillation
