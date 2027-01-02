import Arche.Lessons.Physics.Scaling
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.FilmWithoutAClock

open Filter Topology Arche.Lessons.Physics.Scaling

/-!
Certificates for the drills of
`library/drills/dev.phys.observers.scale-free.film-without-a-clock.yaml`.

Functions of the time are functions on `ℝ` of which only the values at `t > 0` are used, and lists
`d 1, d 2, …` are functions on `ℕ` of which only the values at `n ≥ 1` are used. `total d n` is
`d 1 + ⋯ + d n`.
-/

/-- Drill `dev.phys.observers.scale-free.film-without-a-clock/join-three`. Let `d n` be the feet
passed in the `n`-th second, to each other as `1, 3, 5, 7, …`, with `5` in the first second. Then the
second and the third second have `15` and `25`, the first three seconds together `45`, the next three
`135`, which is three times `45`, and the tenth second `95`. After `n` seconds the body has passed
`5 n²` feet, after six seconds `180`. -/
theorem join_three (d : ℕ → ℝ) (h1 : d 1 = 5) (h : ∀ n : ℕ, 1 ≤ n → d n = d 1 * (2 * n - 1)) :
    (d 1 + d 2 + d 3 = 45 ∧ d 4 + d 5 + d 6 = 135 ∧ d 10 = 95) ∧
    (d 2 = 15 ∧ d 3 = 25) ∧ (∀ n : ℕ, total d n = 5 * (n : ℝ) ^ 2) ∧
    (total d 3 = 45 ∧ total d 6 = 180 ∧ (180 - 45 : ℝ) = 135 ∧ (135 : ℝ) = 3 * 45) ∧
    d 10 = total d 10 - total d 9 ∧ (5 * (100 - 81) : ℝ) = 95 := by
  have ht (n : ℕ) : total d n = 5 * (n : ℝ) ^ 2 := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total_succ, ih, h (n + 1) (by omega), h1]; push_cast; ring
  have e (n : ℕ) (hn : 1 ≤ n) : d n = 5 * (2 * n - 1) := by rw [h n hn, h1]
  rw [ht, ht, ht, ht, e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num), e 5 (by norm_num),
    e 6 (by norm_num), e 10 (by norm_num), h1]
  refine ⟨by norm_num, by norm_num, ht, by norm_num, by norm_num, by norm_num⟩

/-- For each whole number `n ≥ 1` the ratio `s(nt) / s(t)` is the same for all `t > 0`. -/
def NoTime (s : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ t t' : ℝ, 0 < t → 0 < t' → s (n * t) / s t = s (n * t') / s t'

/-- For a constant times `t^p` the ratio is `n^p`. -/
lemma ratio_power {c p n t : ℝ} (hc : c ≠ 0) (hn : 0 < n) (ht : 0 < t) :
    c * (n * t) ^ p / (c * t ^ p) = n ^ p := by
  have : 0 < t ^ p := by positivity
  rw [Real.mul_rpow hn.le ht.le]; field_simp

/-- The last motion of the drill `which-have-no-time`: `t²` for `t ≤ 1` and `2t - 1` afterwards. -/
noncomputable def bend (t : ℝ) : ℝ := if t ≤ 1 then t ^ 2 else 2 * t - 1

/-- Drill `dev.phys.observers.scale-free.film-without-a-clock/which-have-no-time`. The ratio
`s(nt)/s(t)` does not depend on `t`, for each `n ≥ 1`, for `3t²`, `√t` and `5`; for `t² + t`, `2^t` and
the motion that is `t²` until `1` and `2t - 1` afterwards this is false. For a constant times `t^p` the
ratio is `n^p`. For `t² + t` and `n = 2` it is `(4t + 2)/(t + 1)`, so `3` for `t = 1` and `10/3` for
`t = 2`; for `2^t` it is `2^t`; for the last motion it is `4` if `t ≤ 1/2`, and `3` if `t = 1`. -/
theorem which_have_no_time :
    (NoTime (fun t => 3 * t ^ 2) ∧ NoTime (fun t => √t) ∧ ¬NoTime (fun t => t ^ 2 + t) ∧
      ¬NoTime (fun t => 2 ^ t) ∧ NoTime (fun _ => 5) ∧ ¬NoTime bend) ∧
    (∀ c p : ℝ, c ≠ 0 → (∀ n t : ℝ, 0 < n → 0 < t → c * (n * t) ^ p / (c * t ^ p) = n ^ p) ∧
      NoTime fun t => c * t ^ p) ∧
    ((∀ t : ℝ, 0 < t → ((2 * t) ^ 2 + 2 * t) / (t ^ 2 + t) = (4 * t + 2) / (t + 1)) ∧
      ((4 * 1 + 2) / (1 + 1) : ℝ) = 3 ∧ ((4 * 2 + 2) / (2 + 1) : ℝ) = 10 / 3) ∧
    (∀ t : ℝ, (2 : ℝ) ^ (2 * t) / 2 ^ t = 2 ^ t) ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 / 2 → bend (2 * t) / bend t = 4) ∧ bend (2 * 1) / bend 1 = 3 := by
  have pw (c p : ℝ) (hc : c ≠ 0) : NoTime fun t => c * t ^ p := by
    intro n hn t t' ht ht'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact (ratio_power hc hn0 ht).trans (ratio_power hc hn0 ht').symm
  have e2 (t : ℝ) (ht : 0 < t) :
      ((2 * t) ^ 2 + 2 * t) / (t ^ 2 + t) = (4 * t + 2) / (t + 1) := by
    field_simp; ring
  have e3 (t : ℝ) : (2 : ℝ) ^ (2 * t) / 2 ^ t = 2 ^ t := by
    rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
  have e5 (t : ℝ) (ht : 0 < t) (h : t ≤ 1 / 2) : bend (2 * t) / bend t = 4 := by
    rw [bend, bend, ite_eq_left (by linarith), ite_eq_left (by linarith)]; field_simp; norm_num
  have e6 : bend (2 * 1) / bend 1 = 3 := by norm_num [bend]
  refine ⟨⟨?_, ?_, fun h => ?_, fun h => ?_, ?_, fun h => ?_⟩,
    fun c p hc => ⟨fun n t hn ht => ratio_power hc hn ht, pw c p hc⟩,
    ⟨e2, by norm_num, by norm_num⟩, e3, e5, e6⟩
  · simpa using pw 3 2 (by norm_num)
  · simpa [Real.sqrt_eq_rpow] using pw 1 (1 / 2) one_ne_zero
  · have := h 2 (by norm_num) 1 2 one_pos two_pos
    norm_num at this
  · have h2 := h 2 (by norm_num) 1 2 one_pos two_pos
    simp only [Nat.cast_ofNat] at h2
    rw [e3, e3] at h2
    norm_num at h2
  · simpa using pw 5 0 (by norm_num)
  · have h2 := h 2 (by norm_num) (1 / 2) 1 (by norm_num) one_pos
    simp only [Nat.cast_ofNat] at h2
    rw [e5 _ (by norm_num) le_rfl, e6] at h2
    norm_num at h2

/-- Drill `dev.phys.observers.scale-free.film-without-a-clock/tie-a-thread`. The way of a fall is
`c t²`. Nuts at the heights `h 1, …, h 4` arrive at the times `i, 2i, 3i, 4i`. If `h 1 = 5`, the other
heights are `20`, `45`, `80`. Conversely nuts at the heights `5, 20, 45, 80` arrive at `i, 2i, 3i, 4i`
for some `i > 0`, and at no other times. The ways after one to four intervals are to each other as
`1, 4, 9, 16`, and the gaps `5, 15, 25, 35` as `1, 3, 5, 7`. -/
theorem tie_a_thread (c : ℝ) (hc : 0 < c) :
    (∀ (h : ℕ → ℝ) (i : ℝ), 0 < i → (∀ k : ℕ, 1 ≤ k → k ≤ 4 → h k = c * (k * i) ^ 2) → h 1 = 5 →
      h 2 = 20 ∧ h 3 = 45 ∧ h 4 = 80) ∧
    (∃ i : ℝ, 0 < i ∧ ∀ t : ℝ, 0 < t → (c * t ^ 2 = 5 ↔ t = i) ∧ (c * t ^ 2 = 20 ↔ t = 2 * i) ∧
      (c * t ^ 2 = 45 ↔ t = 3 * i) ∧ (c * t ^ 2 = 80 ↔ t = 4 * i)) ∧
    (∀ i : ℝ, c * (2 * i) ^ 2 = 4 * (c * i ^ 2) ∧ c * (3 * i) ^ 2 = 9 * (c * i ^ 2) ∧
      c * (4 * i) ^ 2 = 16 * (c * i ^ 2)) ∧
    ((20 - 5 : ℝ) = 3 * 5 ∧ (45 - 20 : ℝ) = 5 * 5 ∧ (80 - 45 : ℝ) = 7 * 5) := by
  refine ⟨fun h i _ hk h1 => ?_, ⟨√(5 / c), by positivity, fun t ht => ?_⟩,
    fun i => ⟨by ring, by ring, by ring⟩, by norm_num⟩
  · have k1 := hk 1 (by norm_num) (by norm_num)
    rw [hk 2 (by norm_num) (by norm_num), hk 3 (by norm_num) (by norm_num),
      hk 4 (by norm_num) (by norm_num)]
    rw [h1] at k1
    push_cast at *
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have hi : 0 < √(5 / c) := by positivity
    have hs : c * √(5 / c) ^ 2 = 5 := by rw [Real.sq_sqrt (by positivity)]; field_simp
    generalize √(5 / c) = i at hi hs
    have key (k : ℝ) (hk : 0 < k) : c * t ^ 2 = 5 * k ^ 2 ↔ t = k * i := by
      rw [← hs, show c * i ^ 2 * k ^ 2 = c * (k * i) ^ 2 by ring, mul_right_inj' hc.ne',
        pow_left_inj₀ ht.le (by positivity) two_ne_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using key 1 one_pos
    · rw [← key 2 (by norm_num)]; norm_num
    · rw [← key 3 (by norm_num)]; norm_num
    · rw [← key 4 (by norm_num)]; norm_num

/-- The ratio `s(2t) / s(t)` changes with `t`. -/
def RatioChanges (s : ℝ → ℝ) : Prop :=
  ∃ t t' : ℝ, 0 < t ∧ 0 < t' ∧ s (2 * t) / s t ≠ s (2 * t') / s t'

/-- The motion `ct²` until the time `τ`, and then on with the speed `2cτ` reached at `τ`. -/
noncomputable def coast (c τ t : ℝ) : ℝ := if t ≤ τ then c * t ^ 2 else c * τ ^ 2 + 2 * c * τ * (t - τ)

/-- The motion `V (t - τ (1 - e^(-t/τ)))`. -/
noncomputable def air (V τ t : ℝ) : ℝ := V * (t - τ * (1 - Real.exp (-t / τ)))

/-- A ratio with different limits at the beginning and much later changes. -/
lemma changes_of_limits {s : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (h0 : Tendsto (fun t => s (2 * t) / s t) (𝓝[>] 0) (𝓝 a))
    (h1 : Tendsto (fun t => s (2 * t) / s t) atTop (𝓝 b)) : RatioChanges s := by
  by_contra h
  have hc (t : ℝ) (ht : 0 < t) : s (2 * 1) / s 1 = s (2 * t) / s t := by
    by_contra hne
    exact h ⟨1, t, one_pos, ht, hne⟩
  have e0 : a = s (2 * 1) / s 1 := tendsto_nhds_unique h0
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => hc t ht))
  have e1 : b = s (2 * 1) / s 1 := tendsto_nhds_unique h1
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun t ht => hc t ht))
  exact hab (e0.trans e1.symm)

/-- The function behind `air`, in units with `V = τ = 1`. -/
noncomputable def g (x : ℝ) : ℝ := x - 1 + Real.exp (-x)

lemma air_eq {V τ : ℝ} (hτ : 0 < τ) (t : ℝ) : air V τ t = V * τ * g (t / τ) := by
  rw [air, g, neg_div]; field_simp; ring

lemma hasDerivAt_g (x : ℝ) : HasDerivAt g (1 - Real.exp (-x)) x := by
  have h := ((hasDerivAt_id x).sub_const 1).add (hasDerivAt_neg x).exp
  have e : (1 : ℝ) - Real.exp (-x) = 1 + Real.exp (-x) * -1 := by ring
  rw [e]
  exact h

lemma g_ratio_zero : Tendsto (fun x => g (2 * x) / g x) (𝓝[>] 0) (𝓝 4) := by
  have hd (x : ℝ) : HasDerivAt (fun x => g (2 * x)) ((1 - Real.exp (-(2 * x))) * 2) x := by
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    exact (hasDerivAt_g (2 * x)).comp x h2
  have hc : Continuous g := by unfold g; fun_prop
  have pos (x : ℝ) (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hd)
    (Eventually.of_forall hasDerivAt_g)
    (eventually_mem_nhdsWithin.mono fun x hx => (pos x hx).ne') ?_ ?_ ?_
  · have : Tendsto (fun x => g (2 * x)) (𝓝 0) (𝓝 (g (2 * 0))) :=
      (hc.comp (continuous_const_mul 2)).tendsto 0
    simpa [g] using this.mono_left nhdsWithin_le_nhds
  · simpa [g] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · have h : Tendsto (fun x : ℝ => 2 * (1 + Real.exp (-x))) (𝓝[>] 0) (𝓝 4) := by
      have hc' : Continuous fun x : ℝ => 2 * (1 + Real.exp (-x)) := by fun_prop
      have := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      norm_num at this
      exact this
    refine h.congr' (eventually_mem_nhdsWithin.mono fun x hx => ?_)
    have h1 := (pos x hx).ne'
    have h2 : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [h2]
    field_simp
    ring

lemma g_ratio_top : Tendsto (fun x => g (2 * x) / g x) atTop (𝓝 2) := by
  have hg : Tendsto (fun x => g x / x) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).add ((h2.sub_const 1).mul h1)
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    simp only [g]; field_simp; ring
  have h2 : Tendsto (fun x => g (2 * x) / (2 * x)) atTop (𝓝 1) :=
    hg.comp (tendsto_id.const_mul_atTop two_pos)
  have h3 := (h2.div hg one_ne_zero).const_mul 2
  norm_num at h3
  refine h3.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
  change 2 * (g (2 * x) / (2 * x) / (g x / x)) = g (2 * x) / g x
  field_simp

lemma tendsto_div_zero {τ : ℝ} (hτ : 0 < τ) : Tendsto (fun t => t / τ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => div_pos ht hτ⟩
  have h := ((continuous_id.div_const τ).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using h

lemma tendsto_div_top {τ : ℝ} (hτ : 0 < τ) : Tendsto (fun t => t / τ) atTop atTop :=
  tendsto_id.atTop_div_const hτ

/-- Drill `dev.phys.observers.scale-free.film-without-a-clock/which-hide-a-time`, for all positive
constants. The ratio `s(2t)/s(t)` is `2` for all `t > 0` for `ut` and `4` for `ct²`; it changes with
`t` for the three other motions. For `ut + ct²` it tends to `2` at the beginning and to `4` much
later, and it is a function of `t` divided by the time `u/c`. For `ct²` that goes on with constant
speed from `τ` on it is `4` as long as `2t ≤ τ`, and from `t = τ/2` on it falls strictly. For the last
motion it depends only on `t/τ` and tends to `4` at the beginning and to `2` much later. -/
theorem which_hide_a_time (u c V τ : ℝ) (hu : 0 < u) (hc : 0 < c) (hV : 0 < V) (hτ : 0 < τ) :
    (¬RatioChanges (fun t => u * t) ∧ ¬RatioChanges (fun t => c * t ^ 2) ∧
      RatioChanges (fun t => u * t + c * t ^ 2) ∧ RatioChanges (coast c τ) ∧
      RatioChanges (air V τ)) ∧
    (∀ t : ℝ, 0 < t → u * (2 * t) / (u * t) = 2 ∧ c * (2 * t) ^ 2 / (c * t ^ 2) = 4) ∧
    (Tendsto (fun t => (u * (2 * t) + c * (2 * t) ^ 2) / (u * t + c * t ^ 2)) (𝓝[>] 0) (𝓝 2) ∧
      Tendsto (fun t => (u * (2 * t) + c * (2 * t) ^ 2) / (u * t + c * t ^ 2)) atTop (𝓝 4) ∧
      ∀ t : ℝ, 0 < t → (u * (2 * t) + c * (2 * t) ^ 2) / (u * t + c * t ^ 2) =
        (2 + 4 * (t / (u / c))) / (1 + t / (u / c))) ∧
    ((∀ t : ℝ, 0 < t → 2 * t ≤ τ → coast c τ (2 * t) / coast c τ t = 4) ∧
      StrictAntiOn (fun t => coast c τ (2 * t) / coast c τ t) (Set.Ici (τ / 2))) ∧
    ((∀ t : ℝ, air V τ (2 * t) / air V τ t = g (2 * (t / τ)) / g (t / τ)) ∧
      Tendsto (fun t => air V τ (2 * t) / air V τ t) (𝓝[>] 0) (𝓝 4) ∧
      Tendsto (fun t => air V τ (2 * t) / air V τ t) atTop (𝓝 2)) := by
  have r01 (t : ℝ) (ht : 0 < t) :
      u * (2 * t) / (u * t) = 2 ∧ c * (2 * t) ^ 2 / (c * t ^ 2) = 4 := by
    constructor <;> field_simp
    norm_num
  -- the third motion
  have e2 (t : ℝ) (ht : 0 < t) : (u * (2 * t) + c * (2 * t) ^ 2) / (u * t + c * t ^ 2) =
      (2 + 4 * (t / (u / c))) / (1 + t / (u / c)) := by
    field_simp; ring
  have l20 : Tendsto (fun t => (u * (2 * t) + c * (2 * t) ^ 2) / (u * t + c * t ^ 2)) (𝓝[>] 0)
      (𝓝 2) := by
    have h : ContinuousAt (fun x : ℝ => (2 + 4 * x) / (1 + x)) 0 := by
      fun_prop (disch := norm_num)
    have h' := (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).comp
      (tendsto_div_zero (div_pos hu hc))
    norm_num at h'
    exact h'.congr' (eventually_mem_nhdsWithin.mono fun t ht => (e2 t ht).symm)
  have l21 : Tendsto (fun t => (u * (2 * t) + c * (2 * t) ^ 2) / (u * t + c * t ^ 2)) atTop
      (𝓝 4) := by
    have h : ContinuousAt (fun y : ℝ => (2 * y + 4) / (y + 1)) 0 := by
      fun_prop (disch := norm_num)
    have h' := h.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_div_top (div_pos hu hc)))
    norm_num at h'
    refine h'.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
    simp only [Function.comp_apply]
    field_simp
    ring
  -- the fourth motion
  have e3 (t : ℝ) (ht : 0 < t) (h : 2 * t ≤ τ) : coast c τ (2 * t) / coast c τ t = 4 := by
    rw [coast, coast, ite_eq_left h, ite_eq_left (by linarith)]; field_simp; norm_num
  have mid (t : ℝ) (h : τ / 2 ≤ t) (h' : t ≤ τ) :
      coast c τ (2 * t) / coast c τ t = τ * (4 * t - τ) / t ^ 2 := by
    have ht : 0 < t := by linarith
    rcases h.eq_or_lt with h | h
    · rw [e3 t ht (by linarith), ← h]; field_simp; ring
    · rw [coast, coast, ite_eq_right (by linarith), ite_eq_left h']; field_simp; ring
  have late (t : ℝ) (h : τ ≤ t) :
      coast c τ (2 * t) / coast c τ t = 2 + τ / (2 * t - τ) := by
    have h1 : 0 < 2 * t - τ := by linarith
    rcases h.eq_or_lt with h | h
    · rw [mid t (by linarith) h.ge, ← h]; field_simp; ring
    · rw [coast, coast, ite_eq_right (by linarith), ite_eq_right (by linarith),
        show c * τ ^ 2 + 2 * c * τ * (t - τ) = c * τ * (2 * t - τ) by ring,
        show c * τ ^ 2 + 2 * c * τ * (2 * t - τ) = c * τ * (4 * t - τ) by ring,
        mul_div_mul_left _ _ (by positivity), div_eq_iff h1.ne', add_mul, div_mul_cancel₀ _ h1.ne']
      ring
  have anti : StrictAntiOn (fun t => coast c τ (2 * t) / coast c τ t) (Set.Ici (τ / 2)) := by
    have a1 : StrictAntiOn (fun t => coast c τ (2 * t) / coast c τ t) (Set.Icc (τ / 2) τ) := by
      intro x hx y hy hxy
      have hx0 : 0 < x := by linarith [hx.1]
      have hy0 : 0 < y := by linarith [hy.1]
      simp only
      rw [mid x hx.1 hx.2, mid y hy.1 hy.2, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : 0 < 4 * x * y - τ * (x + y) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hx.1) hy0.le, mul_nonneg (sub_nonneg.2 hy.1) hx0.le,
          mul_pos (sub_pos.2 (hx.1.trans_lt hxy)) hx0]
      have h2 := mul_pos (mul_pos hτ (sub_pos.2 hxy)) h1
      linarith
    have a2 : StrictAntiOn (fun t => coast c τ (2 * t) / coast c τ t) (Set.Ici τ) := by
      intro x hx y hy hxy
      have hx' : τ ≤ x := hx
      simp only
      rw [late x hx, late y hy]
      gcongr
      linarith
    have hU : Set.Ici (τ / 2) = Set.Icc (τ / 2) τ ∪ Set.Ici τ :=
      (Set.Icc_union_Ici_eq_Ici (by linarith)).symm
    rw [hU]
    exact StrictAntiOn.union a1 a2 (isGreatest_Icc (by linarith)) isLeast_Ici
  -- the last motion
  have e4 (t : ℝ) : air V τ (2 * t) / air V τ t = g (2 * (t / τ)) / g (t / τ) := by
    rw [air_eq hτ, air_eq hτ, mul_div_mul_left _ _ (by positivity), mul_div_assoc]
  have l40 : Tendsto (fun t => air V τ (2 * t) / air V τ t) (𝓝[>] 0) (𝓝 4) := by
    simp only [e4]; exact g_ratio_zero.comp (tendsto_div_zero hτ)
  have l41 : Tendsto (fun t => air V τ (2 * t) / air V τ t) atTop (𝓝 2) := by
    simp only [e4]; exact g_ratio_top.comp (tendsto_div_top hτ)
  refine ⟨⟨?_, ?_, changes_of_limits (by norm_num) l20 l21, ?_,
    changes_of_limits (by norm_num) l40 l41⟩, r01, ⟨l20, l21, e2⟩, ⟨e3, anti⟩, ⟨e4, l40, l41⟩⟩
  · rintro ⟨t, t', ht, ht', h⟩
    exact h ((r01 t ht).1.trans (r01 t' ht').1.symm)
  · rintro ⟨t, t', ht, ht', h⟩
    exact h ((r01 t ht).2.trans (r01 t' ht').2.symm)
  · refine ⟨τ, τ / 2, hτ, by positivity, ?_⟩
    exact (anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith)) (by linarith)).ne

end Arche.Drills.Items.FilmWithoutAClock
