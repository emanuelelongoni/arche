import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

set_option autoImplicit false

open Filter Topology Set

namespace Arche.Drills.Items.OneFuture

/-!
Certificates for the drills of
`library/drills/dev.ana.contract.picard.one-future.yaml`.

A film is a function of the time. That it obeys a law on a set of times is said with the derivative
within this set, so at an end of an interval only one side counts.
-/

/-- On the times in `I` the film `x` obeys the law `x' = F(x)`. -/
def Obeys (F : ℝ → ℝ) (I : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt x (F (x t)) I t

/-- The speeds are in proportion to the distances, with the number `L`. -/
def Tame (L : ℝ) (F : ℝ → ℝ) : Prop := ∀ p q, |F p - F q| ≤ L * |p - q|

/-! ### Tools -/

theorem Tame.lipschitz {L : ℝ} {F : ℝ → ℝ} (h : Tame L F) : LipschitzWith L.toNNReal F :=
  LipschitzWith.of_dist_le_mul fun p q => by
    rw [Real.dist_eq, Real.dist_eq]
    exact (h p q).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))

theorem right_deriv {x : ℝ → ℝ} {d a t : ℝ} (h : HasDerivWithinAt x d (Ici a) t) (ht : a ≤ t) :
    HasDerivWithinAt x d (Ici t) t := h.mono (Ici_subset_Ici.mpr ht)

/-- Two films of a tame law part at most exponentially. -/
theorem part_at_most {F : ℝ → ℝ} (hF : Tame 1 F) {x y : ℝ → ℝ} (hx : Obeys F (Ici 0) x)
    (hy : Obeys F (Ici 0) y) {t : ℝ} (ht : 0 ≤ t) :
    |x t - y t| ≤ |x 0 - y 0| * Real.exp t := by
  have := dist_le_of_trajectories_ODE (v := fun _ => F) (K := Real.toNNReal 1) (a := 0) (b := t)
    (δ := |x 0 - y 0|) (fun _ => hF.lipschitz)
    (fun s hs => (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => right_deriv (hx s hs.1) hs.1)
    (fun s hs => (hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => right_deriv (hy s hs.1) hs.1) (by rw [Real.dist_eq]) t ⟨ht, le_rfl⟩
  simpa [Real.dist_eq] using this

/-- A film whose rate of change is `0` from the time `a` on does not change. -/
theorem const_of_deriv_zero {g : ℝ → ℝ} {a t : ℝ}
    (h : ∀ s ∈ Ici a, HasDerivWithinAt g 0 (Ici a) s) (ht : a ≤ t) : g t = g a :=
  constant_of_has_deriv_right_zero
    (fun s hs => (h s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => right_deriv (h s hs.1) hs.1) t ⟨ht, le_rfl⟩

/-- Begin to watch at the time `a`. -/
theorem shift {x : ℝ → ℝ} {d a s : ℝ} (h : HasDerivWithinAt x d (Ici a) (a + s)) :
    HasDerivWithinAt (fun s => x (a + s)) d (Ici 0) s := by
  have h1 : HasDerivWithinAt (fun s : ℝ => a + s) 1 (Ici 0) s :=
    ((hasDerivAt_id s).const_add a).hasDerivWithinAt
  have := HasDerivWithinAt.comp s h h1 (fun u hu => by
    simp only [mem_Ici] at hu ⊢; linarith)
  simpa [Function.comp_def] using this

/-! ### Correct a film -/

/-- The correction that belongs to the law `x' = -x` and the first picture `2`. -/
noncomputable def S (x : ℝ → ℝ) (t : ℝ) : ℝ := 2 - ∫ s in (0 : ℝ)..t, x s

/-- After `n` corrections of the constant film `2` one has the first `n + 1` terms of the series of
`2 e^{-t}`. -/
theorem corrections (n : ℕ) :
    S^[n] (fun _ => 2) = fun t : ℝ => ∑ i ∈ Finset.range (n + 1), 2 * ((-t) ^ i / i.factorial) := by
  induction n with
  | zero => funext t; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    have key : ∫ s in (0 : ℝ)..t, ∑ i ∈ Finset.range (n + 1), 2 * ((-s) ^ i / (i.factorial : ℝ))
        = ∑ i ∈ Finset.range (n + 1), -(2 * ((-t) ^ (i + 1) / ((i + 1).factorial : ℝ))) := by
      rw [intervalIntegral.integral_finsetSum
        (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ∀ s : ℝ, 2 * ((-s) ^ i / (i.factorial : ℝ))
          = (2 * (-1) ^ i / (i.factorial : ℝ)) * s ^ i := fun s => by
        rw [neg_pow s]; ring
      simp_rw [h1]
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ, neg_pow t]
      have h2 : (i.factorial : ℝ) ≠ 0 := by positivity
      have h3 : (i : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [S, key, Finset.sum_range_succ' _ (n + 1), Finset.sum_neg_distrib]
    simp
    ring

/-- Drill `correct-twice`. A continuous film is left alone by the correction exactly if it obeys
`x' = -x` and begins at `2`. From the constant film `2` the first correction gives `2 - 2t` and the
second `2 - 2t + t²`; this is neither `2 - 2t` nor `2 - 2t + 2t²`. The corrected films are the partial
sums of a series with the sum `2 e^{-t}`. -/
theorem correct_twice :
    (∀ x : ℝ → ℝ, Continuous x → (S x = x ↔ x 0 = 2 ∧ ∀ t, HasDerivAt x (-x t) t)) ∧
    S (fun _ => 2) = (fun t => 2 - 2 * t) ∧
    S (S fun _ => 2) = (fun t => 2 - 2 * t + t ^ 2) ∧
    S (S fun _ => 2) ≠ (fun t => 2 - 2 * t) ∧
    S (S fun _ => 2) ≠ (fun t => 2 - 2 * t + 2 * t ^ 2) ∧
    (∀ n : ℕ, S^[n] (fun _ => 2) =
      fun t : ℝ => ∑ i ∈ Finset.range (n + 1), 2 * ((-t) ^ i / i.factorial)) ∧
    (∀ t : ℝ, HasSum (fun i : ℕ => 2 * ((-t) ^ i / i.factorial)) (2 * Real.exp (-t))) := by
  have h1 : S (fun _ => 2) = (fun t => 2 - 2 * t) := by
    funext t; simp [S]; ring
  have h2 : S (S fun _ => 2) = (fun t => 2 - 2 * t + t ^ 2) := by
    have := corrections 2
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at this
    rw [this]
    funext t
    simp [Finset.sum_range_succ]
    ring
  refine ⟨fun x hx => ⟨fun h => ⟨?_, fun t => ?_⟩, fun ⟨h0, hd⟩ => ?_⟩, h1, h2, ?_, ?_,
    corrections, fun t => ?_⟩
  · rw [← h]; simp [S]
  · have := (intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 t)
      (hx.stronglyMeasurableAtFilter _ _) hx.continuousAt).const_sub 2
    have e : (fun t => 2 - ∫ s in (0 : ℝ)..t, x s) = x := h
    rwa [e] at this
  · funext t
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hd s)
      (hx.neg.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_neg, h0] at this
    simp only [S]
    linarith
  · rw [h2]; intro h; have := congrFun h 1; norm_num at this
  · rw [h2]; intro h; have := congrFun h 1; norm_num at this
  · rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-t)).mul_left 2

/-- The factor `3^k / k!`. -/
noncomputable def factor (k : ℕ) : ℝ := 3 ^ k / k.factorial

theorem factor_succ (k : ℕ) : factor (k + 1) = factor k * (3 / ((k : ℝ) + 1)) := by
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [factor, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Drill `first-good-power`. The largest factor for `k ≥ 1` is `9/2`, and `7` is the first `k ≥ 1`
with a factor below `1`. The seven values are as listed, the step to the number `k` multiplies by
`3/k`, the factor falls at every `k > 3`, and from `k = 7` on it is below `1`. -/
theorem first_good_power :
    IsGreatest (factor '' {k | 1 ≤ k}) (9 / 2) ∧
    IsLeast {k | 1 ≤ k ∧ factor k < 1} 7 ∧
    (factor 1 = 3 ∧ factor 2 = 9 / 2 ∧ factor 3 = 9 / 2 ∧ factor 4 = 27 / 8 ∧
      factor 5 = 81 / 40 ∧ factor 6 = 81 / 80 ∧ factor 7 = 243 / 560) ∧
    (∀ k : ℕ, 1 ≤ k → factor k = factor (k - 1) * (3 / k)) ∧
    (∀ k : ℕ, 3 < k → factor k < factor (k - 1)) ∧
    (∀ k : ℕ, 7 ≤ k → factor k < 1) := by
  have v : factor 1 = 3 ∧ factor 2 = 9 / 2 ∧ factor 3 = 9 / 2 ∧ factor 4 = 27 / 8 ∧
      factor 5 = 81 / 40 ∧ factor 6 = 81 / 80 ∧ factor 7 = 243 / 560 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [factor, Nat.factorial]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := v
  have step : ∀ k : ℕ, 1 ≤ k → factor k = factor (k - 1) * (3 / k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa using factor_succ m
  have fall : ∀ k : ℕ, 3 < k → factor k < factor (k - 1) := by
    intro k hk
    rw [step k (by omega)]
    have h0 : 0 < factor (k - 1) := by unfold factor; positivity
    have h3 : (3 : ℝ) < k := by exact_mod_cast hk
    exact mul_lt_of_lt_one_right h0 ((div_lt_one (by linarith)).mpr h3)
  have low : ∀ k : ℕ, 7 ≤ k → factor k < 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [v7]; norm_num
    | succ k hk ih => exact (fall (k + 1) (by omega)).trans (by simpa using ih)
  refine ⟨⟨⟨2, by simp, v2⟩, ?_⟩, ⟨⟨by norm_num, low 7 le_rfl⟩, ?_⟩,
    ⟨v1, v2, v3, v4, v5, v6, v7⟩, step, fall, low⟩
  · rintro _ ⟨k, hk, rfl⟩
    rcases Nat.lt_or_ge k 7 with h | h
    · have : 1 ≤ k := hk
      interval_cases k <;> simp only [v1, v2, v3, v4, v5, v6] <;> norm_num
    · linarith [low k h]
  · rintro k ⟨hk, hl⟩
    by_contra h
    have : k < 7 := by omega
    interval_cases k <;> simp only [v1, v2, v3, v4, v5, v6] at hl <;> norm_num at hl

/-! ### Which laws are tame? -/

/-- The cube root on the whole line, with the sign of `x`. -/
noncomputable def cbrt (x : ℝ) : ℝ := if 0 ≤ x then x ^ (1 / 3 : ℝ) else -(-x) ^ (1 / 3 : ℝ)

theorem cbrt_pow (x : ℝ) : cbrt x ^ 3 = x := by
  have key : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 3 : ℝ)) ^ 3 = y := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  unfold cbrt
  split_ifs with h
  · exact key x h
  · rw [Odd.neg_pow (by decide), key (-x) (by linarith), neg_neg]

theorem cube_inj {a b : ℝ} (h : a ^ 3 = b ^ 3) : a = b :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective h

/-- Drill `which-laws`. For `sin x` and `|x|` one number serves for all pairs, and `1` will do. For
`x sin x` and for the cube root of `x`, on the whole line, no number does. The slope of `x sin x` at
`2πn` is `2πn`. The cube root is the only function whose third power is `x`, and its quotient against
`0` is `∛p / p`, which passes every bound at places `p > 0` as close to `0` as one likes. -/
theorem which_laws :
    (∃ L, Tame L Real.sin) ∧ (¬ ∃ L, Tame L fun x => x * Real.sin x) ∧
    (∃ L, Tame L fun x => |x|) ∧ (¬ ∃ L, Tame L cbrt) ∧
    Tame 1 Real.sin ∧ Tame 1 (fun x => |x|) ∧
    (∀ n : ℕ, HasDerivAt (fun x => x * Real.sin x) (2 * Real.pi * n) (2 * Real.pi * n)) ∧
    (∀ x y : ℝ, cbrt x = y ↔ y ^ 3 = x) ∧
    (∀ p : ℝ, 0 < p → |cbrt p - cbrt 0| / |p - 0| = cbrt p / p) ∧
    (∀ C e : ℝ, 0 < e → ∃ p, 0 < p ∧ p < e ∧ C < cbrt p / p) := by
  have hs : Tame 1 Real.sin := fun p q => by simpa using Real.abs_sin_sub_sin_le p q
  have ha : Tame 1 (fun x => |x|) := fun p q => by simpa using abs_abs_sub_abs_le_abs_sub p q
  have slope : ∀ n : ℕ,
      HasDerivAt (fun x => x * Real.sin x) (2 * Real.pi * n) (2 * Real.pi * n) := fun n => by
    have e : 2 * Real.pi * n = n * (2 * Real.pi) := by ring
    refine ((hasDerivAt_id' (2 * Real.pi * (n : ℝ))).mul
      (Real.hasDerivAt_sin (2 * Real.pi * n))).congr_deriv ?_
    have h1 : Real.sin (2 * Real.pi * n) = 0 := by
      rw [e]; simpa using Real.sin_add_nat_mul_two_pi 0 n
    have h2 : Real.cos (2 * Real.pi * n) = 1 := by rw [e]; exact Real.cos_nat_mul_two_pi n
    rw [h1, h2]; ring
  have root : ∀ x y : ℝ, cbrt x = y ↔ y ^ 3 = x := fun x y =>
    ⟨fun h => h ▸ cbrt_pow x, fun h => cube_inj ((cbrt_pow x).trans h.symm)⟩
  have c0 : cbrt 0 = 0 := (root 0 0).2 (by norm_num)
  have quot : ∀ p : ℝ, 0 < p → |cbrt p - cbrt 0| / |p - 0| = cbrt p / p := fun p hp => by
    have h : 0 ≤ cbrt p := by rw [cbrt, ite_eq_left hp.le]; positivity
    rw [c0, sub_zero, sub_zero, abs_of_nonneg h, abs_of_pos hp]
  have big : ∀ C e : ℝ, 0 < e → ∃ p, 0 < p ∧ p < e ∧ C < cbrt p / p := by
    intro C e he
    -- `p = r³` with a small `r`, and then the quotient is `1/r²`
    obtain ⟨r, hr, h1, h2, h3⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r < e ∧ r * (|C| + 1) < 1 := by
      have hm : 0 < min (min 1 e) (1 / (|C| + 1)) := by positivity
      refine ⟨min (min 1 e) (1 / (|C| + 1)) / 2, by positivity, ?_, ?_, ?_⟩
      · linarith [(min_le_left (min 1 e) (1 / (|C| + 1))).trans (min_le_left 1 e)]
      · linarith [(min_le_left (min 1 e) (1 / (|C| + 1))).trans (min_le_right 1 e)]
      · rw [← lt_div_iff₀ (by positivity)]
        linarith [min_le_right (min 1 e) (1 / (|C| + 1))]
    have hsq : r ^ 2 < r := by nlinarith
    refine ⟨r ^ 3, by positivity, by nlinarith, ?_⟩
    rw [(root (r ^ 3) r).2 rfl, lt_div_iff₀ (by positivity)]
    have h4 : C * r ^ 2 ≤ |C| * r :=
      mul_le_mul (le_abs_self C) hsq.le (by positivity) (abs_nonneg C)
    have h5 : C * r ^ 2 < 1 := by linarith
    nlinarith
  refine ⟨⟨1, hs⟩, ?_, ⟨1, ha⟩, ?_, hs, ha, slope, root, quot, big⟩
  · rintro ⟨L, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (L.toNNReal : ℝ)
    have h1 := norm_deriv_le_of_lipschitz (x₀ := 2 * Real.pi * n) h.lipschitz
    rw [(slope n).deriv, Real.norm_eq_abs] at h1
    have h2 := (le_abs_self _).trans h1
    have h3 : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [Real.pi_gt_three]
  · rintro ⟨L, h⟩
    obtain ⟨p, hp, -, hC⟩ := big L 1 one_pos
    have h1 := h p 0
    rw [← div_le_iff₀ (by simpa using hp.ne')] at h1
    exact absurd ((quot p hp).symm.trans_le h1) (not_le.mpr hC)

/-- A film that begins at `1`, and has a speed of at most `4` as long as it is between `0` and `2`,
is at most `4t` away from `1` up to the time `1/4`. -/
theorem stays {T : ℝ} (hT : T ≤ 1 / 4) {x v : ℝ → ℝ} (h0 : x 0 = 1)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, x t ∈ Icc 0 2 → |v t| ≤ 4) :
    ∀ t ∈ Icc 0 T, |x t - 1| ≤ 4 * t := by
  have cont : ContinuousOn x (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  have der : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (v t) (Ici t) t := fun t ht =>
    (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have inside : ∀ t ∈ Ico 0 T, x t ∈ Icc (0 : ℝ) 2 := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hpos
    · rw [h0]; norm_num
    have ht4 : t < 1 / 4 := ht.2.trans_le hT
    have := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := fun s => x s - 1) (f' := v)
      (a := 0) (b := t) (B := fun s => t⁻¹ * s) (B' := fun _ => t⁻¹)
      ((cont.mono (Icc_subset_Icc_right ht.2.le)).sub continuousOn_const)
      (fun s hs => (der s ⟨hs.1, hs.2.trans ht.2⟩).sub_const 1) (by simp [h0])
      (fun s => by simpa using (hasDerivAt_id s).const_mul t⁻¹)
      (fun s hs he => by
        have h1 : t⁻¹ * s < 1 := by rw [inv_mul_lt_iff₀ hpos]; linarith [hs.2]
        rw [Real.norm_eq_abs] at he ⊢
        have h2 := abs_lt.mp (he.trans_lt h1)
        refine (hv s ⟨hs.1, (hs.2.trans ht.2).le⟩ ⟨by linarith, by linarith⟩).trans_lt ?_
        rw [lt_inv_comm₀ (by norm_num) hpos]
        linarith)
      (right_mem_Icc.mpr hpos.le)
    rw [Real.norm_eq_abs, inv_mul_cancel₀ hpos.ne'] at this
    have := abs_le.mp this
    exact ⟨by linarith, by linarith⟩
  intro t ht
  have := norm_image_sub_le_of_norm_deriv_right_le_segment cont der
    (fun s hs => hv s (Ico_subset_Icc_self hs) (inside s hs)) t ht
  simpa [h0] using this

/-- Every film of `x' = x²` that begins at `1` is `1/(1 - t)`, as long as it lasts. -/
theorem true_film {T : ℝ} {x : ℝ → ℝ} (h0 : x 0 = 1) (h : Obeys (fun p => p ^ 2) (Icc 0 T) x) :
    ∀ t ∈ Icc 0 T, t < 1 ∧ x t = 1 / (1 - t) := by
  have cont : ContinuousOn x (Icc 0 T) := fun t ht => (h t ht).continuousWithinAt
  have mono : MonotoneOn x (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => x t ^ 2) (convex_Icc 0 T) cont
      (fun t ht => (h t (interior_subset ht)).mono interior_subset) (fun t _ => sq_nonneg _)
  intro t ht
  have pos : ∀ s ∈ Icc 0 T, 0 < x s := fun s hs => by
    have := mono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
    linarith
  have c := constant_of_has_deriv_right_zero (f := fun s => (x s)⁻¹ + s) (a := 0) (b := T)
    ((cont.inv₀ fun s hs => (pos s hs).ne').add continuousOn_id)
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have h1 := ((h s hs').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)).inv (pos s hs').ne'
      have h2 := h1.add (hasDerivWithinAt_id s (Ici s))
      have h3 : x s ^ 2 ≠ 0 := (pow_pos (pos s hs') 2).ne'
      refine h2.congr_deriv ?_
      simp only [neg_div, div_self h3, neg_add_cancel]) t ht
  simp only [h0, inv_one, add_zero] at c
  have p := inv_pos.mpr (pos t ht)
  refine ⟨by linarith, ?_⟩
  rw [one_div, ← inv_inv (x t)]
  congr 1
  linarith

/-- Drill `how-long`. For the law `x' = x²`, between `0` and `2` the distance from `1` is at most `1`
and the speed at most `4`. If only this bound of the speed is known, it is sure up to the time `T`
that a film from `1` stays between `0` and `2` exactly if `T ≤ 1/4`; and to get `1` away it needs at
least the time `1/4`. The true film is `1/(1 - t)`, the only one, and it is at `2` exactly at the
time `1/2`. Its speed is `1` at the beginning and grows. -/
theorem how_long :
    (∀ p ∈ Icc (0 : ℝ) 2, |p - 1| ≤ 1 ∧ |p ^ 2| ≤ 4) ∧
    (∀ T : ℝ, 0 ≤ T →
      ((∀ x v : ℝ → ℝ, x 0 = 1 → (∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t) →
          (∀ t ∈ Icc 0 T, x t ∈ Icc 0 2 → |v t| ≤ 4) → ∀ t ∈ Icc 0 T, x t ∈ Icc 0 2) ↔
        T ≤ 1 / 4)) ∧
    (∀ (T : ℝ) (x v : ℝ → ℝ), x 0 = 1 → 0 ≤ T →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, x t ∈ Icc 0 2 → |v t| ≤ 4) → 1 ≤ |x T - 1| → 1 / 4 ≤ T) ∧
    ((fun t : ℝ => 1 / (1 - t)) 0 = 1 ∧
      ∀ t : ℝ, t < 1 → HasDerivAt (fun t => 1 / (1 - t)) ((1 / (1 - t)) ^ 2) t) ∧
    (∀ (T : ℝ) (x : ℝ → ℝ), x 0 = 1 → Obeys (fun p => p ^ 2) (Icc 0 T) x →
      ∀ t ∈ Icc 0 T, t < 1 ∧ x t = 1 / (1 - t)) ∧
    (∀ t : ℝ, 1 / (1 - t) = 2 ↔ t = 1 / 2) ∧
    ((1 / (1 - (0 : ℝ))) ^ 2 = 1 ∧ StrictMonoOn (fun t : ℝ => (1 / (1 - t)) ^ 2) (Ico 0 1)) := by
  refine ⟨fun p hp => ⟨abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩, ?_⟩, fun T hT => ⟨?_, ?_⟩,
    ?_, ⟨by norm_num, fun t ht => ?_⟩, fun T x h0 h => true_film h0 h, fun t => ⟨fun h => ?_, ?_⟩,
    by norm_num, ?_⟩
  · rw [abs_of_nonneg (sq_nonneg p)]; nlinarith [hp.1, hp.2]
  · intro h
    have := h (fun t => 1 + 4 * t) (fun _ => 4) (by norm_num)
      (fun t _ => by
        simpa using (((hasDerivAt_id t).const_mul 4).const_add 1).hasDerivWithinAt)
      (fun t _ _ => by norm_num) T ⟨hT, le_rfl⟩
    linarith [this.2]
  · intro hT4 x v h0 hd hv t ht
    have := abs_le.mp (stays hT4 h0 hd hv t ht)
    exact ⟨by linarith [ht.2], by linarith [ht.2]⟩
  · intro T x v h0 hT hd hv hfar
    by_contra hlt
    have := stays (not_le.mp hlt).le h0 hd hv T ⟨hT, le_rfl⟩
    linarith [not_le.mp hlt]
  · have h1 : (1 : ℝ) - t ≠ 0 := by linarith
    have := ((hasDerivAt_id t).const_sub 1).inv h1
    simp only [one_div]
    refine this.congr_deriv ?_
    simp
  · have h1 : 1 - t ≠ 0 := by rintro h1; rw [h1] at h; norm_num at h
    rw [div_eq_iff h1] at h
    linarith
  · rintro rfl; norm_num
  · intro s hs t ht hst
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : 0 < 1 - s := by linarith [hs.2]
    have h3 : 1 / (1 - s) < 1 / (1 - t) := one_div_lt_one_div_of_lt h1 (by linarith)
    exact pow_lt_pow_left₀ h3 (by positivity) (by norm_num)

/-- The water that has the height `1` at the time `c` and runs out at the time `c + 1`. -/
noncomputable def water (c t : ℝ) : ℝ := (max 0 (1 - (t - c))) ^ 2

theorem deriv_max_sq (u : ℝ) : HasDerivAt (fun u : ℝ => (max 0 u) ^ 2) (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [max_eq_left (le_of_lt (mem_Iio.mp hs))]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, sub_zero, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => s ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
      rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), sq_le_sq]
      rcases le_total 0 s with hs | hs
      · rw [max_eq_right hs]
      · rw [max_eq_left hs, abs_zero]; exact abs_nonneg _
    · simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num)
  · rw [max_eq_right h.le]
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp only [max_eq_right (le_of_lt (mem_Ioi.mp hs))]

theorem water_obeys (c t : ℝ) : HasDerivAt (water c) (-2 * √(water c t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - (t - c)) (-1) t := by
    simpa using ((hasDerivAt_id t).sub_const c).const_sub 1
  have := (deriv_max_sq (1 - (t - c))).comp t h1
  rw [water, Real.sqrt_sq (le_max_left _ _)]
  exact this.congr_deriv (by ring)

/-- From the height `1` on, the law of the bucket fixes the future. -/
theorem water_unique {c : ℝ} {h : ℝ → ℝ} (pos : ∀ t ∈ Ici c, 0 ≤ h t)
    (hh : Obeys (fun p => -2 * √p) (Ici c) h) (h1 : h c = 1) :
    ∀ t ∈ Ici c, h t = water c t := by
  have hd : ∀ t ∈ Ici c, HasDerivWithinAt (fun t => (h t - water c t) ^ 2)
      (2 * (h t - water c t) * (-2 * √(h t) - -2 * √(water c t))) (Ici c) t := fun t ht =>
    (((hh t ht).sub (water_obeys c t).hasDerivWithinAt).pow 2).congr_deriv (by simp)
  have anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici c)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => by
      have hp := pos t (interior_subset ht)
      have hw : 0 ≤ water c t := sq_nonneg _
      rcases le_total (h t) (water c t) with hle | hle
      · nlinarith [Real.sqrt_le_sqrt hle]
      · nlinarith [Real.sqrt_le_sqrt hle])
  intro t ht
  have := anti (self_mem_Ici) ht ht
  simp only [h1, water, sub_self, sub_zero, zero_le_one, max_eq_right, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  have := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
  simp only [water]
  linarith

/-- Drill `when-was-it-full`. Noon is the time `0`. No single time `c₀` before noon is the time of the
height `1` in every film with an empty bucket at noon. From the height `1` at the time `c` on, the
height is `(1 - (t - c))²` until the time `c + 1` and `0` afterwards, in every film. A time `c`
before noon is possible exactly if it is at least one unit before noon. -/
theorem when_was_it_full :
    (¬ ∃ c₀ : ℝ, ∀ (h : ℝ → ℝ) (c : ℝ), (∀ t, 0 ≤ h t) → (∀ t, HasDerivAt h (-2 * √(h t)) t) →
      h 0 = 0 → c < 0 → h c = 1 → c = c₀) ∧
    (∀ (h : ℝ → ℝ) (c : ℝ), (∀ t ∈ Ici c, 0 ≤ h t) → Obeys (fun p => -2 * √p) (Ici c) h →
      h c = 1 → (∀ t ∈ Icc c (c + 1), h t = (1 - (t - c)) ^ 2) ∧ ∀ t, c + 1 ≤ t → h t = 0) ∧
    (∀ c : ℝ, c < 0 → ((∃ h : ℝ → ℝ, (∀ t, 0 ≤ h t) ∧ (∀ t, HasDerivAt h (-2 * √(h t)) t) ∧
      h c = 1 ∧ h 0 = 0) ↔ c ≤ -1)) := by
  have w1 : ∀ c, water c c = 1 := fun c => by simp [water]
  have w0 : ∀ c, c ≤ -1 → water c 0 = 0 := fun c hc => by
    rw [water, max_eq_left (by linarith)]; norm_num
  have wp : ∀ c t, 0 ≤ water c t := fun c t => sq_nonneg _
  refine ⟨?_, fun h c pos hh h1 => ⟨fun t ht => ?_, fun t ht => ?_⟩, fun c hc => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨c₀, h⟩
    have a := h (water (-1)) (-1) (wp _) (water_obeys _) (w0 _ le_rfl) (by norm_num) (w1 _)
    have b := h (water (-2)) (-2) (wp _) (water_obeys _) (w0 _ (by norm_num)) (by norm_num) (w1 _)
    linarith
  · rw [water_unique pos hh h1 t ht.1, water, max_eq_right (by linarith [ht.2])]
  · rw [water_unique pos hh h1 t (by simp only [mem_Ici]; linarith), water,
      max_eq_left (by linarith)]
    norm_num
  · rintro ⟨h, pos, hh, h1, h0⟩
    have := water_unique (fun t _ => pos t) (fun t _ => (hh t).hasDerivWithinAt) h1 0 hc.le
    rw [h0, water] at this
    by_contra hlt
    have h2 : 0 < 1 - (0 - c) := by linarith
    rw [max_eq_right h2.le] at this
    exact absurd this (pow_pos h2 2).ne
  · exact ⟨water c, wp c, water_obeys c, w1 c, w0 c h⟩

/-! ### Near and far -/

theorem exp_neg_obeys (a t : ℝ) :
    HasDerivAt (fun t => a * Real.exp (-t)) (-(a * Real.exp (-t))) t := by
  simpa using ((hasDerivAt_id t).neg.exp).const_mul a

theorem exp_obeys (a t : ℝ) : HasDerivAt (fun t => a * Real.exp t) (a * Real.exp t) t :=
  (Real.hasDerivAt_exp t).const_mul a

/-- Drill `must-they-part`. If `|F(p) - F(q)| ≤ |p - q|`, then `|x(t) - y(t)| ≤ |x(0) - y(0)| e^t`
for any two films. But the distance need not grow. For `F(p) = -p` every film is `x(0) e^{-t}`, and
the distance of two films with different beginnings shrinks all the time. For `F = 0` it stays the
same. Both laws satisfy the condition, and both have films with every beginning. -/
theorem must_they_part :
    (∀ F : ℝ → ℝ, Tame 1 F → ∀ x y, Obeys F (Ici 0) x → Obeys F (Ici 0) y → ∀ t, 0 ≤ t →
      |x t - y t| ≤ |x 0 - y 0| * Real.exp t) ∧
    (¬ ∀ F : ℝ → ℝ, Tame 1 F → ∀ x y, Obeys F (Ici 0) x → Obeys F (Ici 0) y → x 0 ≠ y 0 →
      ∃ t, 0 < t ∧ |x 0 - y 0| < |x t - y t|) ∧
    (Tame 1 (fun p => -p) ∧ ∀ x, Obeys (fun p => -p) (Ici 0) x →
      ∀ t, 0 ≤ t → x t = x 0 * Real.exp (-t)) ∧
    (∀ x y, Obeys (fun p => -p) (Ici 0) x → Obeys (fun p => -p) (Ici 0) y → x 0 ≠ y 0 →
      StrictAntiOn (fun t => |x t - y t|) (Ici 0)) ∧
    (Tame 1 (fun _ => 0) ∧ ∀ x y, Obeys (fun _ => 0) (Ici 0) x → Obeys (fun _ => 0) (Ici 0) y →
      ∀ t, 0 ≤ t → |x t - y t| = |x 0 - y 0|) ∧
    (∀ a : ℝ, ∃ x y, x 0 = a ∧ y 0 = a ∧ Obeys (fun p => -p) (Ici 0) x ∧
      Obeys (fun _ => 0) (Ici 0) y) := by
  have tn : Tame 1 (fun p => -p) := fun p q => by
    rw [one_mul, show -p - -q = -(p - q) by ring, abs_neg]
  have tz : Tame 1 (fun _ => 0) := fun p q => by simp
  have form : ∀ x, Obeys (fun p => -p) (Ici 0) x → ∀ t, 0 ≤ t → x t = x 0 * Real.exp (-t) := by
    intro x hx t ht
    have := part_at_most tn hx (fun s _ => (exp_neg_obeys (x 0) s).hasDerivWithinAt) ht
    simp only [neg_zero, Real.exp_zero, mul_one, sub_self, abs_zero, zero_mul] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  have cst : ∀ x, Obeys (fun _ => 0) (Ici 0) x → ∀ t, 0 ≤ t → x t = x 0 := fun x hx t ht =>
    const_of_deriv_zero hx ht
  refine ⟨fun F hF x y hx hy t ht => part_at_most hF hx hy ht, fun h => ?_, ⟨tn, form⟩, ?_,
    ⟨tz, fun x y hx hy t ht => by rw [cst x hx t ht, cst y hy t ht]⟩, fun a =>
    ⟨fun t => a * Real.exp (-t), fun _ => a, by simp, rfl,
      fun s _ => (exp_neg_obeys a s).hasDerivWithinAt, fun s _ => hasDerivWithinAt_const s _ a⟩⟩
  · obtain ⟨t, -, ht⟩ := h _ tz (fun _ => 1) (fun _ => 0)
      (fun s _ => hasDerivWithinAt_const s _ _) (fun s _ => hasDerivWithinAt_const s _ _)
      (by norm_num)
    exact lt_irrefl _ ht
  · intro x y hx hy hne s hs t ht hst
    simp only
    rw [form x hx s hs, form y hy s hs, form x hx t ht, form y hy t ht, ← sub_mul, ← sub_mul,
      abs_mul, abs_mul, Real.abs_exp, Real.abs_exp]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith))
      (abs_pos.mpr (sub_ne_zero.mpr hne))

/-- From the bound alone it is sure that two films which begin at the distance `δ` are less than `1`
apart up to the time `T`. -/
def Sure (δ T : ℝ) : Prop :=
  ∀ d : ℝ → ℝ, d 0 = δ → (∀ t, 0 ≤ t → d t ≤ Real.exp t * d 0) → ∀ t ∈ Icc 0 T, d t < 1

/-- The same for the films of all laws with `|F(p) - F(q)| ≤ |p - q|`. -/
def SureForLaws (δ T : ℝ) : Prop :=
  ∀ F : ℝ → ℝ, Tame 1 F → ∀ x y, Obeys F (Ici 0) x → Obeys F (Ici 0) y → |x 0 - y 0| = δ →
    ∀ t ∈ Icc 0 T, |x t - y t| < 1

theorem sure_iff {δ T : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T) :
    (Sure δ T ↔ Real.exp T * δ < 1) ∧ (SureForLaws δ T ↔ Real.exp T * δ < 1) := by
  have mono : ∀ t ∈ Icc 0 T, Real.exp t * δ ≤ Real.exp T * δ := fun t ht =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) hδ.le
  refine ⟨⟨fun h => ?_, fun h d h0 hd t ht => ?_⟩, fun h => ?_, fun h F hF x y hx hy h0 t ht => ?_⟩
  · exact h (fun t => Real.exp t * δ) (by simp) (fun t _ => by simp) T ⟨hT, le_rfl⟩
  · have := hd t ht.1
    rw [h0] at this
    exact (this.trans (mono t ht)).trans_lt h
  · have := h id (fun p q => by simp) (fun t => δ * Real.exp t) (fun _ => 0)
      (fun t _ => (exp_obeys δ t).hasDerivWithinAt) (fun t _ => hasDerivWithinAt_const t _ _)
      (by simp [abs_of_pos hδ]) T ⟨hT, le_rfl⟩
    rwa [sub_zero, abs_of_pos (by positivity), mul_comm] at this
  · have := part_at_most hF hx hy ht.1
    rw [h0, mul_comm] at this
    exact (this.trans (mono t ht)).trans_lt h

theorem exp_nat (n : ℕ) : Real.exp n = Real.exp 1 ^ n := by
  rw [← Real.exp_natCast_mul, mul_one]

theorem exp_values : Real.exp 6 < 404 ∧ 1096 < Real.exp 7 ∧ Real.exp 13 < 1000000 ∧
    1000000 < Real.exp 14 := by
  have lo := Real.exp_one_gt_d9
  have hi := Real.exp_one_lt_d9
  have p := Real.exp_pos 1
  have e6 := exp_nat 6
  have e7 := exp_nat 7
  have e13 := exp_nat 13
  have e14 := exp_nat 14
  push_cast at e6 e7 e13 e14
  rw [e6, e7, e13, e14]
  exact ⟨(pow_lt_pow_left₀ hi p.le (by norm_num)).trans (by norm_num),
    lt_trans (by norm_num) (pow_lt_pow_left₀ lo (by norm_num) (by norm_num)),
    (pow_lt_pow_left₀ hi p.le (by norm_num)).trans (by norm_num),
    lt_trans (by norm_num) (pow_lt_pow_left₀ lo (by norm_num) (by norm_num))⟩

/-- Drill `error-of-the-start`. With the distance `1/1000` at the start it is sure for `n` whole units
that the distance is less than `1` exactly if `n ≤ 6`, whether one knows only the bound or also that
it comes from a law. The two numbers given are right, after `6` units the distance is less than
`404/1000`, and after `7` units the bound is more than `1` and is reached by two films of `x' = x`.
With a start a thousand times better the number of units is `13`, which is `7` more. -/
theorem error_of_the_start :
    (∀ n : ℕ, Sure (1 / 1000) n ↔ n ≤ 6) ∧ (∀ n : ℕ, SureForLaws (1 / 1000) n ↔ n ≤ 6) ∧
    (Real.exp 6 < 404 ∧ 1096 < Real.exp 7) ∧
    (∀ d : ℝ → ℝ, d 0 = 1 / 1000 → (∀ t, 0 ≤ t → d t ≤ Real.exp t * d 0) → d 6 < 404 / 1000) ∧
    (1 < Real.exp 7 * (1 / 1000) ∧ Tame 1 (fun p => p) ∧ ∃ x y : ℝ → ℝ,
      Obeys (fun p => p) (Ici 0) x ∧ Obeys (fun p => p) (Ici 0) y ∧ |x 0 - y 0| = 1 / 1000 ∧
      ∀ t, |x t - y t| = Real.exp t * (1 / 1000)) ∧
    (∀ n : ℕ, Sure (1 / 1000 / 1000) n ↔ n ≤ 13) := by
  obtain ⟨e6, e7, e13, e14⟩ := exp_values
  have key : ∀ (m : ℕ) (δ : ℝ), 0 < δ → Real.exp m * δ < 1 → 1 < Real.exp (m + 1 : ℕ) * δ →
      ∀ n : ℕ, Real.exp n * δ < 1 ↔ n ≤ m := by
    intro m δ hδ h1 h2 n
    constructor
    · intro h
      by_contra hn
      have h3 : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast not_le.mp hn
      have := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h3) hδ.le
      linarith
    · intro h
      have h3 : (n : ℝ) ≤ m := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h3) hδ.le).trans_lt h1
  have k6 := key 6 (1 / 1000) (by norm_num) (by push_cast; linarith) (by push_cast; norm_num; linarith)
  have k13 := key 13 (1 / 1000 / 1000) (by norm_num) (by push_cast; linarith)
    (by push_cast; norm_num; linarith)
  refine ⟨fun n => (sure_iff (by norm_num) n.cast_nonneg).1.trans (k6 n),
    fun n => (sure_iff (by norm_num) n.cast_nonneg).2.trans (k6 n), ⟨e6, e7⟩, fun d h0 hd => ?_,
    ⟨by linarith, fun p q => by simp, fun t => 1 / 1000 * Real.exp t, fun _ => 0,
      fun t _ => (exp_obeys _ t).hasDerivWithinAt, fun t _ => hasDerivWithinAt_const t _ _,
      by norm_num, fun t => ?_⟩,
    fun n => (sure_iff (by norm_num) n.cast_nonneg).1.trans (k13 n)⟩
  · have := hd 6 (by norm_num)
    rw [h0] at this
    linarith
  · rw [sub_zero, abs_of_pos (by positivity), mul_comm]

/-- Two films of a tame law with the same state at some time are the same, also earlier. -/
theorem same_before {L : ℝ} {F : ℝ → ℝ} (hF : Tame L F) {T : ℝ} {x y : ℝ → ℝ}
    (hx : Obeys F (Icc 0 T) x) (hy : Obeys F (Icc 0 T) y) {s : ℝ} (hs : s ∈ Icc 0 T)
    (h : x s = y s) : ∀ t ∈ Icc 0 T, x t = y t := by
  have cx : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have cy : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have back := ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => univ)
    (a := 0) (b := s) (f := x) (g := y) (K := L.toNNReal)
    (fun _ _ => hF.lipschitz.lipschitzOnWith) (cx.mono (Icc_subset_Icc_right hs.2))
    (fun t ht => (hx t ⟨ht.1.le, ht.2.trans hs.2⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hs.2⟩)) (fun _ _ => trivial)
    (cy.mono (Icc_subset_Icc_right hs.2))
    (fun t ht => (hy t ⟨ht.1.le, ht.2.trans hs.2⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hs.2⟩)) (fun _ _ => trivial) h
  have forth := ODE_solution_unique (v := fun _ => F) (a := s) (b := T) (f := x) (g := y)
    (K := L.toNNReal) (fun _ => hF.lipschitz) (cx.mono (Icc_subset_Icc_left hs.1))
    (fun t ht => (hx t ⟨hs.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hs.1.trans ht.1, ht.2⟩))
    (cy.mono (Icc_subset_Icc_left hs.1))
    (fun t ht => (hy t ⟨hs.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hs.1.trans ht.1, ht.2⟩)) h
  intro t ht
  rcases le_total t s with hts | hts
  · exact back ⟨ht.1, hts⟩
  · exact forth ⟨hts, ht.2⟩

/-- Drill `arrive-at-rest`. If the law is tame with any number `L` and `F(5) = 0`, a film from `3` is at
`5` at no time, however long it lasts. The constant `5` is a film. Two films that agree at one time
agree at all times, the earlier ones included. And there is such a law with a film from `3` that
comes as close to `5` as one likes. -/
theorem arrive_at_rest :
    (∀ (L : ℝ) (F : ℝ → ℝ), Tame L F → F 5 = 0 → ∀ (T : ℝ) (x : ℝ → ℝ), Obeys F (Icc 0 T) x →
      x 0 = 3 → ∀ t ∈ Icc 0 T, x t ≠ 5) ∧
    (∀ F : ℝ → ℝ, F 5 = 0 → ∀ I, Obeys F I fun _ => 5) ∧
    (∀ (L : ℝ) (F : ℝ → ℝ), Tame L F → ∀ (T : ℝ) (x y : ℝ → ℝ), Obeys F (Icc 0 T) x →
      Obeys F (Icc 0 T) y → ∀ s ∈ Icc 0 T, x s = y s → ∀ t ∈ Icc 0 T, x t = y t) ∧
    (∃ (F x : ℝ → ℝ), Tame 1 F ∧ F 5 = 0 ∧ x 0 = 3 ∧ (∀ t, HasDerivAt x (F (x t)) t) ∧
      Tendsto x atTop (𝓝 5)) := by
  have rest : ∀ F : ℝ → ℝ, F 5 = 0 → ∀ I, Obeys F I fun _ => 5 := fun F h5 I t _ => by
    simpa [h5] using hasDerivWithinAt_const t I (5 : ℝ)
  refine ⟨fun L F hF h5 T x hx h3 t ht h => ?_, rest,
    fun L F hF T x y hx hy s hs h => same_before hF hx hy hs h, ?_⟩
  · have := same_before hF hx (rest F h5 _) ht h 0 ⟨le_rfl, ht.1.trans ht.2⟩
    rw [h3] at this
    norm_num at this
  · refine ⟨fun p => 5 - p, fun t => 5 - 2 * Real.exp (-t), fun p q => ?_, by norm_num, by norm_num,
      fun t => ?_, ?_⟩
    · rw [one_mul, show 5 - p - (5 - q) = -(p - q) by ring, abs_neg]
    · convert (exp_neg_obeys 2 t).const_sub 5 using 1
      ring
    · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).const_sub 5

/-! ### The whole present -/

/-- `P a x` says that the film `x` obeys the law from the time `a` on. The place fixes the future if
any two films that are at the same place, whatever the clock shows for each of them, are at the same
place after every further time `s`. -/
def PlaceFixesFuture (P : ℝ → (ℝ → ℝ) → Prop) : Prop :=
  ∀ a b x y, P a x → P b y → x a = y b → ∀ s, 0 ≤ s → x (a + s) = y (b + s)

/-- `x'' = -x` from the time `a` on, where `v` is the speed. -/
def Spring (a : ℝ) (x v : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici a, HasDerivWithinAt x (v t) (Ici a) t ∧ HasDerivWithinAt v (-x t) (Ici a) t

/-- `x' = t x` from the time `a` on. -/
def Clock (a : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici a, HasDerivWithinAt x (t * x t) (Ici a) t

theorem clock_film (c a : ℝ) : Clock a fun t => Real.exp ((t ^ 2 - c) / 2) := fun t _ => by
  have h1 : HasDerivAt (fun t : ℝ => (t ^ 2 - c) / 2) t t := by
    simpa using ((hasDerivAt_pow 2 t).sub_const c).div_const 2
  simpa [mul_comm] using h1.exp.hasDerivWithinAt

/-- A film of `x' = sin x` that is not at rest. -/
theorem sine_film (t : ℝ) :
    HasDerivAt (fun t => 2 * Real.arctan (Real.exp t))
      (Real.sin (2 * Real.arctan (Real.exp t))) t := by
  convert ((Real.hasDerivAt_exp t).arctan).const_mul 2 using 1
  have h : 0 < 1 + Real.exp t ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h1 := Real.mul_self_sqrt h.le
  have h2 : √(1 + Real.exp t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  field_simp
  rw [Real.sq_sqrt h.le]

/-- Drill `is-the-place-enough`. The place alone fixes the future for `x' = cos x`, and neither for
`x'' = -x` nor for `x' = t x`. The cosine is tame with the number `1`, and the law has films that
move. The films `sin t` and `-sin t` of the spring are both at `0` at the time `0` and part. With the
law `x' = t x` the speed at the place `1` is `2` when the clock shows `2` and `1` when it shows `1`.
What was missing is enough: the speed for the spring, the time for the last law. -/
theorem is_the_place_enough :
    PlaceFixesFuture (fun a x => Obeys Real.cos (Ici a) x) ∧
    ¬ PlaceFixesFuture (fun a x => ∃ v, Spring a x v) ∧
    ¬ PlaceFixesFuture Clock ∧
    (Tame 1 Real.cos ∧ ∃ x : ℝ → ℝ, (∀ t, HasDerivAt x (Real.cos (x t)) t) ∧ x 0 ≠ x 1) ∧
    (Spring 0 Real.sin Real.cos ∧ Spring 0 (fun t => -Real.sin t) (fun t => -Real.cos t) ∧
      Real.sin 0 = 0 ∧ -Real.sin 0 = 0 ∧ ∀ t ∈ Ioo 0 Real.pi, Real.sin t ≠ -Real.sin t) ∧
    (∃ x y, Clock 1 x ∧ Clock 2 y ∧ x 1 = 1 ∧ y 2 = 1 ∧
      HasDerivWithinAt x 1 (Ici 1) 1 ∧ HasDerivWithinAt y 2 (Ici 2) 2 ∧
      ∀ s, 0 < s → x (1 + s) < y (2 + s)) ∧
    (∀ a b x v y w, Spring a x v → Spring b y w → x a = y b → v a = w b →
      ∀ s, 0 ≤ s → x (a + s) = y (b + s)) ∧
    (∀ a x y, Clock a x → Clock a y → x a = y a → ∀ s, 0 ≤ s → x (a + s) = y (a + s)) := by
  have tc : Tame 1 Real.cos := fun p q => by simpa using Real.abs_cos_sub_cos_le p q
  have s1 : Spring 0 Real.sin Real.cos := fun t _ =>
    ⟨(Real.hasDerivAt_sin t).hasDerivWithinAt, (Real.hasDerivAt_cos t).hasDerivWithinAt⟩
  have s2 : Spring 0 (fun t => -Real.sin t) (fun t => -Real.cos t) := fun t _ =>
    ⟨(Real.hasDerivAt_sin t).neg.hasDerivWithinAt, (Real.hasDerivAt_cos t).neg.hasDerivWithinAt⟩
  have apart : ∀ t ∈ Ioo 0 Real.pi, Real.sin t ≠ -Real.sin t := fun t ht h => by
    linarith [Real.sin_pos_of_mem_Ioo ht]
  have ck : ∃ x y, Clock 1 x ∧ Clock 2 y ∧ x 1 = 1 ∧ y 2 = 1 ∧
      HasDerivWithinAt x 1 (Ici 1) 1 ∧ HasDerivWithinAt y 2 (Ici 2) 2 ∧
      ∀ s, 0 < s → x (1 + s) < y (2 + s) := by
    refine ⟨_, _, clock_film 1 1, clock_film 4 2, by norm_num, by norm_num, ?_, ?_, fun s hs => ?_⟩
    · simpa using clock_film 1 1 1 self_mem_Ici
    · have := clock_film 4 2 2 self_mem_Ici
      norm_num at this
      exact this
    · exact Real.exp_lt_exp.mpr (by nlinarith)
  refine ⟨?_, fun h => ?_, fun h => ?_, ⟨tc, ?_⟩, ⟨s1, s2, by simp, by simp, apart⟩, ck, ?_, ?_⟩
  · intro a b x y hx hy h s hs
    have := part_at_most tc (x := fun s => x (a + s)) (y := fun s => y (b + s))
      (fun u hu => shift (hx (a + u) (by simp only [mem_Ici] at hu ⊢; linarith)))
      (fun u hu => shift (hy (b + u) (by simp only [mem_Ici] at hu ⊢; linarith))) hs
    simp only [add_zero, h, sub_self, abs_zero, zero_mul] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  · have := h 0 0 _ _ ⟨_, s1⟩ ⟨_, s2⟩ (by simp) 1 zero_le_one
    simp only [zero_add] at this
    exact apart 1 ⟨one_pos, by linarith [Real.pi_gt_three]⟩ this
  · obtain ⟨x, y, hx, hy, x1, y2, -, -, hlt⟩ := ck
    exact (hlt 1 one_pos).ne (h 1 2 x y hx hy (x1.trans y2.symm) 1 zero_le_one)
  · refine ⟨fun t => 2 * Real.arctan (Real.exp t) - Real.pi / 2, fun t => ?_, fun h => ?_⟩
    · rw [Real.cos_sub_pi_div_two]
      exact (sine_film t).sub_const _
    · have h1 : Real.arctan (Real.exp 0) = Real.arctan (Real.exp 1) := by linarith
      exact zero_ne_one (Real.exp_injective (Real.arctan_injective h1))
  · intro a b x v y w hx hy h1 h2 s hs
    have key := const_of_deriv_zero (a := 0)
      (g := fun s => (x (a + s) - y (b + s)) ^ 2 + (v (a + s) - w (b + s)) ^ 2)
      (fun u hu => by
        have ha := hx (a + u) (by simp only [mem_Ici] at hu ⊢; linarith)
        have hb := hy (b + u) (by simp only [mem_Ici] at hu ⊢; linarith)
        convert (((shift ha.1).sub (shift hb.1)).pow 2).add
          (((shift ha.2).sub (shift hb.2)).pow 2) using 1
        simp
        ring) hs
    simp only [add_zero, h1, h2, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      at key
    have : (x (a + s) - y (b + s)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x (a + s) - y (b + s)), sq_nonneg (v (a + s) - w (b + s))]
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro a x y hx hy h s hs
    have key := const_of_deriv_zero (a := a) (t := a + s)
      (g := fun t => (x t - y t) * Real.exp (-(t ^ 2 / 2)))
      (fun t ht => by
        have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-t) t := by
          exact ((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv (by simp)
        refine (((hx t ht).sub (hy t ht)).mul h1.exp.hasDerivWithinAt).congr_deriv ?_
        simp only [Pi.sub_apply]
        ring) (by linarith)
    simp only [h, sub_self, zero_mul, mul_eq_zero, Real.exp_ne_zero, or_false] at key
    exact sub_eq_zero.mp key

/-- Drill `watch-later`. Let `x` obey `x' = sin x` at all times. Then `x(t + 3)` does too, and so it is
for every law and every shift of the time. `x(t) + 3` never does. `x(3t)` does exactly if `x` rests
at a zero of the sine, and there is a film for which it does not. The rates of change of the three
functions are those that the explanation names. -/
theorem watch_later :
    (∀ x : ℝ → ℝ, (∀ t, HasDerivAt x (Real.sin (x t)) t) →
      (∀ t, HasDerivAt (fun t => x (t + 3)) (Real.sin (x (t + 3))) t) ∧
      (∀ t, HasDerivAt (fun t => x t + 3) (Real.sin (x t)) t) ∧
      (∀ t, HasDerivAt (fun t => x (3 * t)) (3 * Real.sin (x (3 * t))) t) ∧
      (¬ ∀ t, HasDerivAt (fun t => x t + 3) (Real.sin (x t + 3)) t) ∧
      ((∀ t, HasDerivAt (fun t => x (3 * t)) (Real.sin (x (3 * t))) t) ↔
        ∃ p, Real.sin p = 0 ∧ ∀ t, x t = p)) ∧
    (¬ ∀ x : ℝ → ℝ, (∀ t, HasDerivAt x (Real.sin (x t)) t) →
      ∀ t, HasDerivAt (fun t => x (3 * t)) (Real.sin (x (3 * t))) t) ∧
    (∀ (F x : ℝ → ℝ) (c : ℝ), (∀ t, HasDerivAt x (F (x t)) t) →
      ∀ t, HasDerivAt (fun t => x (t + c)) (F (x (t + c))) t) := by
  have later : ∀ (F x : ℝ → ℝ) (c : ℝ), (∀ t, HasDerivAt x (F (x t)) t) →
      ∀ t, HasDerivAt (fun t => x (t + c)) (F (x (t + c))) t := fun F x c h t =>
    (h (t + c)).comp_add_const t c
  have fast : ∀ x : ℝ → ℝ, (∀ t, HasDerivAt x (Real.sin (x t)) t) →
      ∀ t, HasDerivAt (fun t => x (3 * t)) (3 * Real.sin (x (3 * t))) t := fun x h t => by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    simpa [Function.comp_def, mul_comm] using (h (3 * t)).comp t h1
  have slow : ∀ x : ℝ → ℝ, (∀ t, HasDerivAt x (Real.sin (x t)) t) →
      ((∀ t, HasDerivAt (fun t => x (3 * t)) (Real.sin (x (3 * t))) t) ↔
        ∃ p, Real.sin p = 0 ∧ ∀ t, x t = p) := by
    intro x h
    constructor
    · intro h'
      have z : ∀ t, Real.sin (x t) = 0 := fun t => by
        have := (fast x h (t / 3)).unique (h' (t / 3))
        rw [show 3 * (t / 3) = t by ring] at this
        linarith
      refine ⟨x 0, z 0, fun t => ?_⟩
      exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
        (fun s => (h s).deriv.trans (z s)) t 0
    · rintro ⟨p, hp, hx⟩ t
      simp only [hx, hp]
      exact hasDerivAt_const t p
  refine ⟨fun x h => ⟨later _ x 3 h, fun t => (h t).add_const 3, fast x h, fun h' => ?_, slow x h⟩,
    fun h => ?_, later⟩
  · have e : ∀ t, Real.sin (x t) = Real.sin (x t + 3) := fun t =>
      ((h t).add_const 3).unique (h' t)
    have s15 : 0 < Real.sin (3 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have c15 : 0 < Real.cos (3 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have z : ∀ t, Real.cos (x t + 3 / 2) = 0 := fun t => by
      have h1 := Real.sin_add (x t + 3 / 2) (3 / 2)
      have h2 := Real.sin_sub (x t + 3 / 2) (3 / 2)
      rw [show x t + 3 / 2 + 3 / 2 = x t + 3 by ring] at h1
      rw [show x t + 3 / 2 - 3 / 2 = x t by ring] at h2
      have : Real.cos (x t + 3 / 2) * Real.sin (3 / 2) = 0 := by linarith [e t]
      exact (mul_eq_zero.mp this).resolve_right s15.ne'
    have d := ((h 0).add_const (3 / 2)).cos
    have d0 : HasDerivAt (fun t => Real.cos (x t + 3 / 2)) 0 0 := by
      simp only [z]
      exact hasDerivAt_const 0 0
    have h3 := d.unique d0
    have h4 := Real.sin_sq_add_cos_sq (x 0 + 3 / 2)
    have h5 : Real.sin (x 0) = 0 := by
      refine (mul_eq_zero.mp h3).resolve_left fun h6 => ?_
      rw [neg_eq_zero.mp h6, z 0] at h4
      norm_num at h4
    have h7 := z 0
    rw [Real.cos_add, h5, zero_mul, sub_zero] at h7
    have h8 := (mul_eq_zero.mp h7).resolve_right c15.ne'
    have h9 := Real.sin_sq_add_cos_sq (x 0)
    rw [h5, h8] at h9
    norm_num at h9
  · obtain ⟨p, -, hp⟩ := (slow _ sine_film).mp (h _ sine_film)
    have h1 : Real.arctan (Real.exp 0) = Real.arctan (Real.exp 1) := by linarith [hp 0, hp 1]
    exact zero_ne_one (Real.exp_injective (Real.arctan_injective h1))

end Arche.Drills.Items.OneFuture
