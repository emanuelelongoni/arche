import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Floor

set_option autoImplicit false

namespace Arche.Drills.Items.PackOfCards

/-!
Certificates for the drills of `library/drills/dev.ana.series.stirling.pack-of-cards.yaml`.
-/

open Set Filter Topology MeasureTheory
open scoped Nat Interval

/-- The integral of a continuous function is the change of an antiderivative. -/
theorem ftc {F f : ℝ → ℝ} (h : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) (a b : ℝ) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hf.intervalIntegrable a b)

/-- The integral of a polynomial of degree at most three. -/
theorem cubic (p q r s a b : ℝ) : ∫ x in a..b, (p + q * x + r * x ^ 2 + s * x ^ 3) =
    (p * b + q / 2 * b ^ 2 + r / 3 * b ^ 3 + s / 4 * b ^ 4) -
      (p * a + q / 2 * a ^ 2 + r / 3 * a ^ 3 + s / 4 * a ^ 4) := by
  refine ftc (F := fun x => p * x + q / 2 * x ^ 2 + r / 3 * x ^ 3 + s / 4 * x ^ 4) (fun x => ?_)
    (by fun_prop) a b
  exact ((((hasDerivAt_id' x).const_mul p).fun_add ((hasDerivAt_pow 2 x).const_mul (q / 2))).fun_add
    ((hasDerivAt_pow 3 x).const_mul (r / 3))).fun_add ((hasDerivAt_pow 4 x).const_mul (s / 4))
    |>.congr_deriv (by push_cast; ring)

/-- The same for a function that is written in another way. -/
theorem cubic' {f : ℝ → ℝ} (p q r s : ℝ) (h : ∀ x, f x = p + q * x + r * x ^ 2 + s * x ^ 3)
    (a b : ℝ) : ∫ x in a..b, f x =
    (p * b + q / 2 * b ^ 2 + r / 3 * b ^ 3 + s / 4 * b ^ 4) -
      (p * a + q / 2 * a ^ 2 + r / 3 * a ^ 3 + s / 4 * a ^ 4) := by
  rw [funext h, cubic]

/-! ### Half ends and the area -/

/-- The sum with half ends over the whole numbers from `m` to `n`:
`f(m)/2 + f(m+1) + ⋯ + f(n-1) + f(n)/2`. -/
noncomputable def halfEnds (f : ℝ → ℝ) (m n : ℕ) : ℝ :=
  f m / 2 + ∑ k ∈ Finset.Ioo m n, f k + f n / 2

/-- The half ends of neighbouring pieces join to whole ones. -/
theorem halfEnds_eq (f : ℝ → ℝ) {m n : ℕ} (h : m < n) :
    halfEnds f m n = ∑ k ∈ Finset.Ico m n, (f k + f (k + 1 : ℕ)) / 2 := by
  unfold halfEnds
  induction n, h using Nat.le_induction with
  | base =>
    have e : Finset.Ioo m (m + 1) = ∅ := by
      ext x; simp
    simp [e]; ring
  | succ n hn ih =>
    have hn' : m < n := hn
    rw [Finset.sum_Ico_succ_top hn'.le, ← ih]
    have e : Finset.Ioo m (n + 1) = insert n (Finset.Ioo m n) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert (by simp)]
    ring

/-- The pieces of the area. -/
theorem area_eq {f : ℝ → ℝ} {m n : ℕ} (h : m < n) (hf : ContinuousOn f (Icc m n)) :
    ∫ x in (m : ℝ)..n, f x = ∑ k ∈ Finset.Ico m n, ∫ x in (k : ℝ)..(k + 1 : ℕ), f x := by
  refine (intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ)) h.le
    fun k hk => ?_).symm
  refine ContinuousOn.intervalIntegrable_of_Icc (by simp) (hf.mono (Icc_subset_Icc ?_ ?_))
  · exact_mod_cast hk.1
  · exact_mod_cast hk.2

/-- One piece: if the graph lies strictly below its chords, the chord has more area under it. -/
theorem piece_lt {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Icc a (a + 1)))
    (hf : StrictConvexOn ℝ (Icc a (a + 1)) f) :
    ∫ x in a..a + 1, f x < (f a + f (a + 1)) / 2 := by
  have la : a ∈ Icc a (a + 1) := ⟨le_rfl, by linarith⟩
  have lb : a + 1 ∈ Icc a (a + 1) := ⟨by linarith, le_rfl⟩
  have chord : ∫ x in a..a + 1, (f a + (f (a + 1) - f a) * (x - a)) = (f a + f (a + 1)) / 2 := by
    rw [cubic' (f a - (f (a + 1) - f a) * a) (f (a + 1) - f a) 0 0 (fun x => by ring)]
    ring
  rw [← chord]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith) hc
    (by fun_prop) (fun x hx => ?_) ⟨a + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · have h := hf.convexOn.2 la lb (show 0 ≤ 1 - (x - a) by linarith [hx.2])
      (show 0 ≤ x - a by linarith [hx.1]) (by ring)
    simp only [smul_eq_mul] at h
    rw [show (1 - (x - a)) * a + (x - a) * (a + 1) = x by ring] at h
    linarith
  · have h := hf.2 la lb (by linarith : a < a + 1).ne (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 1 / 2 * a + 1 / 2 * (a + 1) = a + 1 / 2 by ring] at h
    linarith

/-- If the slope of `f` rises from `m` to `n`, then the graph lies strictly below its chords there,
and the sum with half ends is larger than the area. -/
theorem slope_rises {f : ℝ → ℝ} {m n : ℕ} (h : m < n) (hc : ContinuousOn f (Icc m n))
    (hf : StrictMonoOn (deriv f) (Ioo m n)) :
    StrictConvexOn ℝ (Icc (m : ℝ) n) f ∧ ∫ x in (m : ℝ)..n, f x < halfEnds f m n := by
  have hv : StrictConvexOn ℝ (Icc (m : ℝ) n) f :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) hc (by rwa [interior_Icc])
  refine ⟨hv, ?_⟩
  rw [halfEnds_eq f h, area_eq h hc]
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.2 h) fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  have sub : Icc (k : ℝ) (k + 1) ⊆ Icc (m : ℝ) n :=
    Icc_subset_Icc (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
  push_cast
  exact piece_lt (hc.mono sub) (hv.subset sub (convex_Icc _ _))

/-- If the slope of `f` falls from `m` to `n`, then the chords lie strictly below the graph there,
and the sum with half ends is smaller than the area. -/
theorem slope_falls {f : ℝ → ℝ} {m n : ℕ} (h : m < n) (hc : ContinuousOn f (Icc m n))
    (hf : StrictAntiOn (deriv f) (Ioo m n)) :
    StrictConcaveOn ℝ (Icc (m : ℝ) n) f ∧ halfEnds f m n < ∫ x in (m : ℝ)..n, f x := by
  refine ⟨StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) hc (by rwa [interior_Icc]), ?_⟩
  have := (slope_rises (f := fun x => -f x) h hc.neg
    (by simpa only [deriv.fun_neg'] using hf.neg)).2
  have e : halfEnds (fun x => -f x) m n = -halfEnds f m n := by
    simp only [halfEnds, Finset.sum_neg_distrib]; ring
  rw [e, intervalIntegral.integral_neg] at this
  linarith

/-- `sixty-pieces`: for `x²` from `0` to `60` the sum with half ends is larger than the integral by
exactly `10`. On the piece from `k` to `k + 1` the difference is `∫₀¹ (u - 1/2) · 2(k + u) du`; the
part with `k` is `0`, because `u - 1/2` has the average `0`; what remains is
`2 (1/3 - 1/4) = 1/6`, on every piece. -/
theorem sixty_pieces :
    halfEnds (fun x => x ^ 2) 0 60 - ∫ x in (0 : ℝ)..60, x ^ 2 = 10 ∧
    ∫ u in (0 : ℝ)..1, (u - 1 / 2) = 0 ∧
    ∀ k : ℝ,
      (k ^ 2 + (k + 1) ^ 2) / 2 - ∫ x in k..k + 1, x ^ 2 =
        ∫ u in (0 : ℝ)..1, (u - 1 / 2) * (2 * (k + u)) ∧
      ∫ u in (0 : ℝ)..1, (u - 1 / 2) * (2 * k) = 0 ∧
      ∫ u in (0 : ℝ)..1, (u - 1 / 2) * (2 * u) = 2 * (1 / 3 - 1 / 4) ∧
      ∫ u in (0 : ℝ)..1, (u - 1 / 2) * (2 * (k + u)) = 1 / 6 := by
  have saw : ∀ c d : ℝ, ∫ u in (0 : ℝ)..1, (u - 1 / 2) * (c + d * u) = d / 12 := by
    intro c d
    rw [cubic' (-c / 2) (c - d / 2) d 0 (fun x => by ring)]
    ring
  refine ⟨?_, ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [integral_pow, halfEnds]
    have : ∑ k ∈ Finset.Ioo 0 60, ((k : ℕ) : ℝ) ^ 2 = 70210 := by
      exact_mod_cast (by decide +kernel : ∑ k ∈ Finset.Ioo 0 60, k ^ 2 = 70210)
    rw [this]; norm_num
  · rw [cubic' (-1 / 2) 1 0 0 (fun x => by ring)]; norm_num
  · rw [integral_pow, show (fun u : ℝ => (u - 1 / 2) * (2 * (k + u))) =
      fun u => (u - 1 / 2) * (2 * k + 2 * u) by ext; ring, saw]
    push_cast; ring
  · rw [cubic' (-k) (2 * k) 0 0 (fun x => by ring)]; ring
  · have := saw 0 2
    simp only [zero_add] at this
    rw [this]; norm_num
  · rw [show (fun u : ℝ => (u - 1 / 2) * (2 * (k + u))) =
      fun u => (u - 1 / 2) * (2 * k + 2 * u) by ext; ring, saw]
    norm_num

/-- The four functions of `above-or-below`: `x³`, `√x`, `1/x`, `ln x`. -/
noncomputable def curve : Fin 4 → ℝ → ℝ :=
  ![fun x => x ^ 3, fun x => √x, fun x => 1 / x, fun x => Real.log x]

/-- `above-or-below`: over the whole numbers from `1` to `10` the sum with half ends is larger than
the area exactly for `x³` and `1/x`; for `√x` and `ln x` it is smaller. The slopes of the first two
rise and their graphs lie below their chords, the slopes of the other two fall and the chords lie
below the graph. The slope of `1/x` is `-1/x²`, although `1/x` falls. The rule behind it holds for
every continuous function whose slope rises, or falls, between two whole numbers. -/
theorem above_or_below :
    {i | ∫ x in (1 : ℝ)..10, curve i x < halfEnds (curve i) 1 10} = {0, 2} ∧
    (∀ i ∈ ({1, 3} : Set (Fin 4)),
      halfEnds (curve i) 1 10 < ∫ x in (1 : ℝ)..10, curve i x) ∧
    (∀ i ∈ ({0, 2} : Set (Fin 4)), StrictMonoOn (deriv (curve i)) (Icc 1 10) ∧
      StrictConvexOn ℝ (Icc 1 10) (curve i)) ∧
    (∀ i ∈ ({1, 3} : Set (Fin 4)), StrictAntiOn (deriv (curve i)) (Icc 1 10) ∧
      StrictConcaveOn ℝ (Icc 1 10) (curve i)) ∧
    (∀ x : ℝ, deriv (curve 2) x = -1 / x ^ 2) ∧ StrictAntiOn (curve 2) (Icc 1 10) ∧
    -- the rule: if the slope rises, the graph lies below its chords, and the chords have more area
    (∀ (f : ℝ → ℝ) (m n : ℕ), m < n → ContinuousOn f (Icc m n) →
      StrictMonoOn (deriv f) (Ioo m n) →
      StrictConvexOn ℝ (Icc (m : ℝ) n) f ∧ ∫ x in (m : ℝ)..n, f x < halfEnds f m n) ∧
    -- if the slope falls, the chords lie below the graph, and they have less area
    (∀ (f : ℝ → ℝ) (m n : ℕ), m < n → ContinuousOn f (Icc m n) →
      StrictAntiOn (deriv f) (Ioo m n) →
      StrictConcaveOn ℝ (Icc (m : ℝ) n) f ∧ halfEnds f m n < ∫ x in (m : ℝ)..n, f x) := by
  have pos : ∀ x ∈ Icc (1 : ℝ) 10, 0 < x := fun x hx => by linarith [hx.1]
  have ne : ∀ x ∈ Icc (1 : ℝ) 10, x ≠ 0 := fun x hx => (pos x hx).ne'
  have d2 : ∀ x : ℝ, deriv (curve 2) x = -1 / x ^ 2 := by
    intro x
    change deriv (fun x : ℝ => 1 / x) x = _
    simp only [one_div, deriv_inv]; ring
  have m0 : StrictMonoOn (deriv (curve 0)) (Icc 1 10) := by
    intro x hx y hy hxy
    change deriv (fun x : ℝ => x ^ 3) x < deriv (fun x : ℝ => x ^ 3) y
    simp only [deriv_pow_field]
    have := pos x hx
    norm_num
    gcongr
  have m2 : StrictMonoOn (deriv (curve 2)) (Icc 1 10) := by
    intro x hx y hy hxy
    rw [d2, d2, neg_div, neg_div, neg_lt_neg_iff]
    have := pos x hx
    gcongr
  have m1 : StrictAntiOn (deriv (curve 1)) (Icc 1 10) := by
    intro x hx y hy hxy
    change deriv Real.sqrt y < deriv Real.sqrt x
    rw [(Real.hasDerivAt_sqrt (ne y hy)).deriv, (Real.hasDerivAt_sqrt (ne x hx)).deriv]
    have := pos x hx
    have := Real.sqrt_pos.2 this
    gcongr
  have m3 : StrictAntiOn (deriv (curve 3)) (Icc 1 10) := by
    intro x hx y hy hxy
    change deriv Real.log y < deriv Real.log x
    rw [Real.deriv_log, Real.deriv_log]
    have := pos x hx
    gcongr
  have c0 : ContinuousOn (curve 0) (Icc 1 10) := (continuous_pow 3).continuousOn
  have c1 : ContinuousOn (curve 1) (Icc 1 10) := Real.continuous_sqrt.continuousOn
  have c2 : ContinuousOn (curve 2) (Icc 1 10) :=
    ContinuousOn.div continuousOn_const continuousOn_id ne
  have c3 : ContinuousOn (curve 3) (Icc 1 10) :=
    Real.continuousOn_log.mono fun x hx => ne x hx
  have up : ∀ i, ContinuousOn (curve i) (Icc 1 10) → StrictMonoOn (deriv (curve i)) (Icc 1 10) →
      StrictConvexOn ℝ (Icc 1 10) (curve i) ∧
        ∫ x in (1 : ℝ)..10, curve i x < halfEnds (curve i) 1 10 := fun i hc hm => by
    have := slope_rises (f := curve i) (m := 1) (n := 10) (by norm_num)
      (by simpa using hc) (by simpa using hm.mono Ioo_subset_Icc_self)
    simpa using this
  have down : ∀ i, ContinuousOn (curve i) (Icc 1 10) → StrictAntiOn (deriv (curve i)) (Icc 1 10) →
      StrictConcaveOn ℝ (Icc 1 10) (curve i) ∧
        halfEnds (curve i) 1 10 < ∫ x in (1 : ℝ)..10, curve i x := fun i hc hm => by
    have := slope_falls (f := curve i) (m := 1) (n := 10) (by norm_num)
      (by simpa using hc) (by simpa using hm.mono Ioo_subset_Icc_self)
    simpa using this
  refine ⟨?_, ?_, ?_, ?_, d2, ?_, fun f m n h hc hf => slope_rises h hc hf,
    fun f m n h hc hf => slope_falls h hc hf⟩
  · ext i
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    fin_cases i
    · simpa using (up 0 c0 m0).2
    · simpa using (down 1 c1 m1).2.le
    · simpa using (up 2 c2 m2).2
    · simpa using (down 3 c3 m3).2.le
  · rintro i (rfl | rfl)
    exacts [(down 1 c1 m1).2, (down 3 c3 m3).2]
  · rintro i (rfl | rfl)
    exacts [⟨m0, (up 0 c0 m0).1⟩, ⟨m2, (up 2 c2 m2).1⟩]
  · rintro i (rfl | rfl)
    exacts [⟨m1, (down 1 c1 m1).1⟩, ⟨m3, (down 3 c3 m3).1⟩]
  · intro x hx y hy hxy
    change 1 / y < 1 / x
    have := pos x hx
    gcongr

/-- By parts on the piece from `0` to `6`, for every `c` and every `f` with a continuous slope. -/
theorem parts_six (c : ℝ) {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 6))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 6, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc 0 6)) :
    ∫ x in (0 : ℝ)..6, f x =
      (6 - c) * f 6 - (0 - c) * f 0 - ∫ x in (0 : ℝ)..6, (x - c) * f' x := by
  have h06 : (0 : ℝ) ≤ 6 := by norm_num
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := 6)
    (u := fun x : ℝ => x - c) (v := f) (u' := fun _ => 1) (v' := f')
    (by fun_prop) (by rwa [uIcc_of_le h06]) (fun x _ => (hasDerivAt_id x).sub_const c)
    (by simpa using hd) (by simp) (hf'.intervalIntegrable_of_Icc h06)
  simp only [one_mul] at h
  linarith

/-- `a-longer-piece`: the only numbers for which `x - c` has the average `0` on the piece from `0`
to `6` and the formula holds for every `f` with a continuous slope are `c = 3`, `w₁ = 3`, `w₀ = 3`.
The average of `x` is `3`; for every `c` the ends give `(6 - c) f(6) - (0 - c) f(0)`; and
`3 f(6) + 3 f(0)` is the area under the chord. -/
theorem a_longer_piece :
    (∀ c w₁ w₀ : ℝ,
      (1 / 6 * ∫ x in (0 : ℝ)..6, (x - c) = 0 ∧
        ∀ f f' : ℝ → ℝ, ContinuousOn f (Icc 0 6) →
          (∀ x ∈ Ioo (0 : ℝ) 6, HasDerivAt f (f' x) x) → ContinuousOn f' (Icc 0 6) →
          ∫ x in (0 : ℝ)..6, f x = w₁ * f 6 + w₀ * f 0 - ∫ x in (0 : ℝ)..6, (x - c) * f' x) ↔
      c = 3 ∧ w₁ = 3 ∧ w₀ = 3) ∧
    1 / 6 * ∫ x in (0 : ℝ)..6, x = 3 ∧
    (∀ (c : ℝ) (f f' : ℝ → ℝ), ContinuousOn f (Icc 0 6) →
      (∀ x ∈ Ioo (0 : ℝ) 6, HasDerivAt f (f' x) x) → ContinuousOn f' (Icc 0 6) →
      ∫ x in (0 : ℝ)..6, f x =
        (6 - c) * f 6 - (0 - c) * f 0 - ∫ x in (0 : ℝ)..6, (x - c) * f' x) ∧
    (∀ y₀ y₁ : ℝ, ∫ x in (0 : ℝ)..6, (y₀ + (y₁ - y₀) * (x / 6)) = 3 * y₁ + 3 * y₀) := by
  have lin : ∀ p q : ℝ, ∫ x in (0 : ℝ)..6, (p + q * x) = 6 * p + 18 * q := by
    intro p q
    rw [cubic' p q 0 0 (fun x => by ring)]
    ring
  have av : ∀ c : ℝ, ∫ x in (0 : ℝ)..6, (x - c) = 18 - 6 * c := by
    intro c
    rw [show (fun x : ℝ => x - c) = fun x => -c + 1 * x by ext; ring, lin]; ring
  refine ⟨fun c w₁ w₀ => ⟨?_, ?_⟩, ?_, fun c f f' h1 h2 h3 => parts_six c h1 h2 h3, ?_⟩
  · rintro ⟨h0, h⟩
    rw [av] at h0
    have hc : c = 3 := by linarith
    subst hc
    have e1 := h (fun _ => 1) (fun _ => 0) continuousOn_const (fun x _ => hasDerivAt_const x 1)
      continuousOn_const
    have e2 := h (fun x => x) (fun _ => 1) continuousOn_id (fun x _ => hasDerivAt_id x)
      continuousOn_const
    have i1 : ∫ x in (0 : ℝ)..6, x = 18 := by simpa using lin 0 1
    simp only [mul_zero, mul_one, intervalIntegral.integral_zero, av, i1] at e1 e2
    simp at e1
    exact ⟨rfl, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by rw [av]; norm_num, fun f f' h1 h2 h3 => ?_⟩
    rw [parts_six 3 h1 h2 h3]; ring
  · have := lin 0 1
    simp only [zero_add, one_mul] at this
    rw [this]; norm_num
  · intro y₀ y₁
    rw [show (fun x : ℝ => y₀ + (y₁ - y₀) * (x / 6)) = fun x => y₀ + (y₁ - y₀) / 6 * x by
      ext; ring, lin]
    ring

/-! ### Large factorials -/

/-- The chance of equally many heads and tails in `2n` throws of a fair coin: among the rows of `2n`
throws, all equally likely (`true` is heads), the part with exactly `n` heads. -/
noncomputable def tie (n : ℕ) : ℝ :=
  (Fintype.card {row : Fin (2 * n) → Bool // (Finset.univ.filter fun i => row i = true).card = n} : ℝ) /
    Fintype.card (Fin (2 * n) → Bool)

/-- As many rows are good as there are ways to choose `n` places out of `2n`. -/
theorem tie_eq (n : ℕ) : tie n = (Nat.centralBinom n : ℝ) / 4 ^ n := by
  have good : Fintype.card {row : Fin (2 * n) → Bool //
      (Finset.univ.filter fun i => row i = true).card = n} = Nat.centralBinom n := by
    rw [Nat.centralBinom, Fintype.card_subtype]
    rw [← Finset.card_fin (2 * n), ← Finset.card_powersetCard, Finset.card_fin]
    refine Finset.card_nbij' (fun row => Finset.univ.filter fun i => row i = true)
      (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
    · intro row h; simpa [Finset.mem_powersetCard] using h
    · intro s h; simpa [Finset.mem_powersetCard] using h
    · intro row _; ext i; simp
    · intro s _; ext i; simp
  rw [tie, good]
  simp [pow_mul]

/-- The chance of a tie by means of the quotients in Stirling's formula. -/
theorem tie_stirling {n : ℕ} (hn : 1 ≤ n) :
    √(Real.pi * n) * tie n = √Real.pi * (Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hc : (Nat.centralBinom n : ℝ) * (n ! : ℝ) ^ 2 = (2 * n)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [Nat.centralBinom, ← this]; push_cast; ring
  have e1 : √(2 * ((2 * n : ℕ) : ℝ)) = 2 * √(n : ℝ) := by
    rw [show 2 * ((2 * n : ℕ) : ℝ) = 2 ^ 2 * n by push_cast; ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have e2 : √(2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have e3 : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) = 4 ^ n * ((n / Real.exp 1) ^ n) ^ 2 := by
    rw [show ((2 * n : ℕ) : ℝ) / Real.exp 1 = 2 * (n / Real.exp 1) by push_cast; ring, mul_pow,
      pow_mul 2 2 n, mul_comm 2 n, pow_mul _ n 2]
    norm_num
  have hp : (0 : ℝ) < (n / Real.exp 1) ^ n := by positivity
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
  rw [tie_eq, Real.sqrt_mul Real.pi_pos.le, Stirling.stirlingSeq, Stirling.stirlingSeq, e1, e3,
    div_pow (n ! : ℝ), mul_pow (√(2 * (n : ℝ))), e2, ← hc]
  field_simp
  rw [hs2]; ring

/-- With `2n` throws the chance of a tie is about `1/√(πn)`. -/
theorem tie_limit : Tendsto (fun n : ℕ => √(Real.pi * n) * tie n) atTop (𝓝 1) := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi
  have pi0 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2 := h.comp (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n)) tendsto_id)
  have := (h2.div (h.pow 2) (pow_ne_zero 2 pi0)).const_mul √Real.pi
  rw [show √Real.pi * (√Real.pi / √Real.pi ^ 2) = 1 by field_simp] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (tie_stirling hn).symm

theorem tie_pos (n : ℕ) : 0 < tie n := by
  rw [tie_eq]; have := n.centralBinom_pos; positivity

/-- If one throws `m n` pairs instead of `n` pairs, the chance becomes smaller by the factor
`√(m n / n)`, up to a factor that goes to `1`. -/
theorem tie_ratio {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => tie n / tie (m n) / √((m n : ℝ) / n)) atTop (𝓝 1) := by
  have := tie_limit.div (tie_limit.comp hm) one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hm.eventually_ge_atTop 1] with n h1 h2
  have h1' : (0 : ℝ) < n := by exact_mod_cast h1
  have h2' : (0 : ℝ) < m n := by exact_mod_cast h2
  have a := Real.sqrt_pos.2 h1'
  have b := Real.sqrt_pos.2 h2'
  have c := Real.sqrt_pos.2 Real.pi_pos
  have d := tie_pos (m n)
  simp only [Pi.div_apply, Function.comp_apply]
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div h2'.le]
  field_simp

/-- `more-throws`: for a fair coin the chance of a tie in `2n` throws is about `1/√(πn)`, and it goes
to `0`. With `100` times as many throws the chance becomes smaller by a factor that goes to `10`.
And however one lets the number of throws grow with `n`, from `2n` to `2 m(n)`: the chance becomes
half as large in the limit if and only if `m(n)/n` goes to `4`; in particular `4` times as many
throws do it, and no other fixed multiple does. -/
theorem more_throws :
    Tendsto (fun n : ℕ => tie n / (1 / √(Real.pi * n))) atTop (𝓝 1) ∧
    Tendsto tie atTop (𝓝 0) ∧
    Tendsto (fun n => tie n / tie (100 * n)) atTop (𝓝 10) ∧
    (∀ m : ℕ → ℕ, Tendsto m atTop atTop →
      (Tendsto (fun n => tie (m n) / tie n) atTop (𝓝 (1 / 2)) ↔
        Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 4))) ∧
    (∀ k : ℕ, 1 ≤ k → (Tendsto (fun n => tie (k * n) / tie n) atTop (𝓝 (1 / 2)) ↔ k = 4)) := by
  have grow : ∀ k : ℕ, 1 ≤ k → Tendsto (fun n => k * n) atTop atTop := fun k hk =>
    tendsto_atTop_mono (fun n : ℕ => (Nat.le_mul_of_pos_left n hk)) tendsto_id
  have quot : ∀ k : ℕ, Tendsto (fun n : ℕ => ((k * n : ℕ) : ℝ) / n) atTop (𝓝 k) := fun k => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have half : ∀ m : ℕ → ℕ, Tendsto m atTop atTop →
      (Tendsto (fun n => tie (m n) / tie n) atTop (𝓝 (1 / 2)) ↔
        Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 4)) := by
    intro m hm
    have r := tie_ratio hm
    constructor
    · intro h
      have := ((h.mul r).inv₀ (by norm_num)).pow 2
      rw [show ((1 / 2 * 1 : ℝ)⁻¹) ^ 2 = 4 by norm_num] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hm.eventually_ge_atTop 1] with n h1 h2
      have h1' : (0 : ℝ) < n := by exact_mod_cast h1
      have h2' : (0 : ℝ) < m n := by exact_mod_cast h2
      have a := tie_pos (m n)
      have b := tie_pos n
      have c : 0 < √((m n : ℝ) / n) := Real.sqrt_pos.2 (by positivity)
      have e : tie (m n) / tie n * (tie n / tie (m n) / √((m n : ℝ) / n)) = (√((m n : ℝ) / n))⁻¹ := by
        field_simp
      have e' : √((m n : ℝ) / n) ^ 2 = (m n : ℝ) / n := Real.sq_sqrt (by positivity)
      rw [e, inv_inv, e']
    · intro h
      have := (r.mul ((Real.continuous_sqrt.tendsto 4).comp h)).inv₀
        (by rw [one_mul]; exact (Real.sqrt_pos.2 (by norm_num)).ne')
      rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp] at this
      rw [show (1 * 2 : ℝ)⁻¹ = 1 / 2 by norm_num] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hm.eventually_ge_atTop 1] with n h1 h2
      have h1' : (0 : ℝ) < n := by exact_mod_cast h1
      have h2' : (0 : ℝ) < m n := by exact_mod_cast h2
      have a := tie_pos (m n)
      have b := tie_pos n
      have c : 0 < √((m n : ℝ) / n) := Real.sqrt_pos.2 (by positivity)
      simp only [Function.comp_apply]
      field_simp
  refine ⟨?_, ?_, ?_, half, fun k hk => ?_⟩
  · refine tie_limit.congr fun n => ?_
    rw [div_div_eq_mul_div, div_one, mul_comm]
  · have g : Tendsto (fun n : ℕ => √(Real.pi * n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos)
    refine (tie_limit.div_atTop g).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1' : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 < √(Real.pi * n) := Real.sqrt_pos.2 (mul_pos Real.pi_pos h1')
    field_simp
  · have := (tie_ratio (grow 100 (by norm_num))).mul
      ((Real.continuous_sqrt.tendsto _).comp (quot 100))
    rw [show √((100 : ℕ) : ℝ) = 10 by
      rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num), one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1' : (0 : ℝ) < n := by exact_mod_cast hn
    have c : √(((100 * n : ℕ) : ℝ) / n) ≠ 0 := (Real.sqrt_pos.2 (by push_cast; positivity)).ne'
    simp only [Function.comp_apply]
    rw [div_mul_cancel₀ _ c]
  · rw [half _ (grow k hk)]
    constructor
    · intro h
      exact_mod_cast tendsto_nhds_unique (quot k) h
    · rintro rfl
      exact_mod_cast quot 4

/-- `S_n = √(2πn) (n/e)^n`. -/
noncomputable def S (n : ℕ) : ℝ := √(2 * Real.pi * n) * (n / Real.exp 1) ^ n

theorem S_pos {n : ℕ} (hn : 1 ≤ n) : 0 < S n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.pi_pos
  unfold S; positivity

theorem quotient_eq (n : ℕ) : (n ! : ℝ) / S n = Stirling.stirlingSeq n / √Real.pi := by
  rw [S, Stirling.stirlingSeq, show 2 * Real.pi * (n : ℝ) = 2 * n * Real.pi by ring,
    Real.sqrt_mul (by positivity), div_div]
  ring

/-- Stirling's formula. -/
theorem quotient_limit : Tendsto (fun n : ℕ => (n ! : ℝ) / S n) atTop (𝓝 1) := by
  have pi0 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const √Real.pi
  rw [div_self pi0] at this
  exact this.congr fun n => (quotient_eq n).symm

/-- The quotient is between `e^(1/(12(n+1)))` and `e^(1/(12n))`. -/
theorem log_quotient {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * ((n : ℝ) + 1)) ≤ Real.log ((n ! : ℝ) / S n) ∧
      Real.log ((n ! : ℝ) / S n) ≤ 1 / (12 * (n : ℝ)) := by
  let L : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (k + 1))
  have spos : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have lim : Tendsto L atTop (𝓝 (Real.log √Real.pi)) :=
    ((Real.continuousAt_log spos.ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi).comp
      (tendsto_add_atTop_nat 1)
  have z : ∀ c : ℝ, Tendsto (fun k : ℕ => 1 / (12 * ((k : ℝ) + c))) atTop (𝓝 0) := fun c => by
    refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have up : Monotone fun k => L k - 1 / (12 * ((k : ℝ) + 1)) := by
    refine monotone_nat_of_le_succ fun k => ?_
    have h := Stirling.log_stirlingSeq_sdiff_le (k + 1)
    have e : 1 / (12 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) =
        1 / (12 * ((k : ℝ) + 1)) - 1 / (12 * (((k + 1 : ℕ) : ℝ) + 1)) := by
      push_cast; field_simp; ring
    rw [e] at h
    simp only [L]
    linarith
  have down : Antitone fun k => L k - 1 / (12 * ((k : ℝ) + 2)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    have h := le_hasSum (Stirling.log_stirlingSeq_sdiff_hasSum k) 0 (fun _ _ => by positivity)
    have e : 1 / (12 * ((k : ℝ) + 2)) - 1 / (12 * (((k + 1 : ℕ) : ℝ) + 2)) ≤
        1 / (2 * ((0 + 1 : ℕ) : ℝ) + 1) * ((1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) ^ 2) ^ (0 + 1) := by
      push_cast
      have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
      rw [show 1 / (12 * ((k : ℝ) + 2)) - 1 / (12 * ((k : ℝ) + 1 + 2)) =
          1 / (12 * ((k + 2) * (k + 3))) by field_simp; ring,
        show 1 / (2 * (1 : ℝ) + 1) * ((1 / (2 * ((k : ℝ) + 1) + 1)) ^ 2) ^ 1 =
          1 / (3 * (2 * k + 3) ^ 2) by
            rw [show 2 * ((k : ℝ) + 1) + 1 = 2 * k + 3 by ring]; field_simp; norm_num]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    simp only [L]
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have a := up.ge_of_tendsto (lim.sub (z 1)) k
  have b := down.le_of_tendsto (lim.sub (z 2)) k
  have sp : 0 < Stirling.stirlingSeq (k + 1) := Stirling.stirlingSeq'_pos k
  rw [quotient_eq, Real.log_div sp.ne' spos.ne']
  simp only [L, sub_zero] at a b
  push_cast
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
  constructor <;> linarith

theorem quotient_ge {n : ℕ} (hn : 1 ≤ n) : 1 + 1 / (12 * ((n : ℝ) + 1)) ≤ (n ! : ℝ) / S n := by
  have p : 0 < (n ! : ℝ) / S n := div_pos (by exact_mod_cast n.factorial_pos) (S_pos hn)
  have := Real.log_le_sub_one_of_pos p
  linarith [(log_quotient hn).1]

theorem quotient_le {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) / S n ≤ 1 + 1 / (12 * (n : ℝ)) + (1 / (12 * (n : ℝ))) ^ 2 := by
  have p : 0 < (n ! : ℝ) / S n := div_pos (by exact_mod_cast n.factorial_pos) (S_pos hn)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have x0 : 0 ≤ 1 / (12 * (n : ℝ)) := by positivity
  have x1 : 1 / (12 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have := Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, x1⟩)
  calc (n ! : ℝ) / S n = Real.exp (Real.log ((n ! : ℝ) / S n)) := (Real.exp_log p).symm
    _ ≤ Real.exp (1 / (12 * (n : ℝ))) := Real.exp_le_exp.2 (log_quotient hn).2
    _ ≤ _ := by linarith [(abs_le.1 this).2]

/-- `n!` against `(cn)^n` for a number `c > 0`: the quotient is about `(1/(ec))^n √(2πn)`. It goes to
`0` if `ec > 1`, and it grows without a bound if `ec ≤ 1`. -/
theorem race {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n ! : ℝ) / (c ^ n * (n : ℝ) ^ n) /
      ((1 / (Real.exp 1 * c)) ^ n * √(2 * Real.pi * n))) atTop (𝓝 1) ∧
    (1 < Real.exp 1 * c → Tendsto (fun n : ℕ => (n ! : ℝ) / (c ^ n * (n : ℝ) ^ n)) atTop (𝓝 0)) ∧
    (Real.exp 1 * c ≤ 1 → Tendsto (fun n : ℕ => (n ! : ℝ) / (c ^ n * (n : ℝ) ^ n)) atTop atTop) := by
  have ep := Real.exp_pos 1
  have pp := Real.pi_pos
  set a : ℝ := 1 / (Real.exp 1 * c) with ha
  have a0 : 0 < a := by positivity
  have key : ∀ n : ℕ, 1 ≤ n → (n ! : ℝ) / (c ^ n * (n : ℝ) ^ n) =
      (n ! : ℝ) / S n * (a ^ n * √(2 * Real.pi * n)) := by
    intro n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 < √(2 * Real.pi * n) := Real.sqrt_pos.2 (by positivity)
    rw [S, ha, div_pow, div_pow, mul_pow, one_pow]
    field_simp
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · refine quotient_limit.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 < √(2 * Real.pi * n) := Real.sqrt_pos.2 (by positivity)
    rw [key n hn]
    field_simp
  · have a1 : a < 1 := by rw [ha, div_lt_one (by positivity)]; exact h
    have small : Tendsto (fun n : ℕ => a ^ n * √(2 * Real.pi * n)) atTop (𝓝 0) := by
      have t := (tendsto_self_mul_const_pow_of_lt_one a0.le a1).const_mul √(2 * Real.pi)
      rw [mul_zero] at t
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) t
      have : √(n : ℝ) ≤ n := by
        refine Real.sqrt_le_iff.2 ⟨n.cast_nonneg, ?_⟩
        exact_mod_cast Nat.le_self_pow two_ne_zero n
      rw [Real.sqrt_mul (by positivity)]
      calc a ^ n * (√(2 * Real.pi) * √(n : ℝ)) = √(2 * Real.pi) * (√(n : ℝ) * a ^ n) := by ring
        _ ≤ _ := by gcongr
    have := quotient_limit.mul small
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using (key n hn).symm
  · have a1 : 1 ≤ a := by rw [ha, le_div_iff₀ (by positivity)]; linarith
    have g : Tendsto (fun n : ℕ => √(2 * Real.pi * n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    refine tendsto_atTop_mono' _ ?_ g
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [key n hn]
    have q : 1 ≤ (n ! : ℝ) / S n := le_trans (by simp; positivity) (quotient_ge hn)
    have w : 1 ≤ a ^ n := one_le_pow₀ a1
    have s0 := Real.sqrt_nonneg (2 * Real.pi * n)
    calc √(2 * Real.pi * n) ≤ a ^ n * √(2 * Real.pi * n) := le_mul_of_one_le_left s0 w
      _ ≤ _ := le_mul_of_one_le_left (by positivity) q

/-- The four rivals of `n!` in `who-wins`: `1000^n`, `n^n`, `(n/3)^n`, `(n/2)^n`. -/
noncomputable def rival : Fin 4 → ℕ → ℝ :=
  ![fun n => 1000 ^ n, fun n => (n : ℝ) ^ n, fun n => ((n : ℝ) / 3) ^ n, fun n => ((n : ℝ) / 2) ^ n]

/-- `who-wins`: `n!` divided by the rival goes to `0` exactly for `n^n` and `(n/2)^n`. For `1000^n`
and `(n/3)^n` the quotient grows without a bound. The quotient by `c^n n^n` is about
`(1/(ec))^n √(2πn)`, for every `c > 0`, and `2 < e < 3`. From `n` to `n + 1` the quotient by `1000^n`
is multiplied by `(n + 1)/1000`, which is larger than `1` as soon as `n + 1 > 1000`. -/
theorem who_wins :
    {i | Tendsto (fun n : ℕ => (n ! : ℝ) / rival i n) atTop (𝓝 0)} = {1, 3} ∧
    (∀ i ∈ ({0, 2} : Set (Fin 4)), Tendsto (fun n : ℕ => (n ! : ℝ) / rival i n) atTop atTop) ∧
    (∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => (n ! : ℝ) / (c ^ n * (n : ℝ) ^ n) /
      ((1 / (Real.exp 1 * c)) ^ n * √(2 * Real.pi * n))) atTop (𝓝 1)) ∧
    2 < Real.exp 1 ∧ Real.exp 1 < 3 ∧
    (∀ n : ℕ, ((n + 1)! : ℝ) / rival 0 (n + 1) = (n ! : ℝ) / rival 0 n * (((n : ℝ) + 1) / 1000)) := by
  have e2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h0 : Tendsto (fun n : ℕ => (n ! : ℝ) / rival 0 n) atTop atTop := by
    have t := FloorSemiring.tendsto_pow_div_factorial_atTop (1000 : ℝ)
    have : Tendsto (fun n : ℕ => (1000 : ℝ) ^ n / n !) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨t, Eventually.of_forall fun n => by
        have : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
        exact mem_Ioi.2 (by positivity)⟩
    exact this.inv_tendsto_nhdsGT_zero.congr fun n => by simp [rival]
  have h1 : Tendsto (fun n : ℕ => (n ! : ℝ) / rival 1 n) atTop (𝓝 0) :=
    ((race one_pos).2.1 (by linarith)).congr fun n => by simp [rival]
  have h2 : Tendsto (fun n : ℕ => (n ! : ℝ) / rival 2 n) atTop atTop :=
    ((race (show (0 : ℝ) < 1 / 3 by norm_num)).2.2 (by linarith)).congr fun n => by
      rw [← mul_pow, one_div_mul_eq_div]; rfl
  have h3 : Tendsto (fun n : ℕ => (n ! : ℝ) / rival 3 n) atTop (𝓝 0) :=
    ((race (show (0 : ℝ) < 1 / 2 by norm_num)).2.1 (by linarith)).congr fun n => by
      rw [← mul_pow, one_div_mul_eq_div]; rfl
  refine ⟨?_, ?_, fun c hc => (race hc).1, e2, e3, fun n => ?_⟩
  · ext i
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    fin_cases i
    · simpa using not_tendsto_nhds_of_tendsto_atTop h0 0
    · simpa using h1
    · simpa using not_tendsto_nhds_of_tendsto_atTop h2 0
    · simpa using h3
  · rintro i (rfl | rfl)
    exacts [h0, h2]
  · change ((n + 1)! : ℝ) / 1000 ^ (n + 1) = (n ! : ℝ) / 1000 ^ n * (((n : ℝ) + 1) / 1000)
    rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

/-- `quotient-and-difference`: the quotient of `n!` and `S_n` goes to `1`, but the difference does
not go to `0`; it grows without a bound. For `n = 52` it is larger than `10^65`. The quotient is about
`1 + 1/(12n)`: its distance from `1`, multiplied by `12n`, goes to `1`. The difference is about
`n!/(12n)`, that is, the quotient of the two goes to `1`, and `n!/(12n)` grows without a bound. -/
theorem quotient_and_difference :
    Tendsto (fun n : ℕ => (n ! : ℝ) / S n) atTop (𝓝 1) ∧
    ¬ Tendsto (fun n : ℕ => (n ! : ℝ) - S n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n ! : ℝ) - S n) atTop atTop ∧
    (10 : ℝ) ^ 65 < (52 ! : ℝ) - S 52 ∧
    Tendsto (fun n : ℕ => ((n ! : ℝ) / S n - 1) / (1 / (12 * n))) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ((n ! : ℝ) - S n) / ((n ! : ℝ) / (12 * n))) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n ! : ℝ) / (12 * n)) atTop atTop := by
  have low : ∀ n : ℕ, 1 ≤ n → (n ! : ℝ) / (12 * n + 13) ≤ (n ! : ℝ) - S n := by
    intro n hn
    have h := quotient_ge hn
    have s := S_pos hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ s, show 1 + 1 / (12 * ((n : ℝ) + 1)) = (12 * n + 13) / (12 * n + 12) by
      field_simp; ring, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have big : Tendsto (fun n : ℕ => (n ! : ℝ) / (12 * n + 13)) atTop atTop := by
    have g : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / 25) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num)
    refine tendsto_atTop_mono' _ ?_ g
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have f : (k : ℝ) ≤ k ! := by exact_mod_cast k.self_le_factorial
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [Nat.factorial_succ, div_le_div_iff₀ (by norm_num) (by positivity)]
    push_cast
    nlinarith [mul_nonneg k0 k0, mul_le_mul_of_nonneg_left f k0]
  have diff : Tendsto (fun n : ℕ => (n ! : ℝ) - S n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ big
    filter_upwards [eventually_ge_atTop 1] with n hn using low n hn
  have z : ∀ c : ℝ, Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have corr : Tendsto (fun n : ℕ => ((n ! : ℝ) / S n - 1) / (1 / (12 * n))) atTop (𝓝 1) := by
    have lo : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hi : Tendsto (fun n : ℕ => 1 + 1 / 12 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (z (1 / 12))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ (by positivity)]
      have := quotient_ge hn
      have e : (1 - 1 / ((n : ℝ) + 1)) * (1 / (12 * n)) = 1 / (12 * ((n : ℝ) + 1)) := by
        field_simp; ring
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      have := quotient_le hn
      have e : (1 + 1 / 12 / (n : ℝ)) * (1 / (12 * n)) =
          1 / (12 * (n : ℝ)) + (1 / (12 * (n : ℝ))) ^ 2 := by
        field_simp
      linarith
  refine ⟨quotient_limit, not_tendsto_nhds_of_tendsto_atTop diff 0, diff, ?_, corr, ?_, ?_⟩
  · have l := low 52 (by norm_num)
    have f : 52 ! =
        80658175170943878571660636856403766975289505440883277824000000000000 := by decide +kernel
    rw [f] at l ⊢
    norm_num at l ⊢
    linarith
  · have := corr.div quotient_limit one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have s := S_pos hn
    have f : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
    simp only [Pi.div_apply]
    field_simp
  · refine tendsto_atTop_mono' _ ?_ big
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have f : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
    gcongr
    linarith

/-! ### Corrections at the ends -/

/-- The saw on the piece from `0` to `1`. -/
noncomputable def b₁ (x : ℝ) : ℝ := x - 1 / 2

/-- The function with the slope `b₁` and the average `0`. -/
noncomputable def b₂ (x : ℝ) : ℝ := x ^ 2 / 2 - x / 2 + 1 / 12

/-- The function with the slope `b₂` and the average `0`. -/
noncomputable def b₃ (x : ℝ) : ℝ := x ^ 3 / 6 - x ^ 2 / 4 + x / 12

theorem hasDerivAt_b₁ (x : ℝ) : HasDerivAt b₁ 1 x := (hasDerivAt_id' x).sub_const (1 / 2)

theorem hasDerivAt_b₂ (x : ℝ) : HasDerivAt b₂ (b₁ x) x :=
  (((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_id' x).div_const 2)).add_const (1 / 12)
    |>.congr_deriv (by unfold b₁; push_cast; ring)

theorem hasDerivAt_b₃ (x : ℝ) : HasDerivAt b₃ (b₂ x) x :=
  ((((hasDerivAt_pow 3 x).div_const 6).fun_sub ((hasDerivAt_pow 2 x).div_const 4)).fun_add
    ((hasDerivAt_id' x).div_const 12)).congr_deriv (by unfold b₂; push_cast; ring)

/-- Between the whole numbers `k` and `k + 1` the part of `x` after the point is `x - k`. -/
theorem fract_piece (g : ℝ → ℝ) (k : ℕ) :
    EqOn (fun x => b₃ (x - k) * g x) (fun x => b₃ (Int.fract x) * g x) (uIoo (k : ℝ) (k + 1)) := by
  rw [uIoo_of_le (by linarith)]
  intro x hx
  have : ⌊x⌋ = (k : ℤ) := Int.floor_eq_iff.2 ⟨by exact_mod_cast hx.1.le, by exact_mod_cast hx.2⟩
  simp only [Int.fract, this, Int.cast_natCast]

theorem saw_piece (g : ℝ → ℝ) (k : ℕ) :
    ∫ x in (k : ℝ)..k + 1, b₃ (Int.fract x) * g x = ∫ x in (k : ℝ)..k + 1, b₃ (x - k) * g x :=
  (intervalIntegral.integral_congr_uIoo (fract_piece g k)).symm

/-- The right side of the formula of `when-no-rest`. -/
noncomputable def rhs (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ x in (1 : ℝ)..n, f x) + (f 1 + f n) / 2 + (deriv f n - deriv f 1) / 12

/-- What is missing: for every `f` with three continuous derivatives the sum is the right side of
`when-no-rest` and in addition `∫ b₃ f'''`, where `b₃` is repeated on every piece. -/
theorem missing {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, f k =
      rhs f n + ∫ x in (1 : ℝ)..n, b₃ (Int.fract x) * iteratedDeriv 3 f x := by
  unfold rhs
  have d : ∀ j : ℕ, j < 3 → ∀ x, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
    intro j hj x
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt
  have c3 : Continuous (iteratedDeriv 3 f) := hf.continuous_iteratedDeriv 3 le_rfl
  have c0 : Continuous f := hf.continuous
  have cb : Continuous b₃ := by unfold b₃; fun_prop
  have piece : ∀ k : ℝ, (∫ x in k..k + 1, f x) + ∫ x in k..k + 1, b₃ (x - k) * iteratedDeriv 3 f x =
      (f k + f (k + 1)) / 2 - (deriv f (k + 1) - deriv f k) / 12 := by
    intro k
    rw [← intervalIntegral.integral_add (c0.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => b₃ (x - k) * iteratedDeriv 3 f x).intervalIntegrable _ _)]
    rw [ftc (F := fun x => b₁ (x - k) * f x - b₂ (x - k) * deriv f x +
      b₃ (x - k) * iteratedDeriv 2 f x) (fun x => ?_) (by fun_prop)]
    · simp only [b₁, b₂, b₃, add_sub_cancel_left, sub_self]; ring
    · have e1 := (hasDerivAt_b₁ (x - k)).comp_sub_const x k
      have e2 := (hasDerivAt_b₂ (x - k)).comp_sub_const x k
      have e3 := (hasDerivAt_b₃ (x - k)).comp_sub_const x k
      have f0 := d 0 (by norm_num) x
      have f1 := d 1 (by norm_num) x
      have f2 := d 2 (by norm_num) x
      simp only [iteratedDeriv_zero, iteratedDeriv_one, zero_add] at f0 f1
      exact (((e1.fun_mul f0).fun_sub (e2.fun_mul f1)).fun_add (e3.fun_mul f2)).congr_deriv
        (by simp only [Nat.reduceAdd]; ring)
  have ii : ∀ k : ℕ, IntervalIntegrable (fun x => b₃ (Int.fract x) * iteratedDeriv 3 f x) volume
      (k : ℝ) (k + 1) := fun k =>
    ((by fun_prop : Continuous fun x => b₃ (x - k) * iteratedDeriv 3 f x).intervalIntegrable
      _ _).congr_uIoo (fract_piece _ k)
  have all : ∀ n : ℕ, 1 ≤ n → IntervalIntegrable
      (fun x => b₃ (Int.fract x) * iteratedDeriv 3 f x) volume 1 n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [Nat.cast_succ]; exact ih.trans (ii n)
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (c0.intervalIntegrable 1 (n : ℝ))
        (c0.intervalIntegrable (n : ℝ) (n + 1)),
      ← intervalIntegral.integral_add_adjacent_intervals (all n hn) (ii n), saw_piece]
    linarith [piece n]

theorem sum_squares (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 = n ^ 3 / 3 + n ^ 2 / 2 + n / 6 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

theorem sum_cubes (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3 = n ^ 4 / 4 + n ^ 3 / 2 + n ^ 2 / 4 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

theorem sum_fourth (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 = n ^ 5 / 5 + n ^ 4 / 2 + n ^ 3 / 3 - n / 30 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-- `fourth-powers`: the formula holds for all `n ≥ 1` with the whole numbers `5, 2, 3, 30`, and with
no others. The terms are those of the explanation: for `f(x) = x⁴` from `0` to `n` the integral, the
half ends, the correction with `f'` and the factor `1/12`, and the correction with `f'''` and the
factor `-1/720`; all derivatives from the fourth on are the same at both ends. -/
theorem fourth_powers :
    (∀ p q r s : ℤ,
      (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 =
        (n : ℝ) ^ 5 / p + (n : ℝ) ^ 4 / q + (n : ℝ) ^ 3 / r - (n : ℝ) / s) ↔
      p = 5 ∧ q = 2 ∧ r = 3 ∧ s = 30) ∧
    (∀ n : ℕ, ∫ x in (0 : ℝ)..n, x ^ 4 = (n : ℝ) ^ 5 / 5 ∧
      ((0 : ℝ) ^ 4 + (n : ℝ) ^ 4) / 2 = (n : ℝ) ^ 4 / 2 ∧
      (iteratedDeriv 1 (fun x : ℝ => x ^ 4) n - iteratedDeriv 1 (fun x : ℝ => x ^ 4) 0) / 12 =
        (n : ℝ) ^ 3 / 3 ∧
      -(iteratedDeriv 3 (fun x : ℝ => x ^ 4) n - iteratedDeriv 3 (fun x : ℝ => x ^ 4) 0) / 720 =
        -(n : ℝ) / 30 ∧
      ∀ j : ℕ, 4 ≤ j →
        iteratedDeriv j (fun x : ℝ => x ^ 4) n = iteratedDeriv j (fun x : ℝ => x ^ 4) 0) ∧
    (∀ x : ℝ, iteratedDeriv 1 (fun x : ℝ => x ^ 4) x = 4 * x ^ 3 ∧
      iteratedDeriv 3 (fun x : ℝ => x ^ 4) x = 24 * x) ∧
    (1 / 5 + 1 / 2 + 1 / 3 - 1 / 30 : ℝ) = 1 := by
  have d1 : ∀ x : ℝ, iteratedDeriv 1 (fun x : ℝ => x ^ 4) x = 4 * x ^ 3 := fun x => by
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  have d3 : ∀ x : ℝ, iteratedDeriv 3 (fun x : ℝ => x ^ 4) x = 24 * x := fun x => by
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  refine ⟨fun p q r s => ⟨fun h => ?_, ?_⟩, fun n => ⟨?_, ?_, ?_, ?_, fun j hj => ?_⟩,
    fun x => ⟨d1 x, d3 x⟩, by norm_num⟩
  · have h1 := h 1 le_rfl
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    have h4 := h 4 (by norm_num)
    rw [sum_fourth _ (by norm_num)] at h1 h2 h3 h4
    simp only [div_eq_mul_inv] at h1 h2 h3 h4
    norm_num at h1 h2 h3 h4
    have back : ∀ (z : ℤ) (m : ℤ), ((z : ℝ))⁻¹ = (m : ℝ)⁻¹ → z = m := fun z m e => by
      exact_mod_cast inv_injective e
    refine ⟨back p 5 ?_, back q 2 ?_, back r 3 ?_, back s 30 ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩ n hn
    rw [sum_fourth n hn]; push_cast; ring
  · rw [integral_pow]; norm_num
  · ring
  · rw [d1, d1]; ring
  · rw [d3, d3]; ring
  · rw [iteratedDeriv_pow, iteratedDeriv_pow, Nat.sub_eq_zero_of_le hj, pow_zero, pow_zero]

/-- The four functions of `when-no-rest`: `x²`, `x³`, `x⁴`, `2^x`. -/
noncomputable def summand : Fin 4 → ℝ → ℝ :=
  ![fun x => x ^ 2, fun x => x ^ 3, fun x => x ^ 4, fun x => 2 ^ x]

/-- `when-no-rest`: the formula is exactly true for all `n ≥ 1` for `x²` and `x³`, and not for `x⁴`
and `2^x`. For every `f` with three continuous derivatives what is missing on the right side is
`∫ b₃ f'''`, where `b₃` is repeated on every piece and has the average `0` there. The third
derivative of `x²` is `0`, that of `x³` is constant. For `x⁴` what is missing is the next correction
`-(f'''(n) - f'''(1))/720 = -(n-1)/30`. For `2^x` and `n = 2` the left side is `6`, and the right side
is `2/ln 2 + 3 + (ln 2)/6`, which is `6.0009` up to less than `0.00005`. -/
theorem when_no_rest :
    {i | ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, summand i k = rhs (summand i) n} = {0, 1} ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ 3 f → ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, f k =
      rhs f n + ∫ x in (1 : ℝ)..n, b₃ (Int.fract x) * iteratedDeriv 3 f x) ∧
    (∀ k : ℕ, ∫ x in (k : ℝ)..k + 1, b₃ (Int.fract x) = 0) ∧
    (∀ x, iteratedDeriv 3 (summand 0) x = 0) ∧ (∀ x, iteratedDeriv 3 (summand 1) x = 6) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, summand 2 k - rhs (summand 2) n =
        -(iteratedDeriv 3 (summand 2) n - iteratedDeriv 3 (summand 2) 1) / 720 ∧
      -(iteratedDeriv 3 (summand 2) n - iteratedDeriv 3 (summand 2) 1) / 720 =
        -((n : ℝ) - 1) / 30 ∧
      (n ≠ 1 → -((n : ℝ) - 1) / 30 ≠ 0)) ∧
    ∑ k ∈ Finset.Icc 1 (2 : ℕ), summand 3 k = 6 ∧
    rhs (summand 3) 2 = 2 / Real.log 2 + 3 + Real.log 2 / 6 ∧
    |rhs (summand 3) 2 - 6.0009| < 0.00005 := by
  have h0 : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, summand 0 k = rhs (summand 0) n := by
    intro n hn
    change ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 = (∫ x in (1 : ℝ)..n, x ^ 2) + (1 ^ 2 + (n : ℝ) ^ 2) / 2 +
      (deriv (fun x : ℝ => x ^ 2) n - deriv (fun x : ℝ => x ^ 2) 1) / 12
    rw [sum_squares n hn, integral_pow, deriv_pow_field, deriv_pow_field]; push_cast; ring
  have h1 : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, summand 1 k = rhs (summand 1) n := by
    intro n hn
    change ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3 = (∫ x in (1 : ℝ)..n, x ^ 3) + (1 ^ 3 + (n : ℝ) ^ 3) / 2 +
      (deriv (fun x : ℝ => x ^ 3) n - deriv (fun x : ℝ => x ^ 3) 1) / 12
    rw [sum_cubes n hn, integral_pow, deriv_pow_field, deriv_pow_field]; push_cast; ring
  have h2 : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, summand 2 k - rhs (summand 2) n = -((n : ℝ) - 1) / 30 := by
    intro n hn
    change ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 - ((∫ x in (1 : ℝ)..n, x ^ 4) +
      (1 ^ 4 + (n : ℝ) ^ 4) / 2 +
      (deriv (fun x : ℝ => x ^ 4) n - deriv (fun x : ℝ => x ^ 4) 1) / 12) = _
    rw [sum_fourth n hn, integral_pow, deriv_pow_field, deriv_pow_field]; push_cast; ring
  have d2 : ∀ x, iteratedDeriv 3 (summand 2) x = 24 * x := fun x => by
    change iteratedDeriv 3 (fun x : ℝ => x ^ 4) x = _
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  have s3 : ∑ k ∈ Finset.Icc 1 (2 : ℕ), summand 3 k = 6 := by
    rw [show Finset.Icc 1 2 = {1, 2} by rfl, Finset.sum_pair (by norm_num)]
    change (2 : ℝ) ^ ((1 : ℕ) : ℝ) + (2 : ℝ) ^ ((2 : ℕ) : ℝ) = 6
    rw [Real.rpow_natCast, Real.rpow_natCast]; norm_num
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have dp : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x) (2 ^ x * Real.log 2) x := fun x =>
    (Real.hasStrictDerivAt_const_rpow (by norm_num) x).hasDerivAt
  have cp : Continuous fun x : ℝ => (2 : ℝ) ^ x :=
    continuous_iff_continuousAt.2 fun x => (dp x).continuousAt
  have r3 : rhs (summand 3) 2 = 2 / Real.log 2 + 3 + Real.log 2 / 6 := by
    change (∫ x in (1 : ℝ)..((2 : ℕ) : ℝ), (2 : ℝ) ^ x) +
      ((2 : ℝ) ^ (1 : ℝ) + (2 : ℝ) ^ ((2 : ℕ) : ℝ)) / 2 +
      (deriv (fun x : ℝ => (2 : ℝ) ^ x) ((2 : ℕ) : ℝ) - deriv (fun x : ℝ => (2 : ℝ) ^ x) 1) / 12 = _
    rw [ftc (F := fun x => (2 : ℝ) ^ x / Real.log 2) (fun x => ?_) cp, (dp _).deriv, (dp _).deriv,
      Real.rpow_natCast, Real.rpow_one]
    · field_simp; ring
    · exact ((dp x).div_const _).congr_deriv (by field_simp)
  have near : |rhs (summand 3) 2 - 6.0009| < 0.00005 := by
    have a := Real.log_two_gt_d9
    have b := Real.log_two_lt_d9
    have u : 2 / Real.log 2 < 2.885391 := by rw [div_lt_iff₀ l0]; linarith
    have v : 2.885389 < 2 / Real.log 2 := by rw [lt_div_iff₀ l0]; linarith
    rw [r3, abs_lt]
    constructor <;> linarith
  refine ⟨?_, fun f hf n hn => missing hf n hn, fun k => ?_, fun x => ?_, fun x => ?_,
    fun n hn => ⟨?_, ?_, fun h => ?_⟩, s3, r3, near⟩
  · ext i
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    fin_cases i
    · simpa using h0
    · simpa using h1
    · have : ¬ ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, summand 2 k = rhs (summand 2) n := fun h => by
        have a := h2 2 (by norm_num)
        rw [h 2 (by norm_num)] at a
        norm_num at a
      simpa using this
    · have : ¬ ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, summand 3 k = rhs (summand 3) n := fun h => by
        have a := near
        rw [← h 2 (by norm_num), s3] at a
        norm_num [abs_lt] at a
      simpa using this
  · have := saw_piece (fun _ => 1) k
    simp only [mul_one] at this
    rw [this, intervalIntegral.integral_comp_sub_right (fun x => b₃ x), sub_self,
      add_sub_cancel_left, cubic' 0 (1 / 12) (-1 / 4) (1 / 6) (fun x => by unfold b₃; ring)]
    norm_num
  · change iteratedDeriv 3 (fun x : ℝ => x ^ 2) x = _
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  · change iteratedDeriv 3 (fun x : ℝ => x ^ 3) x = _
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  · rw [h2 n hn, d2, d2]; ring
  · rw [d2, d2]; ring
  · have : (n : ℝ) ≠ 1 := by exact_mod_cast h
    exact div_ne_zero (neg_ne_zero.2 (sub_ne_zero.2 this)) (by norm_num)

/-- `keep-the-average`: the second function has the first one as its slope for all `c` and `d`, and
both have the average `0` from `0` to `1` if and only if `c = 2` and `d = 0`. The two integrals are
`4 - 6 + c` and `1 - 2 + c/2 + d`. With these numbers the functions are `24 b₂` and `24 b₃`, where
`b₂` has the slope `x - 1/2`, `b₃` has the slope `b₂`, and both have the average `0`; `b₂(0) = 1/12`,
and `b₃` is `0` at both ends. -/
theorem keep_the_average :
    (∀ c d : ℝ,
      (∀ x, HasDerivAt (fun x => 4 * x ^ 3 - 6 * x ^ 2 + c * x + d) (12 * x ^ 2 - 12 * x + c) x) ∧
      ∫ x in (0 : ℝ)..1, (12 * x ^ 2 - 12 * x + c) = 4 - 6 + c ∧
      ∫ x in (0 : ℝ)..1, (4 * x ^ 3 - 6 * x ^ 2 + c * x + d) = 1 - 2 + c / 2 + d ∧
      ((∫ x in (0 : ℝ)..1, (12 * x ^ 2 - 12 * x + c) = 0 ∧
        ∫ x in (0 : ℝ)..1, (4 * x ^ 3 - 6 * x ^ 2 + c * x + d) = 0) ↔ c = 2 ∧ d = 0)) ∧
    (∀ x, 12 * x ^ 2 - 12 * x + 2 = 24 * b₂ x ∧ 4 * x ^ 3 - 6 * x ^ 2 + 2 * x + 0 = 24 * b₃ x) ∧
    (∀ x, HasDerivAt b₂ (x - 1 / 2) x ∧ HasDerivAt b₃ (b₂ x) x) ∧
    ∫ x in (0 : ℝ)..1, b₂ x = 0 ∧ ∫ x in (0 : ℝ)..1, b₃ x = 0 ∧
    b₂ 0 = 1 / 12 ∧ b₃ 0 = 0 ∧ b₃ 1 = 0 := by
  refine ⟨fun c d => ?_, fun x => ⟨by unfold b₂; ring, by unfold b₃; ring⟩,
    fun x => ⟨hasDerivAt_b₂ x, hasDerivAt_b₃ x⟩, ?_, ?_, by norm_num [b₂], by norm_num [b₃],
    by norm_num [b₃]⟩
  · have i1 : ∫ x in (0 : ℝ)..1, (12 * x ^ 2 - 12 * x + c) = 4 - 6 + c := by
      rw [cubic' c (-12) 12 0 (fun x => by ring)]; ring
    have i2 : ∫ x in (0 : ℝ)..1, (4 * x ^ 3 - 6 * x ^ 2 + c * x + d) = 1 - 2 + c / 2 + d := by
      rw [cubic' d c (-6) 4 (fun x => by ring)]; ring
    refine ⟨fun x => ?_, i1, i2, ?_⟩
    · exact ((((hasDerivAt_pow 3 x).const_mul 4).fun_sub ((hasDerivAt_pow 2 x).const_mul 6)).fun_add
        ((hasDerivAt_id' x).const_mul c)).add_const d |>.congr_deriv (by push_cast; ring)
    · rw [i1, i2]
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> linarith
      · rintro ⟨rfl, rfl⟩; norm_num
  · rw [cubic' (1 / 12) (-1 / 2) (1 / 2) 0 (fun x => by unfold b₂; ring)]; norm_num
  · rw [cubic' 0 (1 / 12) (-1 / 4) (1 / 6) (fun x => by unfold b₃; ring)]; norm_num

end Arche.Drills.Items.PackOfCards
