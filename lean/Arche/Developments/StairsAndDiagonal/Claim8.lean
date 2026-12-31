import Arche.Developments.StairsAndDiagonal.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Arche.Developments.StairsAndDiagonal.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.exchange.derivative.stairs-and-diagonal`: part 3 of the
problem "The length of a limit", with the two facts that the problem allows. The length `L f` is
the integral of `√(1 + f'(x)²)` over `[0, 1]`, see `Basic.lean`.
-/

/-- The length of the chord from `(u, f u)` to `(v, f v)`. -/
noncomputable def chord (f : ℝ → ℝ) (u v : ℝ) : ℝ := √((v - u) ^ 2 + (f v - f u) ^ 2)

/-- The places `u 0 ≤ u 1 ≤ ⋯ ≤ u n` of the corners of a way in `n` chords, from `0` to `1`. -/
structure IsWay (n : ℕ) (u : ℕ → ℝ) : Prop where
  start : u 0 = 0
  finish : u n = 1
  step : ∀ i < n, u i ≤ u (i + 1)

/-- The length of the way in chords along the graph of `f` with corners at the places `u i`. -/
noncomputable def chords (f : ℝ → ℝ) (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, chord f (u i) (u (i + 1))

theorem IsWay.mem {n : ℕ} {u : ℕ → ℝ} (h : IsWay n u) {i : ℕ} (hi : i ≤ n) :
    u i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · induction i with
    | zero => exact h.start.ge
    | succ i ih => exact (ih (by omega)).trans (h.step i (by omega))
  · induction hi using Nat.decreasingInduction with
    | self => exact h.finish.le
    | of_succ i hi ih => exact (h.step i hi).trans ih

variable {f : ℝ → ℝ}

/-- The height grows by the integral of the slope. -/
theorem growth (hf : HasContinuousSlope f) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ x in u..v, slope f x = f v - f u :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (hf.1.continuousOn.mono (Icc_subset_Icc hu hv))
    (fun _ hx => hf.hasDerivAt ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩)
    (integrable hf.2 hu huv hv)

/-- The first fact: a chord is at most as long as the curve over it. For the direction `(c, s)` of
the chord, `c + s f'(x) ≤ √(1 + f'(x)²)`; integrate this. -/
theorem chord_le (hf : HasContinuousSlope f) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    chord f u v ≤ ∫ x in u..v, √(1 + slope f x ^ 2) := by
  have nn : 0 ≤ chord f u v := Real.sqrt_nonneg _
  have sq : chord f u v ^ 2 = (v - u) ^ 2 + (f v - f u) ^ 2 := Real.sq_sqrt (by positivity)
  rcases nn.eq_or_lt with h | pos
  · rw [← h]
    exact intervalIntegral.integral_nonneg huv fun x _ => Real.sqrt_nonneg _
  have is := integrable hf.2 hu huv hv
  have e : ∫ x in u..v, ((v - u) / chord f u v + (f v - f u) / chord f u v * slope f x)
      = chord f u v := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (is.const_mul _),
      intervalIntegral.integral_const_mul, growth hf hu huv hv, intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp
    linarith
  rw [← e]
  refine intervalIntegral.integral_mono_on huv (intervalIntegrable_const.add (is.const_mul _))
    (integrable hf.speed hu huv hv) fun x _ => Real.le_sqrt_of_sq_le ?_
  have unit : ((v - u) / chord f u v) ^ 2 + ((f v - f u) / chord f u v) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← sq, div_self (by positivity)]
  nlinarith [sq_nonneg ((v - u) / chord f u v * slope f x - (f v - f u) / chord f u v)]

/-- The length of the graph is the sum of the lengths of its parts. -/
theorem sum_parts (hf : HasContinuousSlope f) {n : ℕ} {u : ℕ → ℝ} (hu : IsWay n u) :
    ∑ i ∈ Finset.range n, ∫ x in u i..u (i + 1), √(1 + slope f x ^ 2) = L f := by
  rw [intervalIntegral.sum_integral_adjacent_intervals fun i hi => integrable hf.speed
    (hu.mem hi.le).1 (hu.step i hi) (hu.mem hi).2, hu.start, hu.finish, L]

/-- So no way in chords is longer than the graph. -/
theorem chords_le (hf : HasContinuousSlope f) {n : ℕ} {u : ℕ → ℝ} (hu : IsWay n u) :
    chords f n u ≤ L f := by
  rw [← sum_parts hf hu]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  exact chord_le hf (hu.mem hi.le).1 (hu.step i hi) (hu.mem hi).2

/-- If the speed changes on `[u, v]` by at most `ε`, the curve over `[u, v]` is longer than its
chord by at most `ε (v - u)`: the chord is `v - u` times the speed at some point. -/
theorem le_chord (hf : HasContinuousSlope f) {u v ε : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (h : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, √(1 + slope f x ^ 2) ≤ √(1 + slope f y ^ 2) + ε) :
    ∫ x in u..v, √(1 + slope f x ^ 2) ≤ chord f u v + ε * (v - u) := by
  obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope f (slope f) huv
    (hf.1.continuousOn.mono (Icc_subset_Icc hu hv))
    fun x hx => hf.hasDerivAt ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩
  have pos : 0 < v - u := sub_pos.2 huv
  have c : chord f u v = √(1 + slope f y ^ 2) * (v - u) := by
    rw [chord, e, ← Real.sqrt_sq pos.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq pos.le]
    congr 1
    field_simp
  have m := intervalIntegral.integral_mono_on huv.le (integrable hf.speed hu huv.le hv)
    (intervalIntegrable_const (c := √(1 + slope f y ^ 2) + ε))
    fun x hx => h x hx y (Ioo_subset_Icc_self hy)
  rw [intervalIntegral.integral_const, smul_eq_mul] at m
  rw [c]
  linarith

/-- For every `ε > 0` some way in chords has at least the length `L f - ε`: take `n` equal parts. -/
theorem exists_way (hf : HasContinuousSlope f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n u, IsWay n u ∧ L f ≤ chords f n u + ε := by
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.speed) ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have len (i : ℕ) : ((i + 1 : ℕ) : ℝ) / (m + 1) - (i : ℝ) / (m + 1) = 1 / (m + 1) := by
    push_cast; ring
  have pos' : (0 : ℝ) < 1 / (m + 1) := by positivity
  have way : IsWay (m + 1) fun i => (i : ℝ) / (m + 1) :=
    ⟨by simp, by push_cast; exact div_self pos.ne', fun i _ => by linarith [len i]⟩
  refine ⟨m + 1, _, way, ?_⟩
  have parts (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      ∫ x in (i : ℝ) / (m + 1)..((i + 1 : ℕ) : ℝ) / (m + 1), √(1 + slope f x ^ 2)
        ≤ chord f ((i : ℝ) / (m + 1)) (((i + 1 : ℕ) : ℝ) / (m + 1)) + ε * (1 / (m + 1)) := by
    have hi := Finset.mem_range.1 hi
    have a := (way.mem hi.le).1
    have b := (way.mem hi).2
    rw [← len i]
    refine le_chord hf a (by linarith [len i]) b fun x hx y hy => ?_
    have := H x ⟨a.trans hx.1, hx.2.trans b⟩ y ⟨a.trans hy.1, hy.2.trans b⟩ (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, len i])
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  rw [← sum_parts hf way]
  refine (Finset.sum_le_sum parts).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, chords]
  push_cast
  field_simp

/-- The second fact: the length is the least upper bound of the lengths of all ways in chords. -/
theorem length_isLUB (hf : HasContinuousSlope f) :
    IsLUB {l | ∃ n u, IsWay n u ∧ l = chords f n u} (L f) := by
  constructor
  · rintro _ ⟨n, u, hu, rfl⟩
    exact chords_le hf hu
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, u, hu, h⟩ := exists_way hf hε
    linarith [hb ⟨n, u, hu, rfl⟩]

/-- The lengths of the ways in chords with corners at the same places converge. -/
theorem chords_tendsto {g : ℕ → ℝ → ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun k => g k x) atTop (𝓝 (f x))) {n : ℕ} {u : ℕ → ℝ}
    (hu : IsWay n u) : Tendsto (fun k => chords (g k) n u) atTop (𝓝 (chords f n u)) := by
  refine tendsto_finsetSum _ fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  exact ((((h _ (hu.mem hi)).sub (h _ (hu.mem hi.le))).pow 2).const_add _).sqrt

/-- The claim `m8`. -/
theorem certificate :
    -- the two facts that the problem allows
    (∀ f, HasContinuousSlope f → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      chord f u v ≤ ∫ x in u..v, √(1 + slope f x ^ 2)) ∧
    (∀ f, HasContinuousSlope f → IsLUB {l | ∃ n u, IsWay n u ∧ l = chords f n u} (L f)) ∧
    -- if `g k → f` at every point, the ways with corners at the same places converge in length
    (∀ (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun k => g k x) atTop (𝓝 (f x))) →
      ∀ n u, IsWay n u → Tendsto (fun k => chords (g k) n u) atTop (𝓝 (chords f n u))) ∧
    -- the limit is not longer than a common bound of the lengths
    (∀ (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (K : ℝ), (∀ k, HasContinuousSlope (g k)) →
      HasContinuousSlope f →
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun k => g k x) atTop (𝓝 (f x))) →
      (∀ k, L (g k) ≤ K) → L f ≤ K) := by
  refine ⟨fun f hf u v => chord_le hf, fun f hf => length_isLUB hf,
    fun g f h n u hu => chords_tendsto h hu, fun g f K hg hf h hK => ?_⟩
  refine (length_isLUB hf).2 ?_
  rintro _ ⟨n, u, hu, rfl⟩
  exact le_of_tendsto' (chords_tendsto h hu) fun k => (chords_le (hg k) hu).trans (hK k)

end Arche.Developments.StairsAndDiagonal.Claim8
