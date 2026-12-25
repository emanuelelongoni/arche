import Arche.Developments.WhatFixedPointsKnow.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim13

open Filter Topology

/-!
Certificate for the claim `m13` of `dev.ana.contract.converse.what-fixed-points-know`, stated in the
notes "Enough, not necessary" and "Why all closed subsets?". `Compact` is the definition of the
reading, by sequences, from `Basic`. The plane is `EuclideanSpace ℝ (Fin 2)`, with the usual distance,
and `!₂[x, y]` is the point with the coordinates `x` and `y`.
-/

/-- The curve: the points `(x, sin(1/x))` with `0 < x ≤ 1`. -/
def Curve : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ v = !₂[x, Real.sin (1 / x)]}

theorem mem_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Curve ↔ 0 < v 0 ∧ v 0 ≤ 1 ∧ v 1 = Real.sin (1 / v 0) := by
  constructor
  · rintro ⟨x, h0, h1, rfl⟩
    exact ⟨h0, h1, rfl⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨v 0, h0, h1, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact h

/-- The point of the curve over `x`. -/
noncomputable def pt (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) : Curve :=
  ⟨!₂[x, Real.sin (1 / x)], x, h0, h1, rfl⟩

/-- A coordinate of two points differs by at most their distance. -/
theorem coord_le (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |u i - v i| ≤ dist u v := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (u - v) i

/-- The distance is at most the sum of the differences of the coordinates. -/
theorem dist_le (u v : EuclideanSpace ℝ (Fin 2)) : dist u v ≤ |u 0 - v 0| + |u 1 - v 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  nlinarith [mul_nonneg (abs_nonneg (u 0 - v 0)) (abs_nonneg (u 1 - v 1))]

/-- Two points of the curve are at most `3` apart. -/
theorem dist_le_three (u v : Curve) : dist u v ≤ 3 := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  rw [mem_iff] at hu hv
  refine (dist_le u v).trans ?_
  have a : |u 0 - v 0| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have b : |u 1 - v 1| ≤ 2 := by
    rw [hu.2.2, hv.2.2, abs_le]
    have := Real.neg_one_le_sin (1 / u 0); have := Real.sin_le_one (1 / u 0)
    have := Real.neg_one_le_sin (1 / v 0); have := Real.sin_le_one (1 / v 0)
    constructor <;> linarith
  linarith

/-- The curve hangs together. -/
theorem connected : PreconnectedSpace Curve := by
  let g : Set.Ioc (0 : ℝ) 1 → Curve := fun x => pt x x.2.1 x.2.2
  have cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_subtypeVal
    · exact Real.continuous_sin.comp
        (continuous_const.div continuous_subtypeVal fun x => x.2.1.ne')
  have surj : Function.Surjective g := by
    rintro ⟨_, x, h0, h1, rfl⟩
    exact ⟨⟨x, h0, h1⟩, rfl⟩
  have : PreconnectedSpace (Set.Ioc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Ioc
  exact ⟨surj.range_eq ▸ isPreconnected_range cont⟩

/-- However small `e > 0` is, the curve over `0 < x ≤ e` still takes the heights `1` and `-1`. -/
theorem waves (e : ℝ) (he : 0 < e) : ∃ a b : ℝ, 0 < a ∧ a ≤ e ∧ 0 < b ∧ b ≤ e ∧
    Real.sin (1 / a) = 1 ∧ Real.sin (1 / b) = -1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / e)
  have pi := Real.two_le_pi
  have n0 : (0 : ℝ) < n := (one_div_pos.2 he).trans hn
  have big : ∀ r : ℝ, (n : ℝ) ≤ r → 0 < 1 / r ∧ 1 / r ≤ e := fun r hr =>
    ⟨one_div_pos.2 (n0.trans_le hr), (one_div_le (n0.trans_le hr) he).2 (hn.le.trans hr)⟩
  have h1 := big (Real.pi / 2 + n * (2 * Real.pi)) (by nlinarith)
  have h2 := big (-(Real.pi / 2) + (n + 1 : ℕ) * (2 * Real.pi)) (by push_cast; nlinarith)
  refine ⟨_, _, h1.1, h1.2, h2.1, h2.2, ?_, ?_⟩
  · rw [one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · rw [one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]

/-- The curve is not complete: its points over `1/π, 1/(2π), 1/(3π), …` tend to the origin. -/
theorem not_complete : ¬ CompleteSpace Curve := by
  intro h
  have cl : IsClosed Curve := (completeSpace_coe_iff_isComplete.1 h).isClosed
  have lim : Tendsto (fun n : ℕ => (!₂[1 / (((n + 1 : ℕ) : ℝ) * Real.pi), 0] :
      EuclideanSpace ℝ (Fin 2))) atTop (𝓝 !₂[0, 0]) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    fin_cases i
    · have a : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.pi) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const Real.pi_pos)
      exact a.inv_tendsto_atTop.congr fun n => (one_div _).symm
    · exact tendsto_const_nhds
  have zero : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Curve := by
    refine cl.mem_of_tendsto lim (Eventually.of_forall fun n => ?_)
    have p : 1 ≤ ((n + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast
      nlinarith [Real.two_le_pi, (n.cast_nonneg : (0 : ℝ) ≤ n)]
    refine ⟨_, one_div_pos.2 (one_pos.trans_le p), (div_le_one (one_pos.trans_le p)).2 p, ?_⟩
    rw [one_div_one_div, Real.sin_nat_mul_pi]
  exact lt_irrefl _ ((mem_iff _).1 zero).1

/-- Every contraction of the curve has a fixed point. Otherwise a walk must tend to a point over `0`.
The image of the whole curve under `n` steps hangs together and contains the walk from the place `n` on,
so it contains the curve over some `0 < x ≤ e`, with heights `1` and `-1`. But for large `n` it is
smaller than that. -/
theorem fixed (T : Curve → Curve) (q : ℝ) (h1 : q < 1)
    (h : ∀ u v, dist (T u) (T v) ≤ q * dist u v) : ∃ p, T p = p := by
  -- a larger factor serves as well, so let it not be negative
  wlog h0 : 0 ≤ q generalizing q
  · exact this 0 one_pos (fun u v => (h u v).trans
      (mul_le_mul_of_nonneg_right (not_le.1 h0).le dist_nonneg)) le_rfl
  by_contra no
  have c : ContractingWith ⟨q, h0⟩ T := ⟨h1, LipschitzWith.of_dist_le_mul h⟩
  let s : Curve := pt 1 one_pos le_rfl
  have cau : CauchySeq fun n => T^[n] s :=
    cauchySeq_of_le_geometric q (dist s (T s)) h1 fun n => by
      have := c.toLipschitzWith.dist_iterate_succ_le_geometric s n
      exact this
  have cau' : CauchySeq fun n => ((T^[n] s : Curve) : EuclideanSpace ℝ (Fin 2)) :=
    uniformContinuous_subtypeVal.comp_cauchySeq cau
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete cau'
  have coord : ∀ i : Fin 2, Tendsto (fun n => (T^[n] s : EuclideanSpace ℝ (Fin 2)) i) atTop
      (𝓝 (p i)) := fun i => ((PiLp.continuous_apply 2 _ i).tendsto p).comp hp
  have in' : ∀ n, _ := fun n => (mem_iff _).1 (T^[n] s).2
  -- the limit lies over 0
  have p0 : p 0 = 0 := by
    by_contra hne
    have pos : 0 < p 0 :=
      lt_of_le_of_ne (ge_of_tendsto' (coord 0) fun n => (in' n).1.le) (Ne.symm hne)
    have hs : Tendsto (fun n => Real.sin (1 / (T^[n] s : EuclideanSpace ℝ (Fin 2)) 0)) atTop
        (𝓝 (Real.sin (1 / p 0))) :=
      (Real.continuous_sin.tendsto _).comp (tendsto_const_nhds.div (coord 0) hne)
    have mem : p ∈ Curve := (mem_iff p).2 ⟨pos, le_of_tendsto' (coord 0) fun n => (in' n).2.1,
      tendsto_nhds_unique (coord 1) (hs.congr fun n => ((in' n).2.2).symm)⟩
    have lim : Tendsto (fun n => T^[n] s) atTop (𝓝 ⟨p, mem⟩) := tendsto_subtype_rng.2 hp
    refine no ⟨⟨p, mem⟩, tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).2 lim)⟩
    exact ((c.toLipschitzWith.continuous.tendsto _).comp lim).congr fun n =>
      (Function.iterate_succ_apply' T n s).symm
  -- after n steps everything is close together
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q ^ n * 3 < 2 := by
    have : Tendsto (fun n : ℕ => q ^ n * 3) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const 3
    exact (this.eventually_lt_const (by norm_num)).exists
  have near : ∀ u v, dist (T^[n] u) (T^[n] v) ≤ q ^ n * 3 := fun u v => by
    have := (c.toLipschitzWith.iterate n).dist_le_mul u v
    exact this.trans (mul_le_mul_of_nonneg_left (dist_le_three u v) (by positivity))
  -- but the image contains the whole curve near 0
  let e : ℝ := (T^[n] s : EuclideanSpace ℝ (Fin 2)) 0
  obtain ⟨a, b, a0, ae, b0, be, ha, hb⟩ := waves e (in' n).1
  have reach : ∀ x, 0 < x → x ≤ e → ∃ u, (T^[n] u : EuclideanSpace ℝ (Fin 2)) 0 = x := by
    intro x x0 xe
    have low : ∀ᶠ m in atTop, (T^[m] s : EuclideanSpace ℝ (Fin 2)) 0 < x :=
      (coord 0).eventually_lt_const (by rwa [p0])
    obtain ⟨m, hm, hnm⟩ := (low.and (eventually_ge_atTop n)).exists
    have cont : Continuous fun u : Curve => (T^[n] u : EuclideanSpace ℝ (Fin 2)) 0 :=
      (PiLp.continuous_apply 2 _ 0).comp
        (continuous_subtypeVal.comp (c.toLipschitzWith.continuous.iterate n))
    have := connected
    refine mem_range_of_exists_le_of_exists_ge cont ⟨T^[m - n] s, ?_⟩ ⟨s, xe⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hnm]
    exact hm.le
  obtain ⟨u, hu⟩ := reach a a0 ae
  obtain ⟨v, hv⟩ := reach b b0 be
  have hu1 := ((mem_iff _).1 (T^[n] u).2).2.2
  have hv1 := ((mem_iff _).1 (T^[n] v).2).2.2
  rw [hu, ha] at hu1
  rw [hv, hb] at hv1
  have := (coord_le _ _ 1).trans (near u v)
  rw [hu1, hv1] at this
  norm_num at this
  linarith

/-- The claim `m13`. -/
theorem certificate :
    -- (a) any two different points have the distance 1
    (∀ (X : Type*) [MetricSpace X] [Nonempty X], (∀ x y : X, x ≠ y → dist x y = 1) →
      (∀ T : X → X, (∀ x y, x ≠ y → dist (T x) (T y) < dist x y) →
        ∃ c, (∀ x, T x = c) ∧ T c = c) ∧
      (Infinite X → ¬ Compact X)) ∧
    -- (b) the curve
    (¬ CompleteSpace Curve ∧
      ∀ T : Curve → Curve, (∃ q < 1, ∀ u v, dist (T u) (T v) ≤ q * dist u v) → ∃ p, T p = p) := by
  refine ⟨fun X _ _ one => ⟨fun T hT => ?_, fun _ hK => ?_⟩, not_complete,
    fun T ⟨q, h1, h⟩ => fixed T q h1 h⟩
  · obtain ⟨o⟩ := ‹Nonempty X›
    have const : ∀ x, T x = T o := fun x => by
      by_contra hne
      have hx : x ≠ o := fun e => hne (e ▸ rfl)
      have := hT x o hx
      rw [one _ _ hx, one _ _ hne] at this
      exact lt_irrefl _ this
    exact ⟨T o, const, const _⟩
  · obtain ⟨p, φ, hφ, hp⟩ := hK (Infinite.natEmbedding X)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hp (1 / 2) (by norm_num)
    have a := hN N le_rfl
    have b := hN (N + 1) (Nat.le_succ N)
    have ne : (Infinite.natEmbedding X ∘ φ) N ≠ (Infinite.natEmbedding X ∘ φ) (N + 1) := fun e =>
      (hφ (Nat.lt_succ_self N)).ne ((Infinite.natEmbedding X).injective e)
    have := dist_triangle_right ((Infinite.natEmbedding X ∘ φ) N)
      ((Infinite.natEmbedding X ∘ φ) (N + 1)) p
    rw [one _ _ ne] at this
    linarith

end Arche.Developments.WhatFixedPointsKnow.Claim13
