import Arche.Lessons.Next.N4Mapping.CompactFilms
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Which pictures move continuously? The pictures `x ↦ φ(x + t)` on an interval and on the whole line,
and integrals that depend on a parameter.
-/

namespace Arche.Lessons.Next.N4Mapping.Films
open Set Filter Topology unitInterval BoundedContinuousFunction

/-- The function `φ_t(x) = φ(x + t)` on `[0,1]`. -/
def onInterval (φ : C(ℝ, ℝ)) (t : ℝ) : C(I, ℝ) := ⟨fun x => φ (x + t), by fun_prop⟩

/-- Step 1: the film `(x, t) ↦ φ(x + t)` is continuous, so the path is. -/
theorem onInterval_continuous (φ : C(ℝ, ℝ)) : Continuous (onInterval φ) :=
  CompactFilms.continuous_iff_film.mpr (show Continuous fun p : I × ℝ => φ (p.1 + p.2) by fun_prop)

/-- The function `φ_t(x) = φ(x + t)` on the whole line, for a bounded `φ`. -/
def onLine (φ : ℝ →ᵇ ℝ) (t : ℝ) : ℝ →ᵇ ℝ := φ.compContinuous ⟨fun x => x + t, by fun_prop⟩

theorem onLine_apply (φ : ℝ →ᵇ ℝ) (t x : ℝ) : onLine φ t x = φ (x + t) := rfl

/-- The distance of `φ_t` and `φ_s` is the least upper bound of all `|φ(x + t) - φ(x + s)|`. -/
theorem onLine_dist (φ : ℝ →ᵇ ℝ) (s t : ℝ) :
    IsLUB (range fun x => |φ (x + t) - φ (x + s)|) (dist (onLine φ t) (onLine φ s)) := by
  refine ⟨?_, fun C hC => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact dist_coe_le_dist (f := onLine φ t) (g := onLine φ s) x
  · have h : ∀ x, |φ (x + t) - φ (x + s)| ≤ C := fun x => hC ⟨x, rfl⟩
    exact (dist_le ((abs_nonneg _).trans (h 0))).mpr h

/-- It is also the least upper bound of all `|φ(u) - φ(v)|` with `u - v = t - s`. -/
theorem same_differences (φ : ℝ → ℝ) (s t : ℝ) :
    range (fun x => |φ (x + t) - φ (x + s)|) = {r | ∃ u v, u - v = t - s ∧ r = |φ u - φ v|} := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x + t, x + s, by ring, rfl⟩
  · rintro ⟨u, v, h, rfl⟩
    exact ⟨v - s, by simp only; rw [show v - s + t = u by linarith, sub_add_cancel]⟩

/-- Step 2: the family is continuous if and only if `φ` is uniformly continuous. -/
theorem onLine_continuous_iff (φ : ℝ →ᵇ ℝ) : Continuous (onLine φ) ↔ UniformContinuous φ := by
  constructor
  · intro h
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp h 0 ε hε
    refine ⟨δ, hδ, fun {u v} huv => ?_⟩
    have close := hd (u - v) (by rwa [dist_zero_right, ← dist_eq_norm])
    have := (dist_coe_le_dist (f := onLine φ (u - v)) (g := onLine φ 0) v).trans_lt close
    rwa [onLine_apply, onLine_apply, add_sub_cancel, add_zero] at this
  · intro h
    rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    refine lt_of_le_of_lt ((dist_le (half_pos hε).le).mpr fun x => ?_) (half_lt_self hε)
    refine (hd ?_).le
    change dist (x + t) (x + s) < δ
    rwa [dist_add_left]

/-- The function `sin(x²)`. -/
noncomputable def sinSq : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x => Real.sin (x ^ 2)) (by fun_prop) 1 fun x => Real.abs_sin_le_one _

/-- The numbers `u = √(2πk + π/2)` and `v = √(2πk)` come close, and the values differ by `1`. -/
theorem sinSq_not_uniform : ¬ UniformContinuous sinSq := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp h 1 one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 / δ) ^ 2)
  have p2 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have a0 : (0 : ℝ) ≤ k * (2 * Real.pi) := by positivity
  set u := √(k * (2 * Real.pi) + Real.pi / 2)
  set v := √(k * (2 * Real.pi))
  have u2 : u ^ 2 = k * (2 * Real.pi) + Real.pi / 2 := Real.sq_sqrt (by positivity)
  have v2 : v ^ 2 = k * (2 * Real.pi) := Real.sq_sqrt a0
  have uv : v ≤ u := Real.sqrt_le_sqrt (by linarith)
  have big : 2 / δ < v := by
    apply Real.lt_sqrt_of_sq_lt
    have : (k : ℝ) ≤ k * (2 * Real.pi) := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    linarith
  have big' : 2 < v * δ := by rwa [div_lt_iff₀ hδ] at big
  have vpos : 0 < v := lt_trans (by positivity) big
  have near : dist u v < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    by_contra c
    push Not at c
    have : u ^ 2 - v ^ 2 = Real.pi / 2 := by rw [u2, v2]; ring
    nlinarith
  have far := hd near
  change dist (Real.sin (u ^ 2)) (Real.sin (v ^ 2)) < 1 at far
  have e1 : Real.sin (u ^ 2) = 1 := by
    rw [u2, add_comm, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have e2 : Real.sin (v ^ 2) = 0 := by
    rw [v2, ← zero_add ((k : ℝ) * (2 * Real.pi)), Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  rw [e1, e2] at far
  norm_num at far

/-- Step 3: the integral of a continuous film is a continuous function of the parameter. -/
theorem integral_continuous {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    ContinuousOn (fun t => ∫ x in (0 : ℝ)..1, g x t) (Icc 0 1) := by
  have film : Continuous fun p : I × I => g p.1 p.2 :=
    hg.comp_continuous (f := fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))) (by fun_prop)
      fun p => ⟨p.1.2, p.2.2⟩
  let a : I → C(I, ℝ) := fun t => ⟨fun x => g x t, film.comp (by fun_prop : Continuous fun x => (x, t))⟩
  have path : Continuous a := CompactFilms.continuous_iff_film.mpr film
  have integrable : ∀ t : I, IntervalIntegrable (fun x => g x t) MeasureTheory.volume 0 1 :=
    fun t => ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_iff_continuous_domRestrict.mpr (a t).continuous)
  rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
  intro s ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp path s ε hε
  refine ⟨δ, hδ, fun t ht => lt_of_le_of_lt ?_ (hd t ht)⟩
  -- the integrals differ by at most the greatest distance
  change dist (∫ x in (0 : ℝ)..1, g x t) (∫ x in (0 : ℝ)..1, g x s) ≤ _
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (integrable t) (integrable s)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := dist (a t) (a s))
    fun x hx => ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at hx
  exact ContinuousMap.dist_apply_le_dist (f := a t) (g := a s) (⟨x, hx.1.le, hx.2⟩ : I)

/-- The film `(x / t²) e^(-x/t)` for `t > 0`, and `0` for `t = 0`. -/
noncomputable def wedge (x t : ℝ) : ℝ := if t = 0 then 0 else x / t ^ 2 * Real.exp (-(x / t))

theorem wedge_continuous_left (t : ℝ) : Continuous fun x => wedge x t := by
  unfold wedge; split_ifs <;> fun_prop

/-- For fixed `x ≥ 0` the values tend to `0` for `t → 0`. -/
theorem wedge_continuous_right {x : ℝ} (hx : 0 ≤ x) : ContinuousOn (wedge x) (Icc 0 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · have : wedge 0 = fun _ => 0 := by funext t; simp [wedge]
    rw [this]; exact continuousOn_const
  intro t ht
  rcases ht.1.eq_or_lt with rfl | pos
  · have lim : Tendsto (fun t : ℝ => 1 / x * ((x * t⁻¹) ^ 2 * Real.exp (-(x * t⁻¹)))) (𝓝[>] 0)
        (𝓝 (1 / x * 0)) :=
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop hx))).const_mul (1 / x)
    rw [mul_zero] at lim
    have h : Tendsto (wedge x) (𝓝[>] 0) (𝓝 0) := by
      refine lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := (mem_Ioi.mp ht).ne'
      rw [wedge, ite_eq_right ht, ← div_eq_mul_inv]
      field_simp
    have e : wedge x 0 = 0 := by simp [wedge]
    have w : ContinuousWithinAt (wedge x) (Ioi 0) 0 := by rwa [ContinuousWithinAt, e]
    refine (continuousWithinAt_insert_self.mpr w).mono fun s hs => ?_
    rcases hs.1.eq_or_lt with rfl | h
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ h
  · refine ContinuousAt.continuousWithinAt ?_
    have c : ContinuousAt (fun t => x / t ^ 2 * Real.exp (-(x / t))) t := by
      have : t ^ 2 ≠ 0 := by positivity
      fun_prop (disch := first | assumption | exact pos.ne')
    refine c.congr ?_
    filter_upwards [lt_mem_nhds pos] with s hs
    rw [wedge, ite_eq_right hs.ne']

/-- The integral, by the primitive function `-(1 + x/t) e^(-x/t)`. -/
theorem wedge_integral {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, wedge x t = 1 - (1 + 1 / t) * Real.exp (-(1 / t)) := by
  have d : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => -((1 + x / t) * Real.exp (-(x / t)))) (wedge x t) x := by
    intro x _
    have h1 : HasDerivAt (fun x => x / t) (1 / t) x := (hasDerivAt_id x).div_const t
    have h := ((h1.const_add 1).mul h1.neg.exp).neg
    refine h.congr_deriv ?_
    rw [wedge, ite_eq_right ht.ne']
    simp only [Pi.neg_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((wedge_continuous_left t).intervalIntegrable 0 1)]
  simp
  ring

/-- The integrals tend to `1`. -/
theorem wedge_limit : Tendsto (fun t => ∫ x in (0 : ℝ)..1, wedge x t) (𝓝[>] 0) (𝓝 1) := by
  have a := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have b := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have h := (a.add b).const_sub 1
  rw [add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [wedge_integral ht]
  simp only [Function.comp_apply, pow_zero, pow_one, one_div]
  ring

theorem wedge_not_continuous :
    ¬ ContinuousOn (fun t => ∫ x in (0 : ℝ)..1, wedge x t) (Icc 0 1) := by
  intro h
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  have m : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one' ℝ)]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have := tendsto_nhds_unique (h0.mono_left m) wedge_limit
  simp [wedge] at this

/-- Certifies `x.top.mapping.films.solution`. -/
theorem solution :
    -- (a)
    (∀ φ : C(ℝ, ℝ), Continuous (onInterval φ) ∧ ∀ s t, IsGreatest
      (range fun x : I => |φ (x + t) - φ (x + s)|) (dist (onInterval φ t) (onInterval φ s))) ∧
    -- (b)
    (∀ φ : ℝ →ᵇ ℝ, (∀ s t, IsLUB (range fun x => |φ (x + t) - φ (x + s)|)
        (dist (onLine φ t) (onLine φ s))) ∧
      (Continuous (onLine φ) ↔ UniformContinuous φ)) ∧
    ((∀ x, sinSq x = Real.sin (x ^ 2)) ∧ ¬ Continuous (onLine sinSq)) ∧
    -- (c)
    (∀ g : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) →
      ContinuousOn (fun t => ∫ x in (0 : ℝ)..1, g x t) (Icc 0 1)) ∧
    ((∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x => wedge x t) (Icc 0 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t => wedge x t) (Icc 0 1)) ∧
      (∀ t > 0, ∫ x in (0 : ℝ)..1, wedge x t = 1 - (1 + 1 / t) * Real.exp (-(1 / t))) ∧
      ∫ x in (0 : ℝ)..1, wedge x 0 = 0 ∧
      Tendsto (fun t => ∫ x in (0 : ℝ)..1, wedge x t) (𝓝[>] 0) (𝓝 1) ∧
      ¬ ContinuousOn (fun t => ∫ x in (0 : ℝ)..1, wedge x t) (Icc 0 1)) :=
  ⟨fun φ => ⟨onInterval_continuous φ, fun s t =>
      CompactFilms.dist_greatest (onInterval φ t) (onInterval φ s)⟩,
    fun φ => ⟨onLine_dist φ, onLine_continuous_iff φ⟩,
    ⟨fun _ => rfl, fun h => sinSq_not_uniform ((onLine_continuous_iff _).mp h)⟩,
    fun _ => integral_continuous,
    fun t _ => (wedge_continuous_left t).continuousOn, fun _ hx => wedge_continuous_right hx.1,
    fun _ => wedge_integral, by simp [wedge], wedge_limit, wedge_not_continuous⟩

end Arche.Lessons.Next.N4Mapping.Films
