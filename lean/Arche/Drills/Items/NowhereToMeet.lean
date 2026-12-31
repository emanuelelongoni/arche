import Arche.Lessons.First.W5Near.MissingFunction
import Arche.Lessons.First.W5Near.SameLimits
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.NowhereToMeet

/-!
Certificates for the drills of `library/drills/dev.ana.near.nested.nowhere-to-meet.yaml`.

A subset `S` of a metric space is complete with the distance of the space if `CompleteSpace S` holds:
every Cauchy sequence of points of `S` has a limit in `S`. Two distances on one set are functions
`d` with `IsDistance d`, as in the certificates of `ana.near.same-limits`.
-/

open Filter Topology Set

universe u

/-! ### Is something missing? -/

/-- A subset of a complete space is complete exactly if it is closed. -/
theorem complete_iff_closed {X : Type*} [MetricSpace X] [CompleteSpace X] (S : Set X) :
    CompleteSpace S ↔ IsClosed S :=
  completeSpace_coe_iff_isComplete.trans
    ⟨fun h => h.isClosed, fun h => h.isComplete⟩

/-- The set of the numbers `1, 1/2, 1/3, …`, and `0`. -/
def fractionsAndZero : Set ℝ := insert 0 {x | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / n}

/-- If a sequence in `fractionsAndZero` converges to a number other than `0`, then from some place on
all its terms are equal to this number. -/
theorem eventually_eq_of_ne_zero {x : ℕ → ℝ} (hx : ∀ n, x n ∈ fractionsAndZero) {p : ℝ}
    (hp : p ≠ 0) (h : Tendsto x atTop (𝓝 p)) : ∀ᶠ n in atTop, x n = p := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / |p|)
  have pos : 0 < |p| := abs_pos.2 hp
  -- the finitely many numbers `0, 1, 1/2, …, 1/M`, without `p` (for `n = 0` Lean has `1/0 = 0`)
  let F : Set ℝ := ((fun n : ℕ => 1 / (n : ℝ)) '' Iic M) \ {p}
  have hF : IsClosed F := (((finite_Iic M).image _).subset sdiff_subset).isClosed
  have h1 : ∀ᶠ n in atTop, x n ∉ F := h.eventually (hF.isOpen_compl.mem_nhds fun h => h.2 rfl)
  have h2 : ∀ᶠ n in atTop, |p| / 2 < |x n| := h.abs.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h1, h2] with n h1 h2
  by_contra hne
  refine h1 ⟨?_, hne⟩
  rcases hx n with h0 | ⟨k, hk, e⟩
  · rw [h0, abs_zero] at h2; linarith
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    refine ⟨k, ?_, e.symm⟩
    rw [e, abs_of_pos (one_div_pos.2 hk'), div_lt_div_iff₀ two_pos hk'] at h2
    have : (k : ℝ) < 2 / |p| := by rw [lt_div_iff₀ pos]; linarith
    exact_mod_cast (this.trans hM).le

/-- Drill `dev.ana.near.nested.nowhere-to-meet/which-are-complete`. With the usual distance the whole
numbers (with or without the negative ones) and the set `{0, 1, 1/2, 1/3, …}` are complete, and the
positive numbers and the irrational numbers are not. Whole numbers closer than `1` are equal, and a
Cauchy sequence of whole numbers is constant from some place on. In the third set a limit other than
`0` is equal to all terms from some place on. `1, 1/2, 1/3, …` are positive and converge to `0`, and
`√2, √2/2, √2/3, …` are irrational and converge to `0`, which is a fraction. -/
theorem which_are_complete :
    (CompleteSpace (range ((↑) : ℤ → ℝ)) ∧ ¬ CompleteSpace {x : ℝ | 0 < x} ∧
      CompleteSpace fractionsAndZero ∧ ¬ CompleteSpace {x : ℝ | Irrational x}) ∧
    CompleteSpace (range ((↑) : ℕ → ℝ)) ∧
    (∀ a b : ℤ, |(a : ℝ) - b| < 1 → a = b) ∧
    (∀ x : ℕ → ℤ, CauchySeq (fun n => (x n : ℝ)) → ∃ N, ∀ n ≥ N, x n = x N) ∧
    (∀ x : ℕ → ℝ, (∀ n, x n ∈ fractionsAndZero) → ∀ p, p ≠ 0 → Tendsto x atTop (𝓝 p) →
      ∀ᶠ n in atTop, x n = p) ∧
    ((∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) ∧ ¬ (0 : ℝ) < 0) ∧
    ((∀ n : ℕ, Irrational (√2 / ((n : ℝ) + 1))) ∧
      Tendsto (fun n : ℕ => √2 / ((n : ℝ) + 1)) atTop (𝓝 0) ∧ ¬ Irrational 0) := by
  have close : ∀ a b : ℤ, |(a : ℝ) - b| < 1 → a = b := fun a b h => by
    have h' : |a - b| < 1 := by exact_mod_cast h
    have := Int.abs_lt_one_iff.1 h'
    omega
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have lim2 : Tendsto (fun n : ℕ => √2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using lim.const_mul √2
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have irr : ∀ n : ℕ, Irrational (√2 / ((n : ℝ) + 1)) := fun n => by
    have := irrational_sqrt_two.div_natCast (Nat.succ_ne_zero n)
    simpa using this
  have h0 : ¬ Irrational (0 : ℝ) := by simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, close, ?_, fun x hx p hp h => eventually_eq_of_ne_zero hx hp h,
    ⟨pos, lim, lt_irrefl _⟩, irr, lim2, h0⟩
  · exact (complete_iff_closed _).2 Int.isClosedEmbedding_coe_real.isClosed_range
  · rw [complete_iff_closed]
    exact fun h => lt_irrefl (0 : ℝ) (h.mem_of_tendsto lim (Eventually.of_forall pos))
  · rw [complete_iff_closed]
    refine IsSeqClosed.isClosed fun x p hx hp => ?_
    by_cases h : p = 0
    · exact Or.inl h
    · obtain ⟨n, hn⟩ := (eventually_eq_of_ne_zero hx h hp).exists
      exact hn ▸ hx n
  · rw [complete_iff_closed]
    exact fun h => h0 (h.mem_of_tendsto lim2 (Eventually.of_forall irr))
  · exact (complete_iff_closed _).2 Nat.isClosedEmbedding_coe_real.isClosed_range
  · intro x hx
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hx 1 one_pos
    exact ⟨N, fun n hn => close _ _ (by simpa only [Real.dist_eq] using hN n hn)⟩

open Arche.Lessons.First.W5Near in
/-- The curve of `xⁿ` for `0 ≤ x ≤ 1`, as a continuous function. -/
def power (n : ℕ) : C(MissingFunction.I, ℝ) where
  toFun x := (x : ℝ) ^ n
  continuous_toFun := by fun_prop

open Arche.Lessons.First.W5Near MissingFunction in
/-- Drill `dev.ana.near.nested.nowhere-to-meet/powers-and-area`. `intNorm (f - g)` is the area
`∫₀¹ |f(x) - g(x)| dx` between two continuous curves. For this distance the curves of `xⁿ` converge to a
continuous curve, namely to the curve `0` and to no other: their area is `1/(n + 1)`. At `1` they all
have the value `1`, and at each other `x` the values go to `0`. So there is no continuous curve to which
the values converge at every `x`. The curve with the value `1` at the point `1` and `0` elsewhere encloses no area. -/
theorem powers_and_area :
    (∃ f : C(I, ℝ), Tendsto (fun n => intNorm (power n - f)) atTop (𝓝 0)) ∧
    (∀ f : C(I, ℝ), Tendsto (fun n => intNorm (power n - f)) atTop (𝓝 0) ↔ f = 0) ∧
    (∀ n, intNorm (power n - 0) = 1 / ((n : ℝ) + 1)) ∧
    ((∀ n, power n 1 = 1) ∧ ∀ x : I, x ≠ 1 → Tendsto (fun n => power n x) atTop (𝓝 0)) ∧
    (¬ ∃ f : C(I, ℝ), ∀ x, Tendsto (fun n => power n x) atTop (𝓝 (f x))) ∧
    ∫ x in (0 : ℝ)..1, |if x = 1 then (1 : ℝ) else 0| = 0 := by
  have area : ∀ n, intNorm (power n - 0) = 1 / ((n : ℝ) + 1) := fun n => by
    have : intNorm (power n - 0) = ∫ x in (0 : ℝ)..1, x ^ n := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      simp only [sub_zero]
      rw [ext_of_mem _ hx]
      exact abs_of_nonneg (pow_nonneg hx.1 n)
    rw [this, integral_pow]; simp
  have lim : Tendsto (fun n => intNorm (power n - 0)) atTop (𝓝 0) := by
    simp only [area]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have at1 : ∀ n, power n 1 = 1 := fun n => by simp [power]
  have below : ∀ x : I, x ≠ 1 → Tendsto (fun n => power n x) atTop (𝓝 0) := fun x hx =>
    tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1
      (lt_of_le_of_ne x.2.2 fun h => hx (Subtype.ext h))
  refine ⟨⟨0, lim⟩, fun f => ⟨fun h => ?_, fun h => h ▸ lim⟩, area, ⟨at1, below⟩, ?_, ?_⟩
  · refine intNorm_isNorm.eq_zero f (le_antisymm ?_ (intNorm_isNorm.nonneg f))
    refine ge_of_tendsto' (by simpa using lim.add h) fun n => ?_
    have := intNorm_isNorm.add_le (power n - 0) (-(power n - f))
    rw [intNorm_neg, show power n - 0 + -(power n - f) = f by abel] at this
    simpa only [sub_zero] using this
  · rintro ⟨f, hf⟩
    have f1 : f 1 = 1 := tendsto_nhds_unique (hf 1) (by simp only [at1]; exact tendsto_const_nhds)
    have f0 : ∀ x : I, x ≠ 1 → f x = 0 := fun x hx => tendsto_nhds_unique (hf x) (below x hx)
    -- the points `1 - 1/(n + 1)` converge to `1`
    have hu : Tendsto (fun n : ℕ => projIcc (0 : ℝ) 1 zero_le_one (1 - 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (projIcc (0 : ℝ) 1 zero_le_one (1 - 0))) :=
      (continuous_projIcc.tendsto _).comp
        (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    have e : projIcc (0 : ℝ) 1 zero_le_one (1 - 0) = 1 := by
      rw [sub_zero]; exact projIcc_right _
    rw [e] at hu
    have h := (f.continuous.tendsto 1).comp hu
    have z : ∀ n : ℕ, f (projIcc (0 : ℝ) 1 zero_le_one (1 - 1 / ((n : ℝ) + 1))) = 0 := fun n => by
      have p : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have q : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      refine f0 _ fun h => ?_
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩] at h
      have := congrArg Subtype.val h
      change 1 - 1 / ((n : ℝ) + 1) = 1 at this
      linarith
    have := tendsto_nhds_unique h (by simp only [Function.comp_def, z]; exact tendsto_const_nhds)
    rw [f1] at this
    exact one_ne_zero this
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    have : ∀ᵐ x : ℝ, x ≠ 1 := by simp [MeasureTheory.ae_iff]
    filter_upwards [this] with x hx _
    simp [hx]

/-! ### Inside the fences -/

/-- If `|p| ≤ 1/n` for all `n ≥ 1`, then `p = 0`. -/
theorem eq_zero_of_le {p : ℝ} (h : ∀ n : ℕ, 1 ≤ n → |p| ≤ 1 / n) : p = 0 := by
  refine abs_nonpos_iff.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => ?_)
  have := h (n + 1) (by omega)
  exact_mod_cast this

/-- The fractions, with the usual distance, are not a complete space. -/
theorem rat_not_complete : ¬ CompleteSpace ℚ := by
  intro h
  have hc : IsClosed (range ((↑) : ℚ → ℝ)) :=
    ((completeSpace_iff_isComplete_range
      Rat.isUniformEmbedding_coe_real.isUniformInducing).1 h).isClosed
  have : √2 ∈ range ((↑) : ℚ → ℝ) := by
    rw [← hc.closure_eq, Rat.denseRange_cast.closure_range]; trivial
  exact irrational_sqrt_two this

/-- The third chain of sets: the fractions `x` with `|x - √2| ≤ 1/n`. -/
def around (n : ℕ) : Set ℚ := {x | |(x : ℝ) - √2| ≤ 1 / n}

/-- Drill `dev.ana.near.nested.nowhere-to-meet/who-is-inside`. The sets are numbered by `n ≥ 1`. Some
point of the space lies in all sets of the first and of the last chain, and none in all sets of the
second and of the third. In the first case the common points are just `0`, in the last just the `x` with
`0 ≤ x ≤ 1`, and there the diameters are `1 + 1/n`. The sets of the second chain are not closed: `0` is
a limit of their points and is missing. For the third chain only `√2` would do, among all real numbers,
and it is not a fraction. Its sets are not empty, lie inside each other, are closed among the fractions
and have diameters of at most `2/n`, but the fractions are not complete. -/
theorem who_is_inside :
    ((∃ p : ℝ, ∀ n : ℕ, 1 ≤ n → p ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1 / n}) ∧
      (¬ ∃ p : ℝ, ∀ n : ℕ, 1 ≤ n → p ∈ {x : ℝ | 0 < x ∧ x < 1 / n}) ∧
      (¬ ∃ p : ℚ, ∀ n : ℕ, 1 ≤ n → p ∈ {x : ℚ | |(x : ℝ) - √2| ≤ 1 / n}) ∧
      (∃ p : ℝ, ∀ n : ℕ, 1 ≤ n → p ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1 + 1 / n})) ∧
    (∀ p : ℝ, (∀ n : ℕ, 1 ≤ n → 0 ≤ p ∧ p ≤ 1 / n) ↔ p = 0) ∧
    ((∀ p : ℝ, (∀ n : ℕ, 1 ≤ n → 0 ≤ p ∧ p ≤ 1 + 1 / n) ↔ 0 ≤ p ∧ p ≤ 1) ∧
      ∀ n : ℕ, 1 ≤ n → Metric.diam {x : ℝ | 0 ≤ x ∧ x ≤ 1 + 1 / n} = 1 + 1 / n) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ IsClosed {x : ℝ | 0 < x ∧ x < 1 / n} ∧
      0 ∈ closure {x : ℝ | 0 < x ∧ x < 1 / n} ∧ 0 ∉ {x : ℝ | 0 < x ∧ x < 1 / n}) ∧
    ((∀ p : ℝ, (∀ n : ℕ, 1 ≤ n → |p - √2| ≤ 1 / n) ↔ p = √2) ∧ Irrational √2) ∧
    ((∀ n : ℕ, 1 ≤ n → (around n).Nonempty ∧ around (n + 1) ⊆ around n ∧ IsClosed (around n) ∧
      ∀ x ∈ around n, ∀ y ∈ around n, dist x y ≤ 2 / n) ∧ ¬ CompleteSpace ℚ) := by
  have frac : ∀ n : ℕ, 0 ≤ 1 / (n : ℝ) := fun n => by positivity
  have first : ∀ p : ℝ, (∀ n : ℕ, 1 ≤ n → 0 ≤ p ∧ p ≤ 1 / n) ↔ p = 0 := fun p =>
    ⟨fun h => eq_zero_of_le fun n hn => by rw [abs_of_nonneg (h n hn).1]; exact (h n hn).2,
      fun h n _ => by rw [h]; exact ⟨le_rfl, frac n⟩⟩
  have third : ∀ p : ℝ, (∀ n : ℕ, 1 ≤ n → |p - √2| ≤ 1 / n) ↔ p = √2 := fun p =>
    ⟨fun h => sub_eq_zero.1 (eq_zero_of_le h), fun h n _ => by simp [h]⟩
  refine ⟨⟨⟨0, (first 0).2 rfl⟩, ?_, ?_, ⟨0, fun n _ => ⟨le_rfl, by linarith [frac n]⟩⟩⟩,
    first, ⟨fun p => ⟨fun h => ⟨(h 1 le_rfl).1, ?_⟩, fun h n _ => ⟨h.1, by linarith [frac n, h.2]⟩⟩,
      fun n _ => ?_⟩, ?_, ⟨third, irrational_sqrt_two⟩, fun n hn => ?_, rat_not_complete⟩
  · rintro ⟨p, h⟩
    have := (first p).1 fun n hn => ⟨(h n hn).1.le, (h n hn).2.le⟩
    exact (h 1 le_rfl).1.ne' this
  · rintro ⟨p, h⟩
    exact irrational_sqrt_two ⟨p, (third p).1 h⟩
  · have l : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at l
    refine ge_of_tendsto' l fun n => ?_
    have := (h (n + 1) (by omega)).2
    exact_mod_cast this
  · have e : {x : ℝ | 0 ≤ x ∧ x ≤ 1 + 1 / n} = Icc 0 (1 + 1 / (n : ℝ)) := rfl
    rw [e, Real.diam_Icc (by linarith [frac n]), sub_zero]
  · intro n hn
    have pos : 0 < 1 / (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    have e : {x : ℝ | 0 < x ∧ x < 1 / n} = Ioo 0 (1 / (n : ℝ)) := rfl
    have m : (0 : ℝ) ∈ closure {x : ℝ | 0 < x ∧ x < 1 / n} := by
      rw [e, closure_Ioo pos.ne]; exact ⟨le_rfl, pos.le⟩
    have nm : (0 : ℝ) ∉ {x : ℝ | 0 < x ∧ x < 1 / n} := fun h => lt_irrefl _ h.1
    exact ⟨fun h => nm (h.closure_eq ▸ m), m, nm⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨?_, fun x hx => ?_, ?_, fun x hx y hy => ?_⟩
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show √2 < √2 + 1 / n by linarith [one_div_pos.2 hn'])
      refine ⟨q, ?_⟩
      change |(q : ℝ) - √2| ≤ 1 / n
      rw [abs_of_pos (by linarith)]; linarith
    · have hx' : |(x : ℝ) - √2| ≤ 1 / ((n + 1 : ℕ) : ℝ) := hx
      refine hx'.trans (one_div_le_one_div_of_le hn' ?_)
      push_cast; linarith
    · exact isClosed_le ((Rat.continuous_coe_real.sub continuous_const).abs) continuous_const
    · have hx' : |(x : ℝ) - √2| ≤ 1 / n := hx
      have hy' : |(y : ℝ) - √2| ≤ 1 / n := hy
      rw [Rat.dist_eq]
      calc |(x : ℝ) - y| ≤ |(x : ℝ) - √2| + |√2 - y| := abs_sub_le _ _ _
        _ ≤ 1 / n + 1 / n := add_le_add hx' (by rwa [abs_sub_comm])
        _ = 2 / n := by ring

/-! ### A walk of finite length -/

/-- A step half as long as `v`, after a turn to the left by a right angle. -/
noncomputable def turn (v : ℝ × ℝ) : ℝ × ℝ := (-(v.2 / 2), v.1 / 2)

/-- The steps of the snail: `5` metres in the direction of `(1, 0)`, and then after each step a turn
to the left by a right angle and a step half as long. -/
noncomputable def crawl : ℕ → ℝ × ℝ
  | 0 => (5, 0)
  | n + 1 => turn (crawl n)

/-- The corner of the way that the snail reaches after `n` steps. -/
noncomputable def corner (n : ℕ) : ℝ × ℝ := ∑ i ∈ Finset.range n, crawl i

/-- The steps of the snail, two at a time. -/
theorem crawl_formula (k : ℕ) : crawl (2 * k) = (5 * (-1 / 4) ^ k, 0) ∧
    crawl (2 * k + 1) = (0, 5 / 2 * (-1 / 4) ^ k) := by
  have next : ∀ k, crawl (2 * k) = (5 * (-1 / 4) ^ k, 0) →
      crawl (2 * k + 1) = (0, 5 / 2 * (-1 / 4) ^ k) := fun k h => by
    rw [crawl, h, turn]; ext <;> simp; ring
  induction k with
  | zero => exact ⟨by simp [crawl], next 0 (by simp [crawl])⟩
  | succ k ih =>
    have h : crawl (2 * (k + 1)) = (5 * (-1 / 4) ^ (k + 1), 0) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, crawl, ih.2, turn]
      ext <;> simp; ring
    exact ⟨h, next _ h⟩

/-- Drill `dev.ana.near.nested.nowhere-to-meet/turn-left`. The corners of the way converge to `(4, 2)`
and to no other point, and so do all points of the way: if `y n` is on the way between the corners `n`
and `n + 1`, then `y n` converges to `(4, 2)`. A turn makes a right angle to the left and halves the length. The step number `n`, counted from `0`, has the length `5/2ⁿ`, and the sum of the lengths is `10`. The first coordinate
changes in every second step, by `5·(-1/4)ᵏ`, with the sum `4`, and the second in the others, by
`5/2·(-1/4)ᵏ`, with the sum `2`. -/
theorem turn_left :
    (∀ p, Tendsto corner atTop (𝓝 p) ↔ p = (4, 2)) ∧
    (∀ y : ℕ → ℝ × ℝ, (∀ n, y n ∈ segment ℝ (corner n) (corner (n + 1))) →
      Tendsto y atTop (𝓝 (4, 2))) ∧
    (∀ v : ℝ × ℝ, v.1 * (turn v).1 + v.2 * (turn v).2 = 0 ∧
      v.1 * (turn v).2 - v.2 * (turn v).1 = (v.1 ^ 2 + v.2 ^ 2) / 2 ∧
      √((turn v).1 ^ 2 + (turn v).2 ^ 2) = √(v.1 ^ 2 + v.2 ^ 2) / 2) ∧
    ((∀ n, √((crawl n).1 ^ 2 + (crawl n).2 ^ 2) = 5 * (1 / 2) ^ n) ∧
      HasSum (fun n : ℕ => (5 : ℝ) * (1 / 2) ^ n) 10) ∧
    (∀ k, crawl (2 * k) = (5 * (-1 / 4) ^ k, 0) ∧ crawl (2 * k + 1) = (0, 5 / 2 * (-1 / 4) ^ k)) ∧
    (HasSum (fun k : ℕ => (5 : ℝ) * (-1 / 4) ^ k) 4 ∧ 5 / (1 + 1 / 4 : ℝ) = 4 ∧
      HasSum (fun k : ℕ => (5 / 2 : ℝ) * (-1 / 4) ^ k) 2 ∧ 5 / 2 / (1 + 1 / 4 : ℝ) = 2) := by
  have half : ∀ v : ℝ × ℝ, √((turn v).1 ^ 2 + (turn v).2 ^ 2) = √(v.1 ^ 2 + v.2 ^ 2) / 2 := by
    intro v
    rw [show (turn v).1 ^ 2 + (turn v).2 ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / 2 ^ 2 by simp only [turn]; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq two_pos.le]
  -- what is left of the way to `(4, 2)`
  let rest : ℕ → ℝ × ℝ := fun n => turn^[n] (4, 2)
  have hrest : ∀ n, rest (n + 1) = turn (rest n) := fun n => Function.iterate_succ_apply' _ _ _
  have add : ∀ v w, turn (v + w) = turn v + turn w := fun v w => by
    simp only [turn]; ext <;> simp <;> ring
  have step : ∀ n, rest n = crawl n + rest (n + 1) := by
    intro n
    induction n with
    | zero => simp only [rest, crawl, turn, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id]; ext <;> norm_num
    | succ n ih => rw [hrest (n + 1), crawl, ← add, ← ih, hrest n]
  have hcorner : ∀ n, corner n = (4, 2) - rest n := by
    intro n
    induction n with
    | zero => simp [corner, rest]
    | succ n ih =>
      have h : corner (n + 1) = corner n + crawl n := Finset.sum_range_succ _ _
      rw [h, ih, step n]; abel
  have small : ∀ n, |(rest n).1| ≤ 4 * (1 / 2) ^ n ∧ |(rest n).2| ≤ 4 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp only [rest, Function.iterate_zero, id]; norm_num
    | succ n ih =>
      rw [hrest, turn, pow_succ]
      simp only [abs_neg, abs_div, abs_two]
      exact ⟨by linarith [ih.2], by linarith [ih.1]⟩
  have geo : Tendsto (fun n : ℕ => (4 : ℝ) * (1 / 2) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 4
  have lim : Tendsto corner atTop (𝓝 (4, 2)) := by
    have : Tendsto rest atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) geo
      rw [Prod.norm_def]
      exact max_le (small n).1 (small n).2
    have e : corner = fun n => (4, 2) - rest n := funext hcorner
    rw [e]
    simpa using this.const_sub ((4, 2) : ℝ × ℝ)
  refine ⟨fun p => ⟨fun h => tendsto_nhds_unique h lim, fun h => h ▸ lim⟩, fun y hy => ?_,
    fun v => ⟨by simp only [turn]; ring, by simp only [turn]; ring, half v⟩, ⟨fun n => ?_, ?_⟩,
    crawl_formula, ?_, by norm_num, ?_, by norm_num⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h := Metric.tendsto_nhds.1 lim ε hε
    filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with n h1 h2
    exact (convex_ball ((4, 2) : ℝ × ℝ) ε).segment_subset (Metric.mem_ball.2 h1)
      (Metric.mem_ball.2 h2) (hy n)
  · induction n with
    | zero => simp [crawl]
    | succ n ih => rw [crawl, half, ih, pow_succ]; ring
  · convert hasSum_geometric_two.mul_left (5 : ℝ) using 1; norm_num
  · convert (hasSum_geometric_of_abs_lt_one (r := (-1 / 4 : ℝ))
      (by rw [abs_lt]; norm_num)).mul_left 5 using 1
    norm_num
  · convert (hasSum_geometric_of_abs_lt_one (r := (-1 / 4 : ℝ))
      (by rw [abs_lt]; norm_num)).mul_left (5 / 2) using 1
    norm_num

section Lengths

variable {V : Type*} [NormedAddCommGroup V]

/-- The walk with the steps `v 1, v 2, v 3, …` converges: the places after `N` steps have a limit. -/
def WalkConverges (v : ℕ → V) : Prop :=
  ∃ s, Tendsto (fun N => ∑ i ∈ Finset.range N, v (i + 1)) atTop (𝓝 s)

/-- In a complete space a walk converges if the lengths of its steps have a finite sum. -/
theorem converges_of_lengths [CompleteSpace V] {v : ℕ → V} {L : ℝ}
    (h : Tendsto (fun N => ∑ i ∈ Finset.range N, ‖v (i + 1)‖) atTop (𝓝 L)) : WalkConverges v := by
  have hs : Summable fun i => ‖v (i + 1)‖ :=
    ((hasSum_iff_tendsto_nat_of_nonneg (fun _ => norm_nonneg _) L).2 h).summable
  exact ⟨_, hs.of_norm.hasSum.tendsto_sum_nat⟩

/-- If the lengths `l 1, l 2, …` have an infinite sum, then the walk with these lengths in the
direction of a vector `u` of length `1` leaves every ball for good, and so does not converge. -/
theorem walk_away [NormedSpace ℝ V] {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n)
    (h : Tendsto (fun N => ∑ i ∈ Finset.range N, l (i + 1)) atTop atTop) {u : V} (hu : ‖u‖ = 1) :
    (∀ n, ‖l n • u‖ = l n) ∧
    Tendsto (fun N => ‖∑ i ∈ Finset.range N, l (i + 1) • u‖) atTop atTop ∧
    ¬ WalkConverges fun n => l n • u := by
  have e : (fun N => ‖∑ i ∈ Finset.range N, l (i + 1) • u‖) =
      fun N => ∑ i ∈ Finset.range N, l (i + 1) := by
    funext N
    rw [← Finset.sum_smul, norm_smul, hu, mul_one, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => hl _)]
  have away : Tendsto (fun N => ‖∑ i ∈ Finset.range N, l (i + 1) • u‖) atTop atTop := e ▸ h
  refine ⟨fun n => by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (hl n)], away, ?_⟩
  rintro ⟨s, hs⟩
  exact not_tendsto_nhds_of_tendsto_atTop away _ hs.norm

end Lengths

/-- Drill `dev.ana.near.nested.nowhere-to-meet/only-the-lengths`, for every complete normed space `V`
over the real numbers. With the lengths of option 0 and of option 2 every walk converges, and so does
every walk for which the lengths have a finite sum. With the lengths of option 1 and of option 3 there
is in every such space, unless it has only the point `0`, a walk that does not converge: if all steps
go in the same direction, the walk leaves every ball for good. The sums of the lengths are `2`,
infinite, `1` and infinite. -/
theorem only_the_lengths {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] :
    ((∀ v : ℕ → V, (∀ n ≥ 1, ‖v n‖ = 1 / 2 ^ (n - 1)) → WalkConverges v) ∧
      (Nontrivial V → ∃ v : ℕ → V, (∀ n ≥ 1, ‖v n‖ = 1 / n) ∧ ¬ WalkConverges v) ∧
      (∀ v : ℕ → V, (∀ n ≥ 1, ‖v n‖ = 1 / (n * (n + 1))) → WalkConverges v) ∧
      (Nontrivial V → ∃ v : ℕ → V, (∀ n ≥ 1, ‖v n‖ = 1 / √n) ∧ ¬ WalkConverges v)) ∧
    (∀ (v : ℕ → V) (L : ℝ), Tendsto (fun N => ∑ i ∈ Finset.range N, ‖v (i + 1)‖) atTop (𝓝 L) →
      WalkConverges v) ∧
    (Tendsto (fun N => ∑ i ∈ Finset.range N, (1 : ℝ) / 2 ^ (i + 1 - 1)) atTop (𝓝 2) ∧
      Tendsto (fun N => ∑ i ∈ Finset.range N, 1 / ((i + 1 : ℕ) : ℝ)) atTop atTop ∧
      Tendsto (fun N => ∑ i ∈ Finset.range N, 1 / (((i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) + 1))) atTop
        (𝓝 1) ∧
      Tendsto (fun N => ∑ i ∈ Finset.range N, 1 / √((i + 1 : ℕ) : ℝ)) atTop atTop) ∧
    (∀ n : ℕ, 1 ≤ n → 1 / ((n : ℝ) * (n + 1)) = 1 / n - 1 / (n + 1)) ∧
    (∀ u : V, ‖u‖ = 1 →
      Tendsto (fun N => ‖∑ i ∈ Finset.range N, (1 / ((i + 1 : ℕ) : ℝ)) • u‖) atTop atTop ∧
      Tendsto (fun N => ‖∑ i ∈ Finset.range N, (1 / √((i + 1 : ℕ) : ℝ)) • u‖) atTop atTop) := by
  have s0 : Tendsto (fun N => ∑ i ∈ Finset.range N, (1 : ℝ) / 2 ^ (i + 1 - 1)) atTop (𝓝 2) := by
    simpa [one_div] using hasSum_geometric_two.tendsto_sum_nat
  have tele : ∀ n : ℕ, 1 ≤ n → 1 / ((n : ℝ) * (n + 1)) = 1 / n - 1 / (n + 1) := fun n hn => by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp; ring
  have s2 : Tendsto (fun N => ∑ i ∈ Finset.range N, 1 / (((i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) + 1)))
      atTop (𝓝 1) := by
    have e : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (((i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) + 1)) =
        1 - 1 / ((N : ℝ) + 1) := fun N => by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih, tele _ (by omega)]; push_cast; ring
    simp only [e]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have shift : ∀ l : ℕ → ℝ, (∀ n, 0 ≤ l n) → ¬ Summable l →
      Tendsto (fun N => ∑ i ∈ Finset.range N, l (i + 1)) atTop atTop := fun l hl h =>
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => hl (n + 1)).1
      fun h' => h ((summable_nat_add_iff 1).1 h')
  have p1 : ∀ n : ℕ, 0 ≤ 1 / (n : ℝ) := fun n => by positivity
  have p3 : ∀ n : ℕ, 0 ≤ 1 / √(n : ℝ) := fun n => by positivity
  have s1 := shift (fun n => 1 / (n : ℝ)) p1 Real.not_summable_one_div_natCast
  have s3 := shift (fun n => 1 / √(n : ℝ)) p3 (by
    simp only [Real.sqrt_eq_rpow]
    rw [Real.summable_one_div_nat_rpow]; norm_num)
  have given : ∀ (l : ℕ → ℝ) (v : ℕ → V) (L : ℝ), (∀ n ≥ 1, ‖v n‖ = l n) →
      Tendsto (fun N => ∑ i ∈ Finset.range N, l (i + 1)) atTop (𝓝 L) → WalkConverges v :=
    fun l v L hv h => converges_of_lengths (L := L) (by
      simpa only [hv _ (Nat.succ_le_succ (Nat.zero_le _))] using h)
  refine ⟨⟨fun v hv => given (fun n => 1 / 2 ^ (n - 1)) v 2 hv s0, fun _ => ?_,
    fun v hv => given (fun n => 1 / ((n : ℝ) * (n + 1))) v 1 hv s2, fun _ => ?_⟩,
    fun v L h => converges_of_lengths h, ⟨s0, s1, s2, s3⟩, tele,
    fun u hu => ⟨(walk_away p1 s1 hu).2.1, (walk_away p3 s3 hu).2.1⟩⟩
  · obtain ⟨u, hu⟩ := exists_norm_eq V zero_le_one
    have := walk_away p1 s1 hu
    exact ⟨_, fun n _ => this.1 n, this.2.2⟩
  · obtain ⟨u, hu⟩ := exists_norm_eq V zero_le_one
    have := walk_away p3 s3 hu
    exact ⟨_, fun n _ => this.1 n, this.2.2⟩

/-! ### Parts of a complete space -/

/-- If a sequence settles and infinitely many of its terms lie in a complete part `A`, then the whole
sequence converges to a point of `A`. -/
theorem limit_in_part {X : Type*} [MetricSpace X] {A : Set X} (hA : CompleteSpace A) {x : ℕ → X}
    (hx : CauchySeq x) (h : ∃ᶠ n in atTop, x n ∈ A) : ∃ p ∈ A, Tendsto x atTop (𝓝 p) := by
  obtain ⟨φ, hφ, hm⟩ := extraction_of_frequently_atTop h
  obtain ⟨p, hp, hl⟩ := cauchySeq_tendsto_of_isComplete (completeSpace_coe_iff_isComplete.1 hA) hm
    (hx.comp_tendsto hφ.tendsto_atTop)
  exact ⟨p, hp, tendsto_nhds_of_cauchySeq_of_subseq hx hφ.tendsto_atTop hl⟩

/-- Drill `dev.ana.near.nested.nowhere-to-meet/which-parts`. If `A` and `B` are complete subsets of a
complete space `X`, then the points in `A` or in `B`, the points in `A` and in `B`, and the points at a
distance of at most `1` from `p` are complete. The points that are not in `A` need not be: on the line
`{0}` is complete, and the rest is not. A sequence in `A` or `B` has infinitely many terms in one of the
two, and if it settles, then the whole sequence converges to a point of that one. The set of the points
at a distance of at most `1` from `p` is closed. -/
theorem which_parts :
    (∀ (X : Type u) [MetricSpace X] [CompleteSpace X] (A B : Set X), CompleteSpace A →
      CompleteSpace B → CompleteSpace (A ∪ B : Set X) ∧ CompleteSpace (A ∩ B : Set X) ∧
        ∀ p : X, CompleteSpace {x : X | dist x p ≤ 1}) ∧
    (¬ ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (A : Set X), CompleteSpace A →
      CompleteSpace {x | x ∉ A}) ∧
    (CompleteSpace ({0} : Set ℝ) ∧ ¬ CompleteSpace {x : ℝ | x ∉ ({0} : Set ℝ)}) ∧
    (∀ (X : Type u) [MetricSpace X] (A B : Set X) (x : ℕ → X), (∀ n, x n ∈ A ∪ B) →
      (∃ᶠ n in atTop, x n ∈ A) ∨ ∃ᶠ n in atTop, x n ∈ B) ∧
    (∀ (X : Type u) [MetricSpace X] (A : Set X), CompleteSpace A → ∀ x : ℕ → X, CauchySeq x →
      (∃ᶠ n in atTop, x n ∈ A) → ∃ p ∈ A, Tendsto x atTop (𝓝 p)) ∧
    (∀ (X : Type u) [MetricSpace X] (p : X), IsClosed {x : X | dist x p ≤ 1}) := by
  have c0 : CompleteSpace ({0} : Set ℝ) := (complete_iff_closed _).2 isClosed_singleton
  have n0 : ¬ CompleteSpace {x : ℝ | x ∉ ({0} : Set ℝ)} := by
    rw [complete_iff_closed]
    intro h
    exact h.mem_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n : ℕ => (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne') rfl
  have cl : ∀ (X : Type u) [MetricSpace X] (p : X), IsClosed {x : X | dist x p ≤ 1} := fun X _ p =>
    isClosed_le (continuous_id.dist continuous_const) continuous_const
  refine ⟨fun X _ _ A B hA hB => ?_, fun h => n0 (h ℝ {0} c0), ⟨c0, n0⟩, fun X _ A B x hx => ?_,
    fun X _ A hA x hx h => limit_in_part hA hx h, cl⟩
  · rw [complete_iff_closed] at hA hB
    exact ⟨(complete_iff_closed _).2 (hA.union hB), (complete_iff_closed _).2 (hA.inter hB),
      fun p => (complete_iff_closed _).2 (isClosed_le (continuous_id.dist continuous_const)
        continuous_const)⟩
  · rw [← frequently_or_distrib]
    exact Frequently.of_forall hx

/-! ### Distance from a wall -/

/-- The plane with the usual length. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The usual length of the vector `(x, y)`. -/
theorem length (x y : ℝ) : ‖(!₂[x, y] : Plane)‖ = √(x ^ 2 + y ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The vector `b₁ = (1, 0)`. -/
noncomputable def b₁ : Plane := !₂[1, 0]
/-- The vector `b₂ = (3, 4)`. -/
noncomputable def b₂ : Plane := !₂[3, 4]

theorem comb_eq (s t : ℝ) : s • b₁ + t • b₂ = !₂[s + 3 * t, 4 * t] := by
  ext i; fin_cases i <;> simp [b₁, b₂] <;> ring

/-- Drill `dev.ana.near.nested.nowhere-to-meet/how-large-a-coordinate`. Among the vectors
`t₁b₁ + t₂b₂` of length at most `8` the largest `|t₁|` is `10` and the largest `|t₂|` is `2`. The
distance of `b₂` from the line of the multiples of `b₁` is `4`, and that of `b₁` from the line of the
multiples of `b₂`, which consists of the points with `4x = 3y`, is `4/5`. So `4|t₂|` and `4/5·|t₁|` are at
most the length of `t₁b₁ + t₂b₂`. A vector of length `8` at a right angle to the line reaches the value. This is so for each of the two
lines, with different vectors. -/
theorem how_large_a_coordinate :
    (IsGreatest {r : ℝ | ∃ t₁ t₂ : ℝ, ‖t₁ • b₁ + t₂ • b₂‖ ≤ 8 ∧ r = |t₁|} 10 ∧
      IsGreatest {r : ℝ | ∃ t₁ t₂ : ℝ, ‖t₁ • b₁ + t₂ • b₂‖ ≤ 8 ∧ r = |t₂|} 2) ∧
    (IsLeast (range fun s : ℝ => ‖b₂ - s • b₁‖) 4 ∧
      IsLeast (range fun s : ℝ => ‖b₁ - s • b₂‖) (4 / 5)) ∧
    (range fun s : ℝ => s • b₂) = {v : Plane | 4 * v 0 = 3 * v 1} ∧
    (∀ t₁ t₂ : ℝ, 4 * |t₂| ≤ ‖t₁ • b₁ + t₂ • b₂‖ ∧ 4 / 5 * |t₁| ≤ ‖t₁ • b₁ + t₂ • b₂‖) ∧
    (∀ t₁ t₂ : ℝ, ‖t₁ • b₁ + t₂ • b₂‖ = 8 →
      (inner ℝ (t₁ • b₁ + t₂ • b₂) b₁ = 0 → |t₂| = 2) ∧
      (inner ℝ (t₁ • b₁ + t₂ • b₂) b₂ = 0 → |t₁| = 10)) := by
  have low : ∀ t₁ t₂ : ℝ, 4 * |t₂| ≤ ‖t₁ • b₁ + t₂ • b₂‖ ∧
      4 / 5 * |t₁| ≤ ‖t₁ • b₁ + t₂ • b₂‖ := fun s t => by
    rw [comb_eq, length]
    constructor <;> refine Real.le_sqrt_of_sq_le ?_ <;> rw [mul_pow, sq_abs]
    · nlinarith [sq_nonneg (s + 3 * t)]
    · nlinarith [sq_nonneg (3 * s + 25 * t)]
  have w1 : ‖(10 : ℝ) • b₁ + (-6 / 5 : ℝ) • b₂‖ = 8 := by
    rw [comb_eq, length, show ((10 : ℝ) + 3 * (-6 / 5)) ^ 2 + (4 * (-6 / 5)) ^ 2 = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have w2 : ‖(-6 : ℝ) • b₁ + (2 : ℝ) • b₂‖ = 8 := by
    rw [comb_eq, length, show ((-6 : ℝ) + 3 * 2) ^ 2 + (4 * 2) ^ 2 = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨⟨⟨⟨10, -6 / 5, w1.le, by norm_num⟩, ?_⟩, ⟨⟨-6, 2, w2.le, by norm_num⟩, ?_⟩⟩,
    ⟨⟨⟨3, ?_⟩, ?_⟩, ⟨⟨3 / 25, ?_⟩, ?_⟩⟩, ?_, low, fun s t h => ?_⟩
  · rintro _ ⟨s, t, h, rfl⟩
    linarith [(low s t).2]
  · rintro _ ⟨s, t, h, rfl⟩
    linarith [(low s t).1]
  · have e : b₂ - (3 : ℝ) • b₁ = (-3 : ℝ) • b₁ + (1 : ℝ) • b₂ := by module
    simp only [e]
    rw [comb_eq, length, show ((-3 : ℝ) + 3 * 1) ^ 2 + (4 * 1) ^ 2 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rintro _ ⟨s, rfl⟩
    have := (low (-s) 1).1
    rw [abs_one, mul_one, show (-s) • b₁ + (1 : ℝ) • b₂ = b₂ - s • b₁ by module] at this
    exact this
  · have e : b₁ - (3 / 25 : ℝ) • b₂ = (1 : ℝ) • b₁ + (-3 / 25 : ℝ) • b₂ := by module
    simp only [e]
    rw [comb_eq, length,
      show ((1 : ℝ) + 3 * (-3 / 25)) ^ 2 + (4 * (-3 / 25)) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rintro _ ⟨s, rfl⟩
    have := (low 1 (-s)).2
    rw [abs_one, mul_one, show (1 : ℝ) • b₁ + (-s) • b₂ = b₁ - s • b₂ by module] at this
    exact this
  · ext v
    constructor
    · rintro ⟨s, rfl⟩
      simp [b₂]; ring
    · intro h
      have h' : 4 * v 0 = 3 * v 1 := h
      refine ⟨v 1 / 4, ?_⟩
      ext i; fin_cases i <;> simp [b₂]; linarith
  · have sq : (s + 3 * t) ^ 2 + (4 * t) ^ 2 = 8 ^ 2 := by
      rw [comb_eq, length] at h
      rw [← h, Real.sq_sqrt (by positivity)]
    rw [comb_eq]
    constructor <;> intro o
    · have o' : s + 3 * t = 0 := by simpa [b₁, PiLp.inner_apply, Fin.sum_univ_two] using o
      rw [o'] at sq
      rw [← abs_two, ← sq_eq_sq_iff_abs_eq_abs]; linarith
    · have o' : 3 * (s + 3 * t) + 4 * (4 * t) = 0 := by
        simpa [b₂, PiLp.inner_apply, Fin.sum_univ_two] using o
      have ht : t = -3 / 25 * s := by linarith
      rw [ht] at sq
      rw [← abs_of_pos (show (0 : ℝ) < 10 by norm_num), ← sq_eq_sq_iff_abs_eq_abs]; linarith

/-! ### For which distance? -/

open Arche.Lessons.First.W5Near.SameLimits

/-- The distance of `f x` and `f y`. For an injective `f` this is a distance on the line. -/
def onImage (f : ℝ → ℝ) (x y : ℝ) : ℝ := |f x - f y|

theorem onImage_distance {f : ℝ → ℝ} (hf : Function.Injective f) : IsDistance (onImage f) where
  nonneg _ _ := abs_nonneg _
  zero_iff _ _ := (abs_eq_zero.trans sub_eq_zero).trans hf.eq_iff
  symm _ _ := abs_sub_comm _ _
  triangle _ _ _ := abs_sub_le _ _ _

theorem lim_onImage {f : ℝ → ℝ} {x : ℕ → ℝ} {p : ℝ} :
    Lim (onImage f) x p ↔ Tendsto (fun n => f (x n)) atTop (𝓝 (f p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Lim, onImage, Real.dist_eq]

theorem cauchy_onImage {f : ℝ → ℝ} {x : ℕ → ℝ} :
    IsCauchy (onImage f) x ↔ CauchySeq fun n => f (x n) := by
  rw [Metric.cauchySeq_iff]
  simp only [IsCauchy, onImage, Real.dist_eq]

/-- For a strictly increasing continuous `f` the distance on the image has the usual limits. -/
theorem onImage_limits {f : ℝ → ℝ} (hm : StrictMono f) (hc : Continuous f) :
    AgreeOnLimits line (onImage f) := by
  intro x p
  have ho : (range f).OrdConnected := (isPreconnected_range hc).ordConnected
  rw [lim_line, lim_onImage]
  exact (hm.isEmbedding_of_ordConnected ho).tendsto_nhds_iff

/-- If the image is the whole line, every Cauchy sequence has a limit. Only this is used of `f`. (That it
is a distance needs an injective `f`, see `onImage_distance`.) -/
theorem onImage_complete {f : ℝ → ℝ} (hf : Function.Surjective f) : Complete (onImage f) := by
  intro x hx
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (cauchy_onImage.1 hx)
  obtain ⟨p, rfl⟩ := hf q
  exact ⟨p, lim_onImage.2 hq⟩

/-- Drill `dev.ana.near.nested.nowhere-to-meet/line-in-other-clothes`. All four are distances on the
real numbers with the usual limits. The real numbers are complete for the first, the third and the last,
and not for the second. The image under `x³` is the whole line, and the image under `2ˣ` consists of the
positive numbers. For the second distance `-1, -2, -3, …` is a Cauchy sequence without a limit. For the
last two distances the Cauchy sequences are the usual ones. -/
theorem line_in_other_clothes :
    (Complete (fun x y : ℝ => |x ^ 3 - y ^ 3|) ∧ ¬ Complete (fun x y : ℝ => |(2 : ℝ) ^ x - 2 ^ y|) ∧
      Complete (fun x y : ℝ => 5 * |x - y|) ∧ Complete (fun x y : ℝ => min |x - y| 1)) ∧
    (∀ d ∈ [fun x y : ℝ => |x ^ 3 - y ^ 3|, fun x y : ℝ => |(2 : ℝ) ^ x - 2 ^ y|,
      fun x y : ℝ => 5 * |x - y|, fun x y : ℝ => min |x - y| 1],
      IsDistance d ∧ AgreeOnLimits line d) ∧
    ((range fun x : ℝ => x ^ 3) = univ ∧ (range fun x : ℝ => (2 : ℝ) ^ x) = {u | 0 < u}) ∧
    (IsCauchy (fun x y : ℝ => |(2 : ℝ) ^ x - 2 ^ y|) (fun n => -((n : ℝ) + 1)) ∧
      ∀ p, ¬ Lim (fun x y : ℝ => |(2 : ℝ) ^ x - 2 ^ y|) (fun n => -((n : ℝ) + 1)) p) ∧
    (∀ x : ℕ → ℝ, (IsCauchy (fun x y : ℝ => 5 * |x - y|) x ↔ IsCauchy line x) ∧
      (IsCauchy (fun x y : ℝ => min |x - y| 1) x ↔ IsCauchy line x)) := by
  have m0 : StrictMono fun x : ℝ => x ^ 3 := (by decide : Odd 3).strictMono_pow
  have c0 : Continuous fun x : ℝ => x ^ 3 := by fun_prop
  have r0 : Function.Surjective fun x : ℝ => x ^ 3 := by
    refine c0.surjective (tendsto_pow_atTop three_ne_zero) ?_
    have := tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (α := ℝ) three_ne_zero).comp tendsto_neg_atBot_atTop)
    refine this.congr fun x => ?_
    simp only [Function.comp_apply]; ring
  have m1 : StrictMono fun x : ℝ => (2 : ℝ) ^ x := Real.strictMono_rpow_of_base_gt_one one_lt_two
  have c1 : Continuous fun x : ℝ => (2 : ℝ) ^ x := Real.continuous_const_rpow two_ne_zero
  have m2 : StrictMono fun x : ℝ => 5 * x := fun x y h => by dsimp only; linarith
  have r2 : Function.Surjective fun x : ℝ => 5 * x := fun y => ⟨y / 5, by ring⟩
  have e2 : (fun x y : ℝ => 5 * |x - y|) = onImage fun x => 5 * x := by
    funext x y
    rw [onImage, ← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 5 by norm_num)]
  have lim : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) + 1))) atTop (𝓝 0) := by
    have e : (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) + 1))) = fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) := by
      funext n
      rw [Real.rpow_neg two_pos.le, one_div, inv_pow]
      exact_mod_cast rfl
    rw [e]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have settles : IsCauchy (onImage fun x : ℝ => (2 : ℝ) ^ x) (fun n => -((n : ℝ) + 1)) :=
    cauchy_onImage.2 lim.cauchySeq
  have nothing : ∀ p, ¬ Lim (onImage fun x : ℝ => (2 : ℝ) ^ x) (fun n => -((n : ℝ) + 1)) p :=
    fun p h => (Real.rpow_pos_of_pos two_pos p).ne (tendsto_nhds_unique lim (lim_onImage.1 h))
  have cut' := same_limits.2 line line_distance
  have same5 : ∀ x : ℕ → ℝ, IsCauchy (fun x y : ℝ => 5 * |x - y|) x ↔ IsCauchy line x := by
    refine fun x => ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
    · obtain ⟨N, hN⟩ := h (5 * ε) (by positivity)
      exact ⟨N, fun m hm n hn => lt_of_mul_lt_mul_left (hN m hm n hn) (by norm_num)⟩
    · obtain ⟨N, hN⟩ := h (ε / 5) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have : |x m - x n| < ε / 5 := hN m hm n hn
      dsimp only
      linarith
  refine ⟨⟨onImage_complete r0, fun h => ?_, e2 ▸ onImage_complete r2, fun x hx => ?_⟩, ?_,
    ⟨r0.range_eq, ?_⟩, ⟨settles, nothing⟩, fun x => ⟨same5 x, (cut'.2.2.1 x).symm⟩⟩
  · obtain ⟨p, hp⟩ := h _ settles
    exact nothing p hp
  · obtain ⟨p, hp⟩ := line_complete x ((cut'.2.2.1 x).2 hx)
    exact ⟨p, (cut'.2.1.1 x p).1 hp⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨onImage_distance m0.injective, onImage_limits m0 c0⟩
    · exact ⟨onImage_distance m1.injective, onImage_limits m1 c1⟩
    · rw [e2]
      exact ⟨onImage_distance m2.injective, onImage_limits m2 (by fun_prop)⟩
    · exact ⟨cut'.1, cut'.2.1.1⟩
  · ext u
    refine ⟨?_, fun hu => ⟨Real.logb 2 u, Real.rpow_logb two_pos (by norm_num) hu⟩⟩
    rintro ⟨x, rfl⟩
    exact Real.rpow_pos_of_pos two_pos x

end Arche.Drills.Items.NowhereToMeet
