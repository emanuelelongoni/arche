import Arche.Lessons.Martingales.Families

/-!
# A fair game made from a family

`ξ n i` is the number of children of the member `i` of the generation `n`, and `Z ξ n` the size of the
generation `n`, as in the certificate of `prob.martingales.families`. What is known at the time `n`
are the numbers of children in the generations before `n`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.DyingOut
open MeasureTheory ProbabilityTheory Filter
open Arche.Lessons.Martingales.Families Arche.Lessons.Martingales.FamiliesLaw
open scoped ENNReal Topology

/-- Two children with the chance `a`, and no child with the chance `1 - a`. -/
def kids (a : ℝ) (k : ℕ) : ℝ := if k = 0 then 1 - a else if k = 2 then a else 0

lemma kids_sum (a : ℝ) (g : ℕ → ℝ≥0∞) : ∑' k, g k * ENNReal.ofReal (kids a k) =
    g 0 * ENNReal.ofReal (1 - a) + g 2 * ENNReal.ofReal a := by
  rw [tsum_eq_sum (s := {0, 2}) fun k hk => ?_]
  · simp [kids]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [kids, hk]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℕ → ℕ → Ω → ℕ} {a s : ℝ}

/-- The mean of `s ^ Y` for a sum `Y` of `k` independent numbers, each `0` or `2`. -/
lemma power_mean (C : Children ξ μ (kids a)) (a0 : 0 ≤ a) (a1 : a ≤ 1) (hs : 0 ≤ s) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal s ^ x ∂(κ C.π k) = ENNReal.ofReal (1 - a + a * s ^ 2) ^ k := by
  have one : ∫⁻ x, ENNReal.ofReal s ^ x ∂C.π = ENNReal.ofReal (1 - a + a * s ^ 2) := by
    rw [lintegral_countable']
    simp_rw [C.π_point]
    rw [kids_sum, pow_zero, one_mul, ENNReal.ofReal_add (by linarith) (by positivity),
      ENNReal.ofReal_mul a0, ENNReal.ofReal_pow hs, mul_comm (ENNReal.ofReal s ^ 2)]
  induction k with
  | zero => simp [κ]
  | succ k ih =>
    rw [κ, Measure.lintegral_conv measurable_from_top]
    simp_rw [pow_add]
    simp_rw [lintegral_const_mul _ (measurable_from_top (f := fun x : ℕ => ENNReal.ofReal s ^ x)),
      one]
    rw [lintegral_mul_const _ measurable_from_top, ih, pow_one]

/-- The powers `s ^ Z n`. -/
def game (ξ : ℕ → ℕ → Ω → ℕ) (s : ℝ) (n : ℕ) (ω : Ω) : ℝ := s ^ Z ξ n ω

omit mΩ in
lemma game_mem (hs : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ) (ω : Ω) : game ξ s n ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg hs _, pow_le_one₀ hs h1⟩

lemma game_meas (C : Children ξ μ (kids a)) (n : ℕ) : Measurable[C.gen n] (game ξ s n) :=
  (measurable_from_top (f := fun k : ℕ => s ^ k)).comp (C.Z_gen n)

lemma game_int (C : Children ξ μ (kids a)) (hs : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ) :
    Integrable (game ξ s n) μ :=
  Integrable.of_bound ((game_meas C n).mono (C.gen.le n) le_rfl).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (game_mem hs h1 n ω).1]; exact (game_mem hs h1 n ω).2)

/-- Given the past, `s ^ Z (n + 1)` has the mean `((1 - a) + a s²) ^ Z n`. -/
lemma game_step (C : Children ξ μ (kids a)) (a0 : 0 ≤ a) (a1 : a ≤ 1) (hs : 0 ≤ s) {n : ℕ}
    {A : Set Ω} (hA : MeasurableSet[C.gen n] A) :
    ∫ ω in A, game ξ s (n + 1) ω ∂μ = ∫ ω in A, game ξ (1 - a + a * s ^ 2) n ω ∂μ := by
  have real {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : ∫ ω in A, game ξ t m ω ∂μ =
      (∫⁻ ω in A, ENNReal.ofReal t ^ Z ξ m ω ∂μ).toReal := by
    change ∫ ω in A, t ^ Z ξ m ω ∂μ = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => pow_nonneg ht (Z ξ m ω))
      ((game_meas C m).mono (C.gen.le m) le_rfl).aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_pow ht]
  have h0 : 0 ≤ 1 - a + a * s ^ 2 := add_nonneg (by linarith) (by positivity)
  rw [real hs, real h0, C.transition hA fun x => ENNReal.ofReal s ^ x]
  simp_rw [power_mean C a0 a1 hs]
  rw [C.over_values A fun k => ENNReal.ofReal (1 - a + a * s ^ 2) ^ k]

/-- Step 1. The powers of `s` are a fair game exactly if `s = (1 - a) + a s²`. -/
lemma fair_iff (C : Children ξ μ (kids a)) (a0 : 0 ≤ a) (a1 : a ≤ 1) (hs : 0 ≤ s) (h1 : s ≤ 1) :
    Martingale (game ξ s) C.gen μ ↔ s = 1 - a + a * s ^ 2 := by
  constructor
  · intro h
    -- `k = 1` occurs at the beginning
    have := h.setIntegral_eq (Nat.zero_le 1) MeasurableSet.univ
    rw [game_step C a0 a1 hs MeasurableSet.univ] at this
    simpa [game, Z] using this
  · intro e
    refine martingale_of_setIntegral_eq_succ (fun n => (game_meas C n).stronglyMeasurable)
      (game_int C hs h1) fun n A hA => ?_
    rw [game_step C a0 a1 hs hA, ← e]

/-- Step 2. If `0 < s < 1` and the powers of `s` are a fair game, the family dies out with the
chance `s`. -/
lemma dies (C : Children ξ μ (kids a)) (hs : 0 ≤ s) (h1 : s < 1)
    (h : Martingale (game ξ s) C.gen μ) : μ.real {ω | ∃ n, Z ξ n ω = 0} = s := by
  have alt := (families C.meas C.indep C.prob (by simp [kids])).2.1
  have mE : MeasurableSet {ω | ∃ n, Z ξ n ω = 0} := by
    have : {ω | ∃ n, Z ξ n ω = 0} = ⋃ n, Z ξ n ⁻¹' {0} := by ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun n => C.Z_meas n (measurableSet_singleton 0)
  -- the powers tend to `1` if the family dies out, and to `0` otherwise
  have lim : ∀ᵐ ω ∂μ, Tendsto (fun n => game ξ s n ω) atTop
      (𝓝 ({ω | ∃ n, Z ξ n ω = 0}.indicator 1 ω)) := by
    filter_upwards [alt] with ω hω
    by_cases d : ∃ n, Z ξ n ω = 0
    · obtain ⟨n, hn⟩ := d
      rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ n, Z ξ n ω = 0} from ⟨n, hn⟩)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      simp [game, dead_stays hm hn]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∃ n, Z ξ n ω = 0} from d)]
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one hs h1).comp (hω.resolve_left fun z => d ?_)
      have := z.eventually (eventually_of_mem (isOpen_discrete {0} |>.mem_nhds rfl) fun _ h => h)
      exact this.exists
  have means := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (game_int C hs h1.le n).aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (game_mem hs h1.le n ω).1]; exact (game_mem hs h1.le n ω).2) lim
  rw [integral_indicator_one mE] at means
  refine tendsto_nhds_unique means (tendsto_const_nhds.congr fun n => ?_)
  -- all these means are `s ^ Z 0 = s`
  have := h.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at this
  rw [← this]
  simp [game, Z]

/-- Step 3. If both chances are `1/2`, the size itself is a fair game. -/
lemma size_fair (C : Children ξ μ (kids (1 / 2))) :
    Martingale (fun n ω => (Z ξ n ω : ℝ)) C.gen μ ∧ Children.mean (kids (1 / 2)) = 1 := by
  have m1 : Children.mean (kids (1 / 2)) = 1 := by
    rw [Children.mean, kids_sum, Nat.cast_zero, zero_mul, zero_add, Nat.cast_ofNat,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have real (A : Set Ω) (n : ℕ) : ∫ ω in A, (Z ξ n ω : ℝ) ∂μ =
      (∫⁻ ω in A, (Z ξ n ω : ℝ≥0∞) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => Nat.cast_nonneg _)
      (measurable_from_top.comp (C.Z_meas n)).aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_natCast]
  refine ⟨martingale_of_setIntegral_eq_succ
    (fun n => (measurable_from_top.comp (C.Z_gen n)).stronglyMeasurable) (fun n => ?_)
    fun n A hA => ?_, m1⟩
  · refine ⟨(measurable_from_top.comp (C.Z_meas n)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => Nat.cast_nonneg _)]
    simp_rw [ENNReal.ofReal_natCast]
    rw [C.mean_Z, m1, one_pow]
    exact ENNReal.one_lt_top
  · rw [real, real, C.mean_step hA, m1, one_mul]

/-- x.prob.martingales.dying-out.solution. (a), (b): no child with the chance `1/4` and two children
with the chance `3/4`. (c): both chances are `1/2`. -/
theorem dying_out :
    (∀ C : Children ξ μ (kids (3 / 4)),
      (∀ s : ℝ, 0 < s → s < 1 → (Martingale (fun n ω => s ^ Z ξ n ω) C.gen μ ↔ s = 1 / 3)) ∧
      μ.real {ω | ∃ n, Z ξ n ω = 0} = 1 / 3) ∧
    (∀ C : Children ξ μ (kids (1 / 2)),
      (∀ s : ℝ, 0 < s → s ≤ 1 → (Martingale (fun n ω => s ^ Z ξ n ω) C.gen μ ↔ s = 1)) ∧
      Martingale (fun n ω => (Z ξ n ω : ℝ)) C.gen μ ∧ μ.real {ω | ∃ n, Z ξ n ω = 0} = 1) := by
  refine ⟨fun C => ⟨fun s h0 h1 => (fair_iff C (by norm_num) (by norm_num) h0.le h1.le).trans ?_, ?_⟩,
    fun C => ⟨fun s h0 h1 => (fair_iff C (by norm_num) (by norm_num) h0.le h1).trans ?_,
      (size_fair C).1, ?_⟩⟩
  · constructor
    · intro e
      have : (3 * s - 1) * (s - 1) = 0 := by linear_combination (-4) * e
      rcases mul_eq_zero.mp this with h | h <;> linarith
    · rintro rfl; norm_num
  · refine dies C (by norm_num) (by norm_num) ?_
    exact (fair_iff C (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  · constructor
    · intro e
      have : (s - 1) ^ 2 = 0 := by linear_combination (-2) * e
      linarith [pow_eq_zero_iff two_ne_zero |>.mp this]
    · rintro rfl; norm_num
  · exact (families C.meas C.indep C.prob (by simp [kids])).2.2.1.mpr (size_fair C).2.le

end Arche.Lessons.Next.N12Fair.DyingOut
