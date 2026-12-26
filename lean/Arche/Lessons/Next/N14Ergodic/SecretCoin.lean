import Arche.Lessons.Next.N14Ergodic.Coins

/-! A mixture of two ergodic weights is not ergodic, and an ergodic weight is no mixture. A coin that is
chosen in secret shows itself in the share of the ones. -/

open MeasureTheory Set Function Filter
open scoped Topology ENNReal

namespace Arche.Lessons.Next.N14Ergodic.SecretCoin

open Stretching Strangers Coins Arche.Lessons.Next.N14Return.Throws

variable {X : Type*} [MeasurableSpace X] {T : X → X}

/-- The weight `λ = ½(ν₁ + ν₂)`. -/
noncomputable def half (ν₁ ν₂ : Measure X) : Measure X := (1 / 2 : ℝ≥0∞) • (ν₁ + ν₂)

lemma half_apply (ν₁ ν₂ : Measure X) (A : Set X) : half ν₁ ν₂ A = 1 / 2 * ν₁ A + 1 / 2 * ν₂ A := by
  simp [half]

lemma ae_half {ν₁ ν₂ : Measure X} {p : X → Prop} (h1 : ∀ᵐ x ∂ν₁, p x) (h2 : ∀ᵐ x ∂ν₂, p x) :
    ∀ᵐ x ∂(half ν₁ ν₂), p x := by
  rw [ae_iff] at *
  rw [half_apply, h1, h2]
  simp

/-! ### Step 1 -/

/-- `λ(T⁻¹(A)) = ½ν₁(T⁻¹(A)) + ½ν₂(T⁻¹(A)) = λ(A)`. -/
lemma half_preserves {ν₁ ν₂ : Measure X} (h1 : MeasurePreserving T ν₁ ν₁)
    (h2 : MeasurePreserving T ν₂ ν₂) : MeasurePreserving T (half ν₁ ν₂) (half ν₁ ν₂) := by
  refine ⟨h1.measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply h1.measurable hA, half_apply, half_apply,
    h1.measure_preimage hA.nullMeasurableSet, h2.measure_preimage hA.nullMeasurableSet]

/-- The set `E` of the strangers has `λ(E) = ½`, and on it the share tends to `ν₁(A)`, outside it to
`ν₂(A)`. -/
lemma parts {ν₁ ν₂ : Measure X} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (hne : ν₁ ≠ ν₂)
    (h1 : MeasurePreserving T ν₁ ν₁) (h2 : MeasurePreserving T ν₂ ν₂) (e1 : ZeroOne T ν₁)
    (e2 : ZeroOne T ν₂) :
    ∃ E : Set X, MeasurableSet E ∧ T ⁻¹' E = E ∧ half ν₁ ν₂ E = 1 / 2 ∧ half ν₁ ν₂ Eᶜ = 1 / 2 ∧
      ∀ A, MeasurableSet A → ∀ᵐ x ∂(half ν₁ ν₂),
        (x ∈ E → x ∈ shareSet T A (ν₁.real A)) ∧ (x ∉ E → x ∈ shareSet T A (ν₂.real A)) := by
  obtain ⟨E, hE, inv, u, z⟩ := strangers hne h1.measurable h1 h2 e1 e2
  have u' : ν₁ Eᶜ = 0 := (prob_compl_eq_zero_iff hE).2 u
  have z' : ν₂ Eᶜ = 1 := (prob_compl_eq_one_iff hE).2 z
  refine ⟨E, hE, inv, by rw [half_apply, u, z]; simp, by rw [half_apply, u', z']; simp,
    fun A hA => ae_half ?_ ?_⟩
  · filter_upwards [share_tendsto h1 e1 hA, measure_eq_zero_iff_ae_notMem.1 u'] with x hx hn
    exact ⟨fun _ => hx, fun h => absurd h hn⟩
  · filter_upwards [share_tendsto h2 e2 hA, measure_eq_zero_iff_ae_notMem.1 z] with x hx hn
    exact ⟨fun h => absurd h hn, fun _ => hx⟩

/-- `T` is not ergodic for a weight with an invariant set of the weight `½`. -/
lemma not_ergodic {ν : Measure X} {E : Set X} (hE : MeasurableSet E) (inv : T ⁻¹' E = E)
    (h : ν E = 1 / 2) : ¬ ZeroOne T ν := by
  intro z
  rcases z E hE inv with q | q <;> rw [h] at q
  · simp at q
  · have := congrArg ENNReal.toReal q
    norm_num at this

/-! ### Step 2 -/

/-- The coin that shows `1` with the chance `⅓`. -/
noncomputable def third : Ioo (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩

/-- The coin that shows `1` with the chance `⅔`. -/
noncomputable def twoThirds : Ioo (0 : ℝ) 1 := ⟨2 / 3, by norm_num, by norm_num⟩

/-- The law of the tosses of the hidden coin: a fair toss chooses the coin, which is then tossed for
ever. -/
noncomputable def hidden : Measure Row :=
  (coin fair).bind fun c => if c = 0 then μ third else μ twoThirds

/-- The hidden coin has the law `½(μ_{1/3} + μ_{2/3})`. -/
lemma hidden_eq : hidden = half (μ third) (μ twoThirds) := by
  refine Measure.ext fun A hA => ?_
  have h : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [hidden, Measure.bind_apply hA (measurable_of_finite _).aemeasurable, half_apply, coin,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac, show (1 : ℝ) - fair = 1 / 2 by norm_num [fair], show (fair : ℝ) = 1 / 2 from rfl, h]
  simp [add_comm]

/-- At each time the coin `p` shows `1` with the chance `p`. -/
lemma at_time (p : Ioo (0 : ℝ) 1) (i : ℕ) : μ p {x | x i = 1} = ENNReal.ofReal p := by
  have e : ({x | x i = 1} : Set Row) = shift^[i] ⁻¹' {x | x 0 = 1} := by
    ext x
    simp [shift_iterate]
  rw [e, ((shift_preserves (coin p)).iterate i).measure_preimage measurableSet_first.nullMeasurableSet,
    ← ofReal_measureReal, first_one]

lemma hidden_time (i : ℕ) : hidden {x | x i = 1} = 1 / 2 := by
  rw [hidden_eq, half_apply, at_time, at_time, ← mul_add,
    ← ENNReal.ofReal_add third.2.1.le twoThirds.2.1.le,
    show (third : ℝ) + twoThirds = 1 by norm_num [third, twoThirds]]
  simp

lemma coins_ne : μ third ≠ μ twoThirds := fun h => by
  have := first_one third
  rw [h, first_one] at this
  norm_num [third, twoThirds] at this

/-- The share of the ones tends to `⅓` with the chance `½`, to `⅔` with the chance `½`, and to every
other number with the chance `0`: the first step with the set of the rows with `x₀ = 1`. -/
lemma hidden_share : hidden (E (1 / 3)) = 1 / 2 ∧ hidden (E (2 / 3)) = 1 / 2 ∧
    ∀ l : ℝ, l ≠ 1 / 3 → l ≠ 2 / 3 → hidden (E l) = 0 := by
  obtain ⟨F, -, -, h1, h2, h⟩ := parts coins_ne (shift_preserves _) (shift_preserves _)
    (ergodic third) (ergodic twoThirds)
  have h := h _ measurableSet_first
  rw [first_one, first_one, ← E_eq, ← E_eq, ← hidden_eq] at h
  rw [← hidden_eq] at h1 h2
  change ∀ᵐ x ∂hidden, (x ∈ F → x ∈ E (1 / 3)) ∧ (x ∉ F → x ∈ E (2 / 3)) at h
  have d : Disjoint (E (1 / 3)) (E (2 / 3)) := apart (by norm_num)
  refine ⟨h1 ▸ measure_congr ?_, h2 ▸ measure_congr ?_, fun l l1 l2 =>
    measure_eq_zero_iff_ae_notMem.2 ?_⟩
  · filter_upwards [h] with x hx
    refine ⟨fun q => ?_, hx.1⟩
    by_contra n
    exact disjoint_left.1 d q (hx.2 n)
  · filter_upwards [h] with x hx
    exact ⟨fun q n => disjoint_left.1 d (hx.1 n) q, hx.2⟩
  · filter_upwards [h] with x hx q
    by_cases n : x ∈ F
    · exact disjoint_left.1 (apart l1) q (hx.1 n)
    · exact disjoint_left.1 (apart l2) q (hx.2 n)

/-- The remark: each finite word has a positive chance for each coin. -/
lemma word_pos (p : Ioo (0 : ℝ) 1) {m : ℕ} (w : Fin m → Fin 2) : 0 < (μ p).real (piece w) := by
  rw [word]
  have := p.2.1
  have : (0 : ℝ) < 1 - p := by linarith [p.2.2]
  positivity

/-! ### Step 3 -/

/-- `∫ aₙ/n dν = ν(A)` for every `n ≥ 1`, since `T` preserves `ν`. -/
lemma integral_share {ν : Measure X} [IsProbabilityMeasure ν] (h : MeasurePreserving T ν ν)
    {A : Set X} (hA : MeasurableSet A) {n : ℕ} (hn : 1 ≤ n) : ∫ x, share T A n x ∂ν = ν.real A := by
  have e (i : ℕ) (x : X) : A.indicator (fun _ => (1 : ℝ)) (T^[i] x) =
      (T^[i] ⁻¹' A).indicator (fun _ => 1) x := rfl
  have m (i : ℕ) : MeasurableSet (T^[i] ⁻¹' A) := h.measurable.iterate i hA
  have one (i : ℕ) : ∫ x, (T^[i] ⁻¹' A).indicator (fun _ => (1 : ℝ)) x ∂ν = ν.real A := by
    rw [integral_indicator_const _ (m i), smul_eq_mul, mul_one, Measure.real,
      (h.iterate i).measure_preimage hA.nullMeasurableSet, Measure.real]
  have n0 : (n : ℝ) ≠ 0 := by positivity
  simp only [Strangers.share, Arche.Lessons.Ergodic.Birkhoff.mean, birkhoffSum, e]
  rw [integral_div, integral_finsetSum _ fun i _ => (integrable_const _).indicator (m i)]
  simp only [one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

omit [MeasurableSpace X] in
lemma share_le (A : Set X) (n : ℕ) (x : X) : ‖share T A n x‖ ≤ 1 := by
  classical
  rw [share_eq, Real.norm_of_nonneg (by positivity)]
  refine div_le_one_of_le₀ ?_ n.cast_nonneg
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- If `c ν ≤ μ` with `c > 0`, `T` preserves both and is ergodic for `μ`, then the means of the share for
the weight `ν` tend to `μ(A)`, and `ν = μ`. -/
lemma part {ρ ν : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : MeasurePreserving T ρ ρ) (e : ZeroOne T ρ) (hν : MeasurePreserving T ν ν) {c : ℝ≥0∞}
    (hc : c ≠ 0) (le : ∀ N, c * ν N ≤ ρ N) :
    (∀ A, MeasurableSet A → Tendsto (fun n => ∫ x, share T A n x ∂ν) atTop (𝓝 (ρ.real A))) ∧
      ν = ρ := by
  have lim (A : Set X) (hA : MeasurableSet A) :
      Tendsto (fun n => ∫ x, share T A n x ∂ν) atTop (𝓝 (ρ.real A)) := by
    have z : ∀ᵐ x ∂ν, Tendsto (fun n => share T A n x) atTop (𝓝 (ρ.real A)) := by
      have h := share_tendsto hρ e hA
      rw [ae_iff] at h ⊢
      have := le {x | ¬ x ∈ shareSet T A (ρ.real A)}
      rw [h, nonpos_iff_eq_zero, mul_eq_zero] at this
      exact this.resolve_left hc
    have := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (measurable_share hν.measurable hA n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (share_le A n)) z
    simpa using this
  refine ⟨lim, Measure.ext fun A hA => ?_⟩
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (lim A hA)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (integral_share hν hA hn).symm

/-- `x.ana.orbit-means.secret-coin.solution`.
(a) If `T` preserves `ν₁ ≠ ν₂` and is ergodic for both, it preserves `λ = ½(ν₁ + ν₂)` and is not ergodic
for `λ`. There is an invariant `E` with `λ(E) = ½` such that for each measurable `A` and `λ`-almost every
`x` the share of time in `A` tends to `ν₁(A)` if `x ∈ E` and to `ν₂(A)` if `x ∉ E`.
(b) The hidden coin has the law `½(μ_{1/3} + μ_{2/3})`. It shows `1` at each time with the chance `½`.
The share of the ones tends to `⅓` with the chance `½`, to `⅔` with the chance `½`, and to any other
number, such as `½`, with the chance `0`. Each finite word has a positive chance for both coins.
(c) If `T` preserves `ρ` and is ergodic for it, and `ρ = tν₁ + (1-t)ν₂` with `0 < t < 1` and weights that
`T` preserves, then `ν₁ = ν₂ = ρ`. The mean of the share for `ν₁` is `ν₁(A)` for `n ≥ 1` and tends to
`ρ(A)`. -/
theorem secret_coin :
    (∀ (X : Type*) [MeasurableSpace X] (T : X → X) (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁]
      [IsProbabilityMeasure ν₂], ν₁ ≠ ν₂ → MeasurePreserving T ν₁ ν₁ → MeasurePreserving T ν₂ ν₂ →
      ZeroOne T ν₁ → ZeroOne T ν₂ →
      MeasurePreserving T ((1 / 2 : ℝ≥0∞) • (ν₁ + ν₂)) ((1 / 2 : ℝ≥0∞) • (ν₁ + ν₂)) ∧
      ¬ ZeroOne T ((1 / 2 : ℝ≥0∞) • (ν₁ + ν₂)) ∧
      ∃ E : Set X, MeasurableSet E ∧ T ⁻¹' E = E ∧ ((1 / 2 : ℝ≥0∞) • (ν₁ + ν₂)) E = 1 / 2 ∧
        ∀ A, MeasurableSet A → ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (ν₁ + ν₂)),
          (x ∈ E → Tendsto (fun n => share T A n x) atTop (𝓝 (ν₁.real A))) ∧
          (x ∉ E → Tendsto (fun n => share T A n x) atTop (𝓝 (ν₂.real A)))) ∧
    (hidden = (1 / 2 : ℝ≥0∞) • (μ third + μ twoThirds) ∧ (∀ i, hidden {x | x i = 1} = 1 / 2) ∧
      hidden (E (1 / 3)) = 1 / 2 ∧ hidden (E (2 / 3)) = 1 / 2 ∧
      (∀ l : ℝ, l ≠ 1 / 3 → l ≠ 2 / 3 → hidden (E l) = 0) ∧
      ∀ (m : ℕ) (w : Fin m → Fin 2), 0 < (μ third).real (piece w) ∧ 0 < (μ twoThirds).real (piece w)) ∧
    (∀ (X : Type*) [MeasurableSpace X] (T : X → X) (ρ ν₁ ν₂ : Measure X) [IsProbabilityMeasure ρ]
      [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (t : ℝ), MeasurePreserving T ρ ρ →
      ZeroOne T ρ → 0 < t → t < 1 → MeasurePreserving T ν₁ ν₁ → MeasurePreserving T ν₂ ν₂ →
      ρ = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ →
      ν₁ = ρ ∧ ν₂ = ρ ∧ ∀ A, MeasurableSet A →
        (∀ n, 1 ≤ n → ∫ x, share T A n x ∂ν₁ = ν₁.real A) ∧
        Tendsto (fun n => ∫ x, share T A n x ∂ν₁) atTop (𝓝 (ρ.real A))) := by
  refine ⟨?_, ⟨hidden_eq, hidden_time, hidden_share.1, hidden_share.2.1, hidden_share.2.2,
    fun m w => ⟨word_pos _ w, word_pos _ w⟩⟩, ?_⟩
  · intro X _ T ν₁ ν₂ _ _ hne h1 h2 e1 e2
    obtain ⟨E, hE, inv, u, -, h⟩ := parts hne h1 h2 e1 e2
    exact ⟨half_preserves h1 h2, not_ergodic hE inv u, E, hE, inv, u, h⟩
  · intro X _ T ρ ν₁ ν₂ _ _ _ t hρ e t0 t1 h1 h2 eq
    have p1 := part hρ e h1 (c := ENNReal.ofReal t) (ENNReal.ofReal_pos.2 t0).ne' fun N => by
      conv_rhs => rw [eq]
      simp
    have p2 := part hρ e h2 (c := ENNReal.ofReal (1 - t))
      (ENNReal.ofReal_pos.2 (by linarith)).ne' fun N => by
      conv_rhs => rw [eq]
      simp
    exact ⟨p1.2, p2.2, fun A hA => ⟨fun n hn => integral_share h1 hA hn, p1.1 A hA⟩⟩

end Arche.Lessons.Next.N14Ergodic.SecretCoin
