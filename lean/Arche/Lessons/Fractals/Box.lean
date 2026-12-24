import Arche.Lessons.Fractals.Rules

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
open Arche.Lessons.Fractals.Rules (content content_le content_anti)
namespace Arche.Lessons.Fractals.Box
noncomputable section
variable {X : Type*} [MetricSpace X]

/-- `E` is covered by `n` sets with a diameter of at most `δ`. -/
def Covers (δ : ℝ) (E : Set X) (n : ℕ) : Prop :=
  ∃ U : Fin n → Set X, E ⊆ ⋃ i, U i ∧ ∀ i, ediam (U i) ≤ ENNReal.ofReal δ

/-- `N_δ(E)`. -/
def N (δ : ℝ) (E : Set X) : ℕ := sInf {n | Covers δ E n}

def ratio (E : Set X) (δ : ℝ) : EReal := ((Real.log (N δ E) / -Real.log δ : ℝ) : EReal)

def lowerBox (E : Set X) : EReal := liminf (ratio E) (𝓝[>] 0)
def upperBox (E : Set X) : EReal := limsup (ratio E) (𝓝[>] 0)

lemma lower_le_upper (E : Set X) : lowerBox E ≤ upperBox E := liminf_le_limsup

lemma N_le {δ : ℝ} {E : Set X} {n : ℕ} (h : Covers δ E n) : N δ E ≤ n := Nat.sInf_le h

lemma covers_N {δ : ℝ} {E : Set X} (h : ∃ n, Covers δ E n) : Covers δ E (N δ E) :=
  Nat.sInf_mem (s := {n | Covers δ E n}) h

lemma covers_of_index {ι : Type*} [Fintype ι] {δ : ℝ} {E : Set X} (U : ι → Set X)
    (h : E ⊆ ⋃ i, U i) (d : ∀ i, ediam (U i) ≤ ENNReal.ofReal δ) : Covers δ E (Fintype.card ι) :=
  ⟨fun i => U ((Fintype.equivFin ι).symm i), h.trans (iUnion_subset fun i =>
    subset_iUnion_of_subset (Fintype.equivFin ι i) (by simp)), fun i => d _⟩

/-- A bounded set of a proper space, for example of `ℝᵈ`, has finite coverings. -/
lemma covers_of_bounded [ProperSpace X] {E : Set X} (hE : Bornology.IsBounded E) {δ : ℝ}
    (hδ : 0 < δ) : ∃ n, Covers δ E n := by
  obtain ⟨t, ht, cov⟩ := Metric.totallyBounded_iff.mp
    (hE.isCompact_closure.totallyBounded.subset subset_closure) (δ / 2) (by positivity)
  have := ht.fintype
  refine ⟨_, covers_of_index (fun x : t => ball (x : X) (δ / 2)) (by simpa using cov) fun x => ?_⟩
  refine ediam_ball_le.trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma ratio_nonneg (E : Set X) : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 ≤ ratio E δ := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ h0 h1
  have : Real.log δ < 0 := Real.log_neg h0 h1
  exact EReal.coe_nonneg.mpr (div_nonneg (Real.log_natCast_nonneg _) (by linarith))

/-! ### Step 1 -/

/-- A covering with `n` pieces of the size `δ` is a covering. -/
lemma content_covers {s : ℝ} (hs : 0 < s) {δ : ℝ} {E : Set X} {n : ℕ} (h : Covers δ E n) :
    content s (ENNReal.ofReal δ) E ≤ n * ENNReal.ofReal δ ^ s := by
  obtain ⟨U, cov, small⟩ := h
  let V : ℕ → Set X := fun i => if h : i < n then U ⟨i, h⟩ else ∅
  refine (content_le V (fun x hx => ?_) fun i => ?_).trans ?_
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (cov hx)
    exact mem_iUnion.mpr ⟨i, by simpa [V] using hi⟩
  · by_cases h : i < n
    · simpa [V, h] using small ⟨i, h⟩
    · simp [V, h]
  · unfold Rules.cost
    rw [tsum_eq_sum (s := Finset.range n)]
    · refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal δ ^ s) fun i hi => ?_).trans_eq (by simp)
      have hi' := Finset.mem_range.mp hi
      refine iSup_le fun _ => ?_
      simp only [V, hi', dite_true]
      gcongr; exact small _
    · intro i hi
      have : ¬ i < n := by simpa using hi
      simp [V, this]

variable [MeasurableSpace X] [BorelSpace X]

/-- Part (a), for sets that have finite coverings of every size. -/
theorem dim_le_lower {E : Set X} (fin : ∀ δ : ℝ, 0 < δ → ∃ n, Covers δ E n) :
    (dimH E : EReal) ≤ lowerBox E := by
  by_contra! lt
  obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp lt
  obtain ⟨s, h3, h4⟩ := EReal.lt_iff_exists_real_btwn.mp h2
  have ht : 0 ≤ t := by
    have : (0 : EReal) ≤ lowerBox E := le_liminf_of_le (h := ratio_nonneg E)
    exact_mod_cast (this.trans h1.le)
  have hts : t < s := by exact_mod_cast h3
  have hs : 0 < s := ht.trans_lt hts
  -- arbitrarily small `δ` with `N_δ ≤ δ ^ (-t)`
  have often : ∃ᶠ δ : ℝ in 𝓝[>] 0, ratio E δ < t := frequently_lt_of_liminf_lt (h := h1)
  have zero : μH[s] E = 0 := by
    rw [Rules.measure_eq]
    refine nonpos_iff_eq_zero.mp (iSup₂_le fun δ₀ hδ₀ => ?_)
    have lim : Tendsto (fun δ : ℝ => ENNReal.ofReal (δ ^ (s - t))) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun δ : ℝ => δ ^ (s - t)) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (s - t) (.inr (by linarith))).tendsto
        rwa [Real.zero_rpow (by linarith)] at this
      simpa using ENNReal.tendsto_ofReal (h.mono_left nhdsWithin_le_nhds)
    have lim0 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
      rwa [ENNReal.ofReal_zero] at h
    refine ge_of_tendsto_of_frequently lim ?_
    refine (often.and_eventually ((eventually_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)).and
        (lim0.eventually (Iio_mem_nhds hδ₀))))).mono ?_
    rintro δ ⟨hr, h0, hone, small⟩
    have h0 : 0 < δ := h0
    have hone : δ < 1 := hone
    have count : (N δ E : ℝ) ≤ δ ^ (-t) := by
      rcases Nat.eq_zero_or_pos (N δ E) with hz | hp
      · rw [hz]; simp; positivity
      have hl : 0 < -Real.log δ := by linarith [Real.log_neg h0 hone]
      have hr : Real.log (N δ E) / -Real.log δ < t := EReal.coe_lt_coe_iff.mp hr
      have := (div_lt_iff₀ hl).mp hr
      rw [← Real.log_le_log_iff (by exact_mod_cast hp) (by positivity), Real.log_rpow h0]
      linarith
    refine (content_anti s (le_of_lt small) E).trans
      ((content_covers hs (covers_N (fin δ h0))).trans ?_)
    rw [ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (N δ E : ℝ) * δ ^ s ≤ δ ^ (-t) * δ ^ s := by gcongr
      _ = _ := by rw [← Real.rpow_add h0]; ring_nf
  have top : μH[(s.toNNReal : ℝ)] E = ∞ := hausdorffMeasure_of_lt_dimH (by
    change ENNReal.ofReal s < _
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hs.le]
    exact h4)
  rw [Real.coe_toNNReal _ hs.le] at top
  exact ENNReal.top_ne_zero (top.symm.trans zero)

/-! ### Step 2 -/

omit [MeasurableSpace X] [BorelSpace X] in
/-- The closures have the same diameters and cover the closure. -/
lemma N_closure (δ : ℝ) (E : Set X) : N δ (closure E) = N δ E := by
  unfold N
  congr 1
  ext n
  constructor
  · rintro ⟨U, cov, small⟩; exact ⟨U, subset_closure.trans cov, small⟩
  · rintro ⟨U, cov, small⟩
    refine ⟨fun i => closure (U i), ?_, fun i => (ediam_closure _).trans_le (small i)⟩
    rw [← closure_iUnion_of_finite]
    exact closure_mono cov

omit [MeasurableSpace X] [BorelSpace X] in
theorem box_closure (E : Set X) :
    lowerBox (closure E) = lowerBox E ∧ upperBox (closure E) = upperBox E := by
  have : ratio (closure E) = ratio E := by funext δ; rw [ratio, ratio, N_closure]
  rw [lowerBox, upperBox, this]; exact ⟨rfl, rfl⟩

lemma correction (a K : ℝ) :
    Tendsto (fun δ : ℝ => ((a + K / -Real.log δ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 a) := by
  have h : Tendsto (fun δ : ℝ => -Real.log δ) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have := (h.const_div_atTop K).const_add a
  rw [add_zero] at this
  exact (continuous_coe_real_ereal.tendsto a).comp this

omit [MeasurableSpace X] [BorelSpace X] in
/-- A constant factor in the number of the sets does not matter. -/
lemma upper_le {E : Set X} {a K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ δ : ℝ in 𝓝[>] 0, (N δ E : ℝ) ≤ K * δ ^ (-a)) (hE : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < N δ E) :
    upperBox E ≤ a := by
  rw [← (correction a (Real.log K)).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [h, hE, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
    with δ hN hp h0 h1
  have h0 : 0 < δ := h0
  have hl : 0 < -Real.log δ := by linarith [Real.log_neg h0 h1]
  refine EReal.coe_le_coe_iff.mpr ?_
  have := Real.log_le_log (by exact_mod_cast hp) hN
  rw [Real.log_mul hK.ne' (by positivity), Real.log_rpow h0] at this
  rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
  linarith

/-- `1/δ ≤ N_δ ≤ 1/δ + 1` for the unit interval. -/
lemma N_interval {δ : ℝ} (hδ : 0 < δ) :
    1 / δ ≤ N δ (Icc (0 : ℝ) 1) ∧ (N δ (Icc (0 : ℝ) 1) : ℝ) ≤ 1 / δ + 1 := by
  constructor
  · obtain ⟨U, cov, small⟩ := covers_N (covers_of_bounded (isBounded_Icc (0 : ℝ) 1) hδ)
    have h : ENNReal.ofReal 1 ≤ ENNReal.ofReal (N δ (Icc (0 : ℝ) 1) * δ) := by
      calc ENNReal.ofReal 1 = volume (Icc (0 : ℝ) 1) := by simp
        _ ≤ ∑ i, volume (U i) := (measure_mono cov).trans (measure_iUnion_fintype_le _ _)
        _ ≤ ∑ _i : Fin (N δ (Icc (0 : ℝ) 1)), ENNReal.ofReal δ :=
          Finset.sum_le_sum fun i _ => (Real.volume_le_diam _).trans (small i)
        _ = _ := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; simp
    rw [div_le_iff₀ hδ]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  · have cov : Covers δ (Icc (0 : ℝ) 1) (Fintype.card (Fin (⌊1 / δ⌋₊ + 1))) := by
      refine covers_of_index (fun i => Icc ((i : ℕ) * δ) (((i : ℕ) + 1) * δ)) (fun x hx => ?_) fun i => ?_
      · have h0 : 0 ≤ x / δ := div_nonneg hx.1 hδ.le
        refine mem_iUnion.mpr ⟨⟨⌊x / δ⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (by
          gcongr; exact hx.2))⟩, ?_, ?_⟩
        · exact (le_div_iff₀ hδ).mp (Nat.floor_le h0)
        · exact ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)).le
      · rw [Real.ediam_Icc]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have := N_le cov
    rw [Fintype.card_fin] at this
    have h2 : (N δ (Icc (0 : ℝ) 1) : ℝ) ≤ ⌊1 / δ⌋₊ + 1 := by exact_mod_cast this
    exact h2.trans (by gcongr; exact Nat.floor_le (by positivity))

theorem box_interval : lowerBox (Icc (0 : ℝ) 1) = 1 ∧ upperBox (Icc (0 : ℝ) 1) = 1 := by
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < N δ (Icc (0 : ℝ) 1) := by
    filter_upwards [self_mem_nhdsWithin] with δ h0
    have h0 : 0 < δ := h0
    exact_mod_cast (by positivity : 0 < 1 / δ).trans_le (N_interval h0).1
  have up : upperBox (Icc (0 : ℝ) 1) ≤ 1 := by
    refine (upper_le (a := 1) (K := 2) two_pos ?_ pos).trans_eq (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ h0 h1
    have h0 : 0 < δ := h0
    have : 1 ≤ 1 / δ := (one_le_div h0).mpr (le_of_lt h1)
    rw [Real.rpow_neg_one, ← one_div]
    linarith [(N_interval h0).2]
  have low : 1 ≤ lowerBox (Icc (0 : ℝ) 1) := by
    refine le_liminf_of_le (h := ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ h0 h1
    have h0 : 0 < δ := h0
    have hl : 0 < -Real.log δ := by linarith [Real.log_neg h0 h1]
    have := Real.log_le_log (by positivity) (N_interval h0).1
    rw [one_div, Real.log_inv] at this
    exact EReal.coe_le_coe_iff.mpr ((one_le_div hl).mpr this)
  exact ⟨le_antisymm ((lower_le_upper _).trans up) low, le_antisymm up (low.trans (lower_le_upper _))⟩

/-- Part (b) for the rational numbers of the unit interval. -/
theorem rationals : let Q := range ((↑) : ℚ → ℝ) ∩ Icc (0 : ℝ) 1
    dimH Q = 0 ∧ lowerBox Q = 1 ∧ upperBox Q = 1 := by
  intro Q
  have cl : closure Q = Icc (0 : ℝ) 1 := by
    apply Subset.antisymm (closure_minimal inter_subset_right isClosed_Icc)
    refine (closure_Ioo (zero_ne_one (α := ℝ))).symm.subset.trans ?_
    refine closure_minimal ?_ isClosed_closure
    refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans (closure_mono ?_)
    exact fun x hx => ⟨hx.2, Ioo_subset_Icc_self hx.1⟩
  refine ⟨?_, ?_⟩
  · rw [← Rules.dim_eq]
    exact Rules.dim_countable ((countable_range _).mono inter_subset_left)
  · rw [← (box_closure Q).1, ← (box_closure Q).2, cl]
    exact box_interval

/-! ### Step 3 -/

def graph (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := (fun x => !₂[x, f x]) '' Icc 0 1

/-- The graph over `k` intervals is covered by `(C+1) k ^ (2-α)` squares with the side `1/k`. -/
lemma graph_covers {f : ℝ → ℝ} {C α : ℝ} (hC : 0 ≤ C) (_hα : 0 < α) (hα1 : α ≤ 1)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ C * |x - y| ^ α)
    {k : ℕ} (hk : 0 < k) :
    ∃ n : ℕ, Covers (√2 * (1 / k)) (graph f) n ∧ (n : ℝ) ≤ (C + 1) * (k : ℝ) ^ (2 - α) := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  let δ : ℝ := 1 / k
  have dp : 0 < δ := by positivity
  let I (i : Fin k) : Set ℝ := Icc (i * δ) ((i + 1) * δ)
  have Isub (i : Fin k) : I i ⊆ Icc 0 1 := by
    intro x hx
    have h1 : ((i : ℕ) + 1 : ℝ) ≤ k := by exact_mod_cast i.2
    refine ⟨le_trans (by positivity) hx.1, hx.2.trans ?_⟩
    calc ((i : ℕ) + 1 : ℝ) * δ ≤ k * δ := by gcongr
      _ = 1 := by simp [δ, kp.ne']
  let h : ℝ := C * δ ^ α
  have osc (i : Fin k) : ∀ x ∈ I i, ∀ y ∈ I i, f x - f y ≤ h := by
    intro x hx y hy
    refine (le_abs_self _).trans ((hf x (Isub i hx) y (Isub i hy)).trans ?_)
    have : |x - y| ≤ δ := by
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    change _ ≤ C * δ ^ α
    gcongr
  -- the lower edge of the rectangle over the interval
  let m (i : Fin k) : ℝ := sInf (f '' I i)
  have ne (i : Fin k) : (I i).Nonempty := ⟨i * δ, le_rfl, by nlinarith⟩
  have m_le (i : Fin k) : ∀ x ∈ I i, m i ≤ f x := fun x hx =>
    csInf_le ⟨f x - h, by rintro _ ⟨y, hy, rfl⟩; linarith [osc i x hx y hy]⟩ ⟨x, hx, rfl⟩
  have le_m (i : Fin k) : ∀ x ∈ I i, f x ≤ m i + h := fun x hx => by
    have : f x - h ≤ m i := le_csInf ((ne i).image f) (by
      rintro _ ⟨y, hy, rfl⟩; linarith [osc i x hx y hy])
    linarith
  let M : ℕ := ⌊h / δ⌋₊ + 1
  refine ⟨Fintype.card (Fin k × Fin M), covers_of_index
    (fun p => Rules.cube ![p.1 * δ, m p.1 + p.2 * δ] δ) ?_ fun p => ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin k, x ∈ I i := by
      have h0 : 0 ≤ x / δ := div_nonneg hx.1 dp.le
      by_cases e : x < 1
      · refine ⟨⟨⌊x / δ⌋₊, (Nat.floor_lt h0).mpr ?_⟩, ?_, ?_⟩
        · rw [div_lt_iff₀ dp]; simpa [δ, kp.ne'] using e
        · exact (le_div_iff₀ dp).mp (Nat.floor_le h0)
        · exact ((div_lt_iff₀ dp).mp (Nat.lt_floor_add_one _)).le
      · have e1 : x = 1 := le_antisymm hx.2 (not_lt.mp e)
        have ek : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
        have one : (k : ℝ) * δ = 1 := by simp [δ, kp.ne']
        refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
        · change ((k - 1 : ℕ) : ℝ) * δ ≤ x
          nlinarith
        · change x ≤ (((k - 1 : ℕ) : ℝ) + 1) * δ
          rw [ek, one, e1]
    have h0 : 0 ≤ (f x - m i) / δ := div_nonneg (by linarith [m_le i x hi]) dp.le
    refine mem_iUnion.mpr ⟨(i, ⟨⌊(f x - m i) / δ⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (by
      gcongr; linarith [le_m i x hi]))⟩), ?_⟩
    intro j
    have g1 := (le_div_iff₀ dp).mp (Nat.floor_le h0)
    have g2 := ((div_lt_iff₀ dp).mp (Nat.lt_floor_add_one ((f x - m i) / δ))).le
    fin_cases j
    · exact ⟨hi.1, by have := hi.2; simp; linarith⟩
    · refine ⟨?_, ?_⟩
      · simp; linarith
      · simp; linarith
  · have := Rules.diam_cube ![p.1 * δ, m p.1 + p.2 * δ] dp.le
    simpa [δ] using this
  · have e : h / δ = C * (k : ℝ) ^ (1 - α) := by
      simp only [h, δ, one_div]
      rw [Real.inv_rpow kp.le, Real.rpow_sub kp, Real.rpow_one]
      field_simp
    have big : 1 ≤ (k : ℝ) ^ (1 - α) :=
      Real.one_le_rpow (by exact_mod_cast hk) (by linarith)
    have hM : (M : ℝ) ≤ (C + 1) * (k : ℝ) ^ (1 - α) := by
      have : (⌊h / δ⌋₊ : ℝ) ≤ h / δ := Nat.floor_le (by positivity)
      simp only [M, Nat.cast_add, Nat.cast_one]
      have := this.trans_eq e
      linarith
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    calc (k : ℝ) * M ≤ k * ((C + 1) * (k : ℝ) ^ (1 - α)) := by gcongr
      _ = _ := by
        rw [show 2 - α = 1 + (1 - α) by ring, Real.rpow_add kp, Real.rpow_one]; ring

/-- Part (c). -/
theorem graph_box {f : ℝ → ℝ} {C α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ C * |x - y| ^ α) :
    upperBox (graph f) ≤ ((2 - α : ℝ) : EReal) ∧ dimH (graph f) ≤ ENNReal.ofReal (2 - α) := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hf 0 (by simp) 1 (by simp))
    simpa using this
  -- pass from `δ` to a number `1/k`
  have each (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
      ∃ n : ℕ, Covers δ (graph f) n ∧ (n : ℝ) ≤ (C + 1) * 3 ^ (2 - α) * δ ^ (-(2 - α)) := by
    have r2 : 0 < √2 := by positivity
    have r2' : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have kpos : 0 < ⌈√2 / δ⌉₊ := Nat.ceil_pos.mpr (by positivity)
    obtain ⟨n, ⟨U, cov, small⟩, hn⟩ := graph_covers hC hα hα1 hf kpos
    have kp : (0 : ℝ) < ⌈√2 / δ⌉₊ := by exact_mod_cast kpos
    refine ⟨n, ⟨U, cov, fun i => (small i).trans (ENNReal.ofReal_le_ofReal ?_)⟩, hn.trans ?_⟩
    · have := (div_le_iff₀ h0).mp (Nat.le_ceil (√2 / δ))
      rw [mul_one_div, div_le_iff₀ kp]; linarith
    · have : (⌈√2 / δ⌉₊ : ℝ) ≤ 3 * δ⁻¹ := by
        have a := (Nat.ceil_lt_add_one (show 0 ≤ √2 / δ by positivity)).le
        have b : 1 ≤ δ⁻¹ := (one_le_inv₀ h0).mpr h1.le
        have c : √2 / δ ≤ 2 * δ⁻¹ := by rw [div_eq_mul_inv]; gcongr
        linarith
      rw [mul_assoc, Real.rpow_neg h0.le, ← Real.inv_rpow h0.le,
        ← Real.mul_rpow (by norm_num) (by positivity)]
      have : 0 ≤ 2 - α := by linarith
      gcongr
  have up : upperBox (graph f) ≤ ((2 - α : ℝ) : EReal) := by
    refine upper_le (K := (C + 1) * 3 ^ (2 - α)) (by positivity) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ h0 h1
      obtain ⟨n, hc, hn⟩ := each δ h0 h1
      exact (by exact_mod_cast N_le hc : (N δ (graph f) : ℝ) ≤ n).trans hn
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ h0 h1
      obtain ⟨n, hc, _⟩ := each δ h0 h1
      by_contra! hz
      obtain ⟨U, cov, _⟩ := covers_N ⟨n, hc⟩
      obtain ⟨i, _⟩ := mem_iUnion.mp (cov ⟨0, by simp, rfl⟩)
      exact absurd i.2 (by omega)
  refine ⟨up, ?_⟩
  have fin (δ : ℝ) (h0 : 0 < δ) : ∃ n, Covers δ (graph f) n := by
    obtain ⟨n, ⟨U, cov, small⟩, _⟩ := each (min δ (1/2)) (by positivity)
      ((min_le_right _ _).trans_lt (by norm_num))
    exact ⟨n, U, cov, fun i => (small i).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  have := (dim_le_lower fin).trans ((lower_le_upper _).trans up)
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
    max_eq_left (by linarith)]
  exact this

/-- ana.fractals.box.proof. -/
theorem box :
    (∀ (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))), Bornology.IsBounded E →
      (dimH E : EReal) ≤ lowerBox E ∧
      lowerBox (closure E) = lowerBox E ∧ upperBox (closure E) = upperBox E) ∧
    (let Q := range ((↑) : ℚ → ℝ) ∩ Icc (0 : ℝ) 1;
      dimH Q = 0 ∧ lowerBox Q = 1 ∧ upperBox Q = 1) ∧
    (∀ (f : ℝ → ℝ) (C α : ℝ), 0 < α → α ≤ 1 →
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ C * |x - y| ^ α) →
      upperBox (graph f) ≤ ((2 - α : ℝ) : EReal) ∧ dimH (graph f) ≤ ENNReal.ofReal (2 - α)) :=
  ⟨fun _ E hE => ⟨dim_le_lower fun _ => covers_of_bounded hE, box_closure E⟩, rationals,
    fun _ _ _ => graph_box⟩

end
end Arche.Lessons.Fractals.Box
