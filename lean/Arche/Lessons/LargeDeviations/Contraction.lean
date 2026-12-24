import Arche.Lessons.LargeDeviations.Principle

namespace Arche.Lessons.LargeDeviations.Contraction
open Filter MeasureTheory Set Topology ExpGrowth
open LargeDeviations.Principle
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- `J y = inf {I x : f x = y}`, with the value `⊤` for the empty set. -/
noncomputable def image (f : X → Y) (I : X → EReal) (y : Y) : EReal := ⨅ x, ⨅ _ : f x = y, I x

omit [MetricSpace X] [MetricSpace Y] in
theorem image_nonneg {f : X → Y} {I : X → EReal} (h : ∀ x, 0 ≤ I x) (y : Y) : 0 ≤ image f I y :=
  le_iInf₂ fun x _ => h x

/-- Step 1. The infimum is attained, because decreasing nonempty compact sets have a common point. -/
theorem attained {f : X → Y} (hf : Continuous f) {I : X → EReal} (h : IsGoodRateFunction I) {y : Y}
    (hy : image f I y < ⊤) : ∃ x, f x = y ∧ I x = image f I y := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, image f I y = r :=
    ⟨_, (EReal.coe_toReal hy.ne (ne_bot_of_le_ne_bot EReal.zero_ne_bot
      (image_nonneg h.nonneg y))).symm⟩
  have r0 : 0 ≤ r := by exact_mod_cast hr ▸ image_nonneg h.nonneg y
  let K : ℕ → Set X := fun n => f ⁻¹' {y} ∩ {x | I x ≤ ((r + 1 / (n + 1) : ℝ) : EReal)}
  have cl : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage hf
  have lev (n : ℕ) : 0 ≤ r + 1 / ((n : ℝ) + 1) := by positivity
  have hK (n) : IsCompact (K n) := (h.compact _ (lev n)).inter_left cl
  have ne (n) : (K n).Nonempty := by
    have : image f I y < ((r + 1 / (n + 1) : ℝ) : EReal) := by
      rw [hr, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right r (by positivity)
    obtain ⟨x, hx⟩ := iInf_lt_iff.mp this
    obtain ⟨e, hx⟩ := iInf_lt_iff.mp hx
    exact ⟨x, e, hx.le⟩
  have dec (n) : K (n + 1) ⊆ K n := fun x hx => by
    refine ⟨hx.1, le_trans hx.2 (EReal.coe_le_coe_iff.mpr ?_)⟩
    have : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    exact add_le_add_right this r
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K dec ne
    (hK 0) fun n => (hK n).isClosed
  rw [mem_iInter] at hx
  refine ⟨x, (hx 0).1, le_antisymm ?_ (iInf₂_le x (hx 0).1)⟩
  rw [hr]
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hz))
  exact (hx n).2.trans (EReal.coe_le_coe_iff.mpr (by linarith))

/-- Step 2. `{J ≤ c} = f({I ≤ c})`. -/
theorem sublevel {f : X → Y} (hf : Continuous f) {I : X → EReal} (h : IsGoodRateFunction I)
    (c : ℝ) : {y | image f I y ≤ c} = f '' {x | I x ≤ c} := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, e, hx⟩ := attained hf h (lt_of_le_of_lt hy (EReal.coe_lt_top c))
    exact ⟨x, hx.trans_le hy, e⟩
  · rintro ⟨x', hx, rfl⟩
    exact le_trans (iInf₂_le (f := fun x (_ : f x = f x') => I x) x' rfl) hx

theorem good {f : X → Y} (hf : Continuous f) {I : X → EReal} (h : IsGoodRateFunction I) :
    IsGoodRateFunction (image f I) := by
  have comp (c : ℝ) (hc : 0 ≤ c) : IsCompact {y | image f I y ≤ c} := by
    rw [sublevel hf h c]; exact (h.compact c hc).image hf
  exact ⟨⟨image_nonneg h.nonneg, fun c hc => (comp c hc).isClosed⟩, comp⟩

omit [MetricSpace X] [MetricSpace Y] in
/-- Step 3. The infimum of `I` over the preimage is that of `J` over the set. -/
theorem inf_preimage (f : X → Y) (I : X → EReal) (B : Set Y) :
    ⨅ x ∈ f ⁻¹' B, I x = ⨅ y ∈ B, image f I y := by
  refine le_antisymm (le_iInf₂ fun y hy => le_iInf₂ fun x e => iInf₂_le x (e ▸ hy : f x ∈ B)) ?_
  exact le_iInf₂ fun x hx => (iInf₂_le (f x) hx).trans
    (iInf₂_le (f := fun x' (_ : f x' = f x) => I x') x rfl)

/-- prob.deviations.contraction.proof. `J` is a good rate function, the image measures (which are
probability measures) satisfy the principle with `J`, and a finite infimum is attained. -/
theorem contraction [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (hf : Continuous f) (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (I : X → EReal) (good_I : IsGoodRateFunction I) (h : LDP μ I) :
    IsGoodRateFunction (fun y => ⨅ x, ⨅ _ : f x = y, I x) ∧
    (∀ n, IsProbabilityMeasure ((μ n).map f)) ∧
    LDP (fun n => (μ n).map f) (fun y => ⨅ x, ⨅ _ : f x = y, I x) ∧
    ∀ y, (⨅ x, ⨅ _ : f x = y, I x) < ⊤ → ∃ x, f x = y ∧ I x = ⨅ x, ⨅ _ : f x = y, I x := by
  change IsGoodRateFunction (image f I) ∧ _ ∧ LDP _ (image f I) ∧
    ∀ y, image f I y < ⊤ → ∃ x, f x = y ∧ I x = image f I y
  refine ⟨good hf good_I, fun n => inferInstance,
    ⟨(good hf good_I).toIsRateFunction, fun B hB => ?_, fun B hB => ?_⟩,
    fun y hy => attained hf good_I hy⟩
  · have := h.upper _ (hB.preimage hf)
    rw [inf_preimage] at this
    simpa only [Measure.map_apply hf.measurable hB.measurableSet] using this
  · have := h.lower _ (hB.preimage hf)
    rw [inf_preimage] at this
    simpa only [Measure.map_apply hf.measurable hB.measurableSet] using this

end Arche.Lessons.LargeDeviations.Contraction
