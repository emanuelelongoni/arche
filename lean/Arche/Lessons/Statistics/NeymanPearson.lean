import Arche.Lessons.Statistics.Defs

open MeasureTheory Set Filter Topology
open Arche.Lessons.Statistics.Defs
noncomputable section
namespace Arche.Lessons.Statistics.NeymanPearson

variable {X : Type*} [MeasurableSpace X] {μ P₀ P₁ : Measure X} {p₀ p₁ φ ψ : X → ℝ} {k : ℝ}

/-- Two equal signs. -/
lemma sign (hs : IsRatioTest p₀ p₁ k φ) (ht : IsTest ψ) (x : X) :
    0 ≤ (φ x - ψ x) * (p₁ x - k * p₀ x) := by
  rcases lt_trichotomy (k * p₀ x) (p₁ x) with h | h | h
  · rw [hs.one x h]
    exact mul_nonneg (sub_nonneg.2 (ht.le_one x)) (sub_nonneg.2 h.le)
  · simp [h]
  · rw [hs.zero x h]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.nonneg x]) (by linarith)

variable [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

lemma prodIntegrable (h₀ : HasDensity μ P₀ p₀) (h₁ : HasDensity μ P₁ p₁)
    (hs : IsTest φ) (ht : IsTest ψ) :
    Integrable (fun x => (φ x - ψ x) * (p₁ x - k * p₀ x)) μ := by
  have a := h₁.integrable_iff.1 (hs.integrable.sub ht.integrable)
  have b := (h₀.integrable_iff.1 (hs.integrable.sub ht.integrable)).const_mul k
  refine (a.sub b).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]; ring

/-- The integral of the product. -/
lemma prodIntegral (h₀ : HasDensity μ P₀ p₀) (h₁ : HasDensity μ P₁ p₁)
    (hs : IsTest φ) (ht : IsTest ψ) :
    ∫ x, (φ x - ψ x) * (p₁ x - k * p₀ x) ∂μ =
      (∫ x, φ x ∂P₁ - ∫ x, ψ x ∂P₁) - k * (∫ x, φ x ∂P₀ - ∫ x, ψ x ∂P₀) := by
  have a := h₁.integrable_iff.1 (hs.integrable.sub ht.integrable)
  have b := (h₀.integrable_iff.1 (hs.integrable.sub ht.integrable)).const_mul k
  rw [← integral_sub hs.integrable ht.integrable, ← integral_sub hs.integrable ht.integrable,
    h₁.integral_eq, h₀.integral_eq, ← integral_const_mul]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (integral_sub a b)
  simp only; ring

/-- Step 1, part (a). -/
lemma partA (h₀ : HasDensity μ P₀ p₀) (h₁ : HasDensity μ P₁ p₁)
    (hs : IsRatioTest p₀ p₁ k φ) (ht : IsTest ψ) (hsize : ∫ x, ψ x ∂P₀ ≤ ∫ x, φ x ∂P₀) :
    ∫ x, ψ x ∂P₁ ≤ ∫ x, φ x ∂P₁ := by
  have h := integral_nonneg (μ := μ) (sign hs ht)
  rw [prodIntegral h₀ h₁ hs.toIsTest ht] at h
  have := mul_nonneg hs.k_nonneg (sub_nonneg.2 hsize)
  linarith

/-- Step 1, part (c). -/
lemma partC (h₀ : HasDensity μ P₀ p₀) (h₁ : HasDensity μ P₁ p₁)
    (hs : IsRatioTest p₀ p₁ k φ) (ht : IsTest ψ) (hsize : ∫ x, ψ x ∂P₀ ≤ ∫ x, φ x ∂P₀)
    (hpower : ∫ x, ψ x ∂P₁ = ∫ x, φ x ∂P₁) :
    ∀ᵐ x ∂μ, p₁ x ≠ k * p₀ x → ψ x = φ x := by
  have h := integral_nonneg (μ := μ) (sign hs ht)
  have e := prodIntegral (k := k) h₀ h₁ hs.toIsTest ht
  have := mul_nonneg hs.k_nonneg (sub_nonneg.2 hsize)
  have z : ∫ x, (φ x - ψ x) * (p₁ x - k * p₀ x) ∂μ = 0 := le_antisymm (by linarith) h
  have := (integral_eq_zero_iff_of_nonneg (sign hs ht)
    (prodIntegrable h₀ h₁ hs.toIsTest ht)).1 z
  filter_upwards [this] with x hx hne
  rcases mul_eq_zero.1 hx with h | h
  · linarith
  · exact absurd (sub_eq_zero.1 h) hne

/-- The function `G` of Step 2. -/
def G (P₀ : Measure X) (p₀ p₁ : X → ℝ) (k : ℝ) : ℝ := P₀.real {x | k * p₀ x < p₁ x}

omit [IsProbabilityMeasure P₁] in
/-- Step 2: the threshold. -/
lemma threshold (h₀ : HasDensity μ P₀ p₀) (h₁ : HasDensity μ P₁ p₁) {α : ℝ} (hα : 0 < α)
    (hα' : α < 1) : ∃ k, 0 ≤ k ∧ G P₀ p₀ p₁ k ≤ α ∧ α ≤ P₀.real {x | k * p₀ x ≤ p₁ x} := by
  have m (k : ℝ) : MeasurableSet {x | k * p₀ x < p₁ x} :=
    measurableSet_lt (h₀.measurable.const_mul k) h₁.measurable
  have pos : ∀ᵐ x ∂P₀, 0 < p₀ x := h₀.ae_pos
  have anti : Antitone (G P₀ p₀ p₁) := fun a b hab => measureReal_mono fun x hx =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab (h₀.nonneg x)) hx
  -- `G` tends to `0`
  have inter : P₀ (⋂ n : ℕ, {x | (n : ℝ) * p₀ x < p₁ x}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [pos] with x hx hm
    obtain ⟨n, hn⟩ := exists_nat_gt (p₁ x / p₀ x)
    have := mem_iInter.1 hm n
    rw [div_lt_iff₀ hx] at hn
    exact lt_asymm hn this
  have lim0 : Tendsto (fun n : ℕ => G P₀ p₀ p₁ n) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := P₀) (fun n : ℕ => (m n).nullMeasurableSet)
      (fun a b hab x hx => lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) (h₀.nonneg x)) hx)
      ⟨0, measure_ne_top _ _⟩
    rw [inter] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  obtain ⟨N, hN⟩ := (lim0.eventually_lt_const hα).exists
  let A : Set ℝ := {k | 0 ≤ k ∧ α < G P₀ p₀ p₁ k}
  have bdd : BddAbove A := ⟨N, fun k hk => by
    by_contra! h
    exact absurd (anti h.le) (by linarith [hk.2])⟩
  -- the bound; `sSup ∅ = 0`
  obtain ⟨k, hkA⟩ : ∃ k, k = sSup A := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := hkA ▸ Real.sSup_nonneg fun a ha => ha.1
  have above {t : ℝ} (ht : k < t) : G P₀ p₀ p₁ t ≤ α := by
    by_contra! h
    exact absurd (hkA ▸ le_csSup bdd (show t ∈ A from ⟨hk0.trans ht.le, h⟩)) (not_le.2 ht)
  refine ⟨k, hk0, ?_, ?_⟩
  · -- increasing sets
    let B (j : ℕ) : Set X := {x | (k + 1 / ((j : ℝ) + 1)) * p₀ x < p₁ x}
    have mono : Monotone B := fun a b hab x hx => by
      have e : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := Nat.one_div_le_one_div hab
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_right e k) (h₀.nonneg x)) hx
    have un : ({x | k * p₀ x < p₁ x} : Set X) =ᵐ[P₀] ⋃ j, B j := by
      filter_upwards [pos] with x hx
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' : k * p₀ x < p₁ x := h
        have : 0 < (p₁ x - k * p₀ x) / p₀ x := div_pos (sub_pos.2 h') hx
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt this
        rw [lt_div_iff₀ hx] at hj
        exact mem_iUnion.2 ⟨j, show (k + 1 / ((j : ℝ) + 1)) * p₀ x < p₁ x by linarith⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        have hj' : (k + 1 / ((j : ℝ) + 1)) * p₀ x < p₁ x := hj
        have : 0 ≤ 1 / ((j : ℝ) + 1) * p₀ x := by positivity
        exact show k * p₀ x < p₁ x by linarith
    have l := tendsto_measure_iUnion_atTop (μ := P₀) mono
    rw [← measure_congr un] at l
    have l' : Tendsto (fun j => P₀.real (B j)) atTop (𝓝 (G P₀ p₀ p₁ k)) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp l
    exact le_of_tendsto' l' fun j => above (by have : 0 < 1 / ((j : ℝ) + 1) := by positivity
                                               linarith)
  · rcases hk0.eq_or_lt with h | hkpos
    · rw [← h]
      simp [h₁.nonneg, hα'.le]
    · -- decreasing sets
      let C (j : ℕ) : Set X := {x | (k - 1 / ((j : ℝ) + 1)) * p₀ x < p₁ x}
      have ant : Antitone C := fun a b hab x hx => by
        have e : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := Nat.one_div_le_one_div hab
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left e k) (h₀.nonneg x)) hx
      have int : ({x | k * p₀ x ≤ p₁ x} : Set X) =ᵐ[P₀] ⋂ j, C j := by
        filter_upwards [pos] with x hx
        refine ⟨fun h => mem_iInter.2 fun j => ?_, fun h => ?_⟩
        · have h' : k * p₀ x ≤ p₁ x := h
          have : 0 < 1 / ((j : ℝ) + 1) * p₀ x := by positivity
          exact show (k - 1 / ((j : ℝ) + 1)) * p₀ x < p₁ x by linarith
        · by_contra h'
          have h' : p₁ x < k * p₀ x := not_le.1 h'
          have : 0 < (k * p₀ x - p₁ x) / p₀ x := div_pos (sub_pos.2 h') hx
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt this
          rw [lt_div_iff₀ hx] at hj
          have hj' : (k - 1 / ((j : ℝ) + 1)) * p₀ x < p₁ x := mem_iInter.1 h j
          linarith
      have l := tendsto_measure_iInter_atTop (μ := P₀) (fun j => (m _).nullMeasurableSet)
        ant ⟨0, measure_ne_top _ _⟩
      rw [← measure_congr int] at l
      have l' : Tendsto (fun j => P₀.real (C j)) atTop (𝓝 (P₀.real {x | k * p₀ x ≤ p₁ x})) :=
        (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp l
      refine ge_of_tendsto' l' fun j => ?_
      have ne : A.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        simp [hkA, h] at hkpos
      obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup ne
        (show k - 1 / ((j : ℝ) + 1) < sSup A by
          rw [← hkA]
          have : 0 < 1 / ((j : ℝ) + 1) := by positivity
          linarith)
      exact ha.2.le.trans (anti hlt.le)

omit [IsProbabilityMeasure P₁] in
/-- Step 2, part (b). -/
lemma partB (h₀ : HasDensity μ P₀ p₀) (h₁ : HasDensity μ P₁ p₁) {α : ℝ} (hα : 0 < α)
    (hα' : α < 1) : ∃ k φ, IsRatioTest p₀ p₁ k φ ∧ ∫ x, φ x ∂P₀ = α := by
  obtain ⟨k, hk, hG, hG'⟩ := threshold h₀ h₁ hα hα'
  let D : Set X := {x | k * p₀ x < p₁ x}
  let E : Set X := {x | p₁ x = k * p₀ x}
  have mD : MeasurableSet D := measurableSet_lt (h₀.measurable.const_mul k) h₁.measurable
  have mE : MeasurableSet E := measurableSet_eq_fun h₁.measurable (h₀.measurable.const_mul k)
  let q := P₀.real E
  have split : P₀.real {x | k * p₀ x ≤ p₁ x} = P₀.real D + q := by
    rw [← measureReal_union _ mE]
    · congr 1; ext x
      simp only [D, E, mem_ofPred_eq, mem_union, le_iff_lt_or_eq, eq_comm]
    · rw [Set.disjoint_left]; intro x hx hx'
      exact absurd hx' (ne_of_gt hx)
  have hG : P₀.real D ≤ α := hG
  rw [split] at hG'
  obtain ⟨γ, h0, h1, hγ⟩ : ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ P₀.real D + γ * q = α := by
    have hq : 0 ≤ q := measureReal_nonneg
    rcases hq.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [← h] at hG'; linarith⟩
    · exact ⟨(α - P₀.real D) / q, div_nonneg (by linarith) hq,
        (div_le_one h).2 (by linarith), by field_simp; ring⟩
  refine ⟨k, fun x => D.indicator 1 x + γ * E.indicator 1 x, ⟨⟨?_, ?_, ?_⟩, hk, ?_, ?_⟩, ?_⟩
  · exact (measurable_one.indicator mD).add ((measurable_one.indicator mE).const_mul γ)
  · intro x
    have a : 0 ≤ D.indicator (1 : X → ℝ) x := indicator_nonneg (by simp) x
    have b : 0 ≤ E.indicator (1 : X → ℝ) x := indicator_nonneg (by simp) x
    positivity
  · intro x
    by_cases h : k * p₀ x < p₁ x
    · simp [D, E, h, h.ne']
    · by_cases h' : p₁ x = k * p₀ x <;> simp [D, E, h', h, h1]
  · intro x h; simp [D, E, h, h.ne']
  · intro x h; simp [D, E, h.not_gt, h.ne]
  · change ∫ x, (D.indicator 1 x + γ * E.indicator 1 x) ∂P₀ = α
    have i (F : Set X) (hF : MeasurableSet F) : Integrable (F.indicator (1 : X → ℝ)) P₀ :=
      (integrable_const (1 : ℝ)).indicator hF
    rw [integral_add (i D mD) ((i E mE).const_mul γ), integral_const_mul,
      integral_indicator_one mD, integral_indicator_one mE]
    exact hγ

/-- prob.statistics.neyman-pearson.proof, parts (a), (b) and (c). -/
theorem neymanPearson [SigmaFinite μ] (h₀ : HasDensity μ P₀ p₀) (h₁ : HasDensity μ P₁ p₁) :
    (∀ k φ ψ, IsRatioTest p₀ p₁ k φ → IsTest ψ → ∫ x, ψ x ∂P₀ ≤ ∫ x, φ x ∂P₀ →
      ∫ x, ψ x ∂P₁ ≤ ∫ x, φ x ∂P₁) ∧
    (∀ α : ℝ, 0 < α → α < 1 → ∃ k φ, IsRatioTest p₀ p₁ k φ ∧ ∫ x, φ x ∂P₀ = α) ∧
    (∀ k φ ψ, IsRatioTest p₀ p₁ k φ → IsTest ψ → ∫ x, ψ x ∂P₀ ≤ ∫ x, φ x ∂P₀ →
      ∫ x, ψ x ∂P₁ = ∫ x, φ x ∂P₁ → ∀ᵐ x ∂μ, p₁ x ≠ k * p₀ x → ψ x = φ x) :=
  ⟨fun _ _ _ hs ht h => partA h₀ h₁ hs ht h, fun _ h h' => partB h₀ h₁ h h',
    fun _ _ _ hs ht h h' => partC h₀ h₁ hs ht h h'⟩

end Arche.Lessons.Statistics.NeymanPearson
