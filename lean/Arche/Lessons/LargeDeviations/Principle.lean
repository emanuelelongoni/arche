import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-!
# The large deviation principle

Definitions and auxiliary lemmas for the atoms of the cluster `prob-deviations`.
The definitions are those of the atom `prob.deviations.principle`.

Mathlib's `ExpGrowth.expGrowthSup u` is `limsup (fun n ↦ ENNReal.log (u n) / n) atTop` with values
in `EReal`, and `ExpGrowth.expGrowthInf u` is the `liminf` of the same sequence. Here
`ENNReal.log 0 = ⊥`. In `EReal` the infimum over the empty set is `⊤` and the supremum is `⊥`.
-/

open Filter MeasureTheory Set Topology ExpGrowth
open scoped ENNReal

namespace Arche.Lessons.LargeDeviations.Principle

variable {X : Type*} [TopologicalSpace X]

/-- A rate function: values in `[0, ∞]`, and closed sublevel sets. -/
structure IsRateFunction (I : X → EReal) : Prop where
  nonneg : ∀ x, 0 ≤ I x
  closed : ∀ c : ℝ, 0 ≤ c → IsClosed {x | I x ≤ c}

/-- A good rate function: the sublevel sets are even compact. -/
structure IsGoodRateFunction (I : X → EReal) : Prop extends IsRateFunction I where
  compact : ∀ c : ℝ, 0 ≤ c → IsCompact {x | I x ≤ c}

/-- The large deviation principle for `μ 1, μ 2, …` with the rate function `I`. The upper and lower
limits are those of `(1 / n) ln (μ n A)`. -/
structure LDP [MeasurableSpace X] (μ : ℕ → Measure X) (I : X → EReal) : Prop where
  rate : IsRateFunction I
  upper : ∀ F : Set X, IsClosed F → expGrowthSup (fun n ↦ μ n F) ≤ -⨅ x ∈ F, I x
  lower : ∀ G : Set X, IsOpen G → -⨅ x ∈ G, I x ≤ expGrowthInf (fun n ↦ μ n G)

/-- The sublevel sets are closed at every real level: at negative levels they are empty. -/
lemma IsRateFunction.isClosed_le {I : X → EReal} (h : IsRateFunction I) (c : ℝ) :
    IsClosed {x | I x ≤ c} := by
  rcases le_or_gt 0 c with hc | hc
  · exact h.closed c hc
  · have : {x | I x ≤ c} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (by exact_mod_cast hc) (h.nonneg x)
    rw [this]
    exact isClosed_empty

/-- The quotient by `n` in the definition of the growth rates is the factor `1 / n`. -/
lemma log_div_eq (a : ℝ≥0∞) (n : ℕ) :
    ENNReal.log a / n = (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log a := by
  rw [EReal.div_eq_inv_mul, one_div]
  congr 1

lemma expGrowthSup_eq_limsup (u : ℕ → ℝ≥0∞) :
    expGrowthSup u
      = limsup (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (u n)) atTop := by
  simp only [← log_div_eq]
  rfl

lemma expGrowthInf_eq_liminf (u : ℕ → ℝ≥0∞) :
    expGrowthInf u
      = liminf (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (u n)) atTop := by
  simp only [← log_div_eq]
  rfl

/-- The upper growth rate of a finite sum is the largest of the upper growth rates. -/
lemma expGrowthSup_finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ ∑ i ∈ s, u i n) = ⨆ i ∈ s, expGrowthSup (u i) := by
  rw [← expGrowthSup_sum]
  congr 1
  ext n
  simp

omit [TopologicalSpace X] in
lemma expGrowthSup_prob_nonpos [MeasurableSpace X] (μ : ℕ → Measure X)
    [∀ n, IsProbabilityMeasure (μ n)] (A : Set X) : expGrowthSup (fun n ↦ μ n A) ≤ 0 := by
  calc expGrowthSup (fun n ↦ μ n A) ≤ expGrowthSup (fun _ ↦ (1 : ℝ≥0∞)) :=
        expGrowthSup_monotone fun n ↦ prob_le_one
    _ = 0 := expGrowthSup_const one_ne_zero ENNReal.one_ne_top

omit [TopologicalSpace X] in
/-- For the lower bound it is enough to treat the points of an open set one by one. -/
lemma lower_of_points {μ : ℕ → ℝ≥0∞} {I : X → EReal} {G : Set X}
    (h : ∀ y ∈ G, -I y ≤ expGrowthInf μ) : -⨅ x ∈ G, I x ≤ expGrowthInf μ := by
  rw [EReal.neg_le]
  exact le_iInf₂ fun y hy ↦ EReal.neg_le.1 (h y hy)

/-- If the lower growth rate is at least `r` and the upper one at most `r`, the limit is `r`. -/
lemma tendsto_of_expGrowth {u : ℕ → ℝ≥0∞} {r : EReal} (h1 : r ≤ expGrowthInf u)
    (h2 : expGrowthSup u ≤ r) :
    Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (u n)) atTop (𝓝 r) := by
  rw [expGrowthInf_eq_liminf] at h1
  rw [expGrowthSup_eq_limsup] at h2
  exact tendsto_of_le_liminf_of_limsup_le h1 h2

/-- The first remark in `prob.deviations.principle`: the infimum of the rate function is `0`. -/
lemma LDP.iInf_eq_zero [MeasurableSpace X] {μ : ℕ → Measure X}
    [∀ n, IsProbabilityMeasure (μ n)] {I : X → EReal} (h : LDP μ I) : ⨅ x, I x = 0 := by
  apply le_antisymm
  · have h1 := h.upper univ isClosed_univ
    simp only [measure_univ, mem_univ, iInf_pos] at h1
    rw [expGrowthSup_const one_ne_zero ENNReal.one_ne_top, EReal.le_neg, neg_zero] at h1
    exact h1
  · exact le_iInf h.rate.nonneg

/-- The second remark in `prob.deviations.principle`: if the infima over the interior and over the
closure agree, the limit exists. -/
lemma LDP.tendsto [MeasurableSpace X] {μ : ℕ → Measure X} {I : X → EReal} (h : LDP μ I)
    {A : Set X} {r : EReal} (hi : ⨅ x ∈ interior A, I x = r) (hc : ⨅ x ∈ closure A, I x = r) :
    Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (μ n A)) atTop (𝓝 (-r)) := by
  have h1 : -r ≤ expGrowthInf (fun n ↦ μ n A) := by
    have h' := h.lower (interior A) isOpen_interior
    rw [hi] at h'
    exact h'.trans (expGrowthInf_monotone fun n ↦ measure_mono interior_subset)
  have h2 : expGrowthSup (fun n ↦ μ n A) ≤ -r := by
    have h' := h.upper (closure A) isClosed_closure
    rw [hc] at h'
    exact (expGrowthSup_monotone fun n ↦ measure_mono subset_closure).trans h'
  exact tendsto_of_expGrowth h1 h2

/-- Closed sets on the line. If the half lines that do not contain `m` have the upper rates that `I`
prescribes, every closed set has. A closed set without `m` lies in the union of the half lines from
its smallest point above `m` and from its largest point below `m`. -/
lemma upper_of_halfLines (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] {I : ℝ → EReal}
    {m : ℝ} (hm : I m = 0) (hr : ∀ x, m ≤ x → expGrowthSup (fun n ↦ μ n (Ici x)) ≤ -I x)
    (hl : ∀ x, x ≤ m → expGrowthSup (fun n ↦ μ n (Iic x)) ≤ -I x) {F : Set ℝ} (hF : IsClosed F) :
    expGrowthSup (fun n ↦ μ n F) ≤ -⨅ x ∈ F, I x := by
  by_cases hmF : m ∈ F
  · refine (expGrowthSup_prob_nonpos μ F).trans ?_
    rw [EReal.le_neg, neg_zero, ← hm]
    exact iInf₂_le m hmF
  have key : ∀ x ∈ F, -I x ≤ -⨅ x ∈ F, I x := fun x hx ↦ EReal.neg_le_neg_iff.2 (iInf₂_le x hx)
  -- the part above `m`
  have hR : expGrowthSup (fun n ↦ μ n (F ∩ Ici m)) ≤ -⨅ x ∈ F, I x := by
    rcases (F ∩ Ici m).eq_empty_or_nonempty with h | h
    · simp only [h, measure_empty]
      exact (expGrowthSup_zero).le.trans bot_le
    · have hb := (hF.inter isClosed_Ici).csInf_mem h ⟨m, fun y (hy : y ∈ F ∩ Ici m) ↦ hy.2⟩
      refine le_trans (expGrowthSup_monotone fun n ↦ measure_mono fun x hx ↦ ?_)
        ((hr _ hb.2).trans (key _ hb.1))
      exact csInf_le ⟨m, fun y (hy : y ∈ F ∩ Ici m) ↦ hy.2⟩ hx
  -- the part below `m`
  have hL : expGrowthSup (fun n ↦ μ n (F ∩ Iic m)) ≤ -⨅ x ∈ F, I x := by
    rcases (F ∩ Iic m).eq_empty_or_nonempty with h | h
    · simp only [h, measure_empty]
      exact (expGrowthSup_zero).le.trans bot_le
    · have hb := (hF.inter isClosed_Iic).csSup_mem h ⟨m, fun y (hy : y ∈ F ∩ Iic m) ↦ hy.2⟩
      refine le_trans (expGrowthSup_monotone fun n ↦ measure_mono fun x hx ↦ ?_)
        ((hl _ hb.2).trans (key _ hb.1))
      exact le_csSup ⟨m, fun y (hy : y ∈ F ∩ Iic m) ↦ hy.2⟩ hx
  calc expGrowthSup (fun n ↦ μ n F)
      ≤ expGrowthSup ((fun n ↦ μ n (F ∩ Ici m)) + fun n ↦ μ n (F ∩ Iic m)) := by
        refine expGrowthSup_monotone fun n ↦ ?_
        refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
        rcases le_total m x with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    _ = _ := expGrowthSup_add
    _ ≤ _ := sup_le hR hL

end Arche.Lessons.LargeDeviations.Principle
