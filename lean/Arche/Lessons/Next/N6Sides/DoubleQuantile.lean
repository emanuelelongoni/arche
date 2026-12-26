import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
The least number at which a distribution function reaches a given height:
x.cat.sides.quantile.solution.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Sides.DoubleQuantile

open Filter Topology MeasureTheory

universe u

/-- Step 1. The set `{x | u ≤ F x}` has a least element, its infimum `q`. -/
theorem exists_least {F : ℝ → ℝ} (hF : Monotone F)
    (hr : ∀ x, ContinuousWithinAt F (Set.Ioi x) x)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) : ∃ q, IsLeast {x | u ≤ F x} q := by
  set S : Set ℝ := {x | u ≤ F x} with hS
  -- not empty, because `F` comes close to `1`
  have ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := (h1.eventually (lt_mem_nhds hu1)).exists
    exact ⟨x, le_of_lt hx⟩
  -- a lower bound, because `F` comes close to `0`
  have bdd : BddBelow S := by
    obtain ⟨b, hb⟩ := (h0.eventually (gt_mem_nhds hu0)).exists
    exact ⟨b, fun x hx => le_of_not_ge fun h => absurd (hx.trans (hF h)) (not_le.2 hb)⟩
  -- with `x` all larger numbers
  have up : ∀ x ∈ S, ∀ z, x ≤ z → z ∈ S := fun x hx z hz => le_trans hx (hF hz)
  let q := sInf S
  -- all `q + 1/n` lie in `S`
  have mem : ∀ n : ℕ, q + 1 / ((n : ℝ) + 1) ∈ S := fun n => by
    have pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, hx, hlt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right q pos)
    exact up x hx _ hlt.le
  -- `F q` is the limit of the values there
  have lim : Tendsto (fun n : ℕ => F (q + 1 / ((n : ℝ) + 1))) atTop (𝓝 (F q)) := by
    refine (hr q).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add q
    · have pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_add_of_pos_right q pos
  exact ⟨q, ge_of_tendsto' lim mem, fun x hx => csInf_le bdd hx⟩

/-- Step 1. If `q` is the least number with `u ≤ F q`, the set is the set of all `x ≥ q`. -/
theorem least_iff {F : ℝ → ℝ} (hF : Monotone F) {u q : ℝ} (hq : IsLeast {x | u ≤ F x} q) (x : ℝ) :
    q ≤ x ↔ u ≤ F x :=
  ⟨fun h => le_trans hq.1 (hF h), fun h => hq.2 h⟩

/-- Step 2. The event `q(U) ≤ x` is the event `U ≤ F x`. -/
theorem probability {F : ℝ → ℝ} (hF : Monotone F) (h01 : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ → ℝ} (hq : ∀ u, 0 < u → u < 1 → IsLeast {x | u ≤ F x} (q u))
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ)
    (hU : ∀ ω, 0 < U ω ∧ U ω < 1) (law : ∀ t, 0 ≤ t → t ≤ 1 → P.real {ω | U ω ≤ t} = t) (x : ℝ) :
    {ω | q (U ω) ≤ x} = {ω | U ω ≤ F x} ∧ P.real {ω | q (U ω) ≤ x} = F x := by
  have e : {ω | q (U ω) ≤ x} = {ω | U ω ≤ F x} :=
    Set.ext fun ω => least_iff hF (hq _ (hU ω).1 (hU ω).2) x
  exact ⟨e, by rw [e]; exact law _ (h01 x).1 (h01 x).2⟩

/-- Step 3. The value `0` up to `0` and the value `1` after it. -/
noncomputable def jump (x : ℝ) : ℝ := if x ≤ 0 then 0 else 1

theorem jump_spec : Monotone jump ∧ (∀ x, jump x ∈ Set.Icc (0 : ℝ) 1) ∧
    Tendsto jump atBot (𝓝 0) ∧ Tendsto jump atTop (𝓝 1) ∧
    (¬ ContinuousWithinAt jump (Set.Ioi 0) 0) ∧ ¬ ∃ q, IsLeast {x | 1 / 2 ≤ jump x} q := by
  have e : {x | 1 / 2 ≤ jump x} = Set.Ioi 0 := by
    ext x
    by_cases h : x ≤ 0
    · have h' : ¬ 0 < x := not_lt.2 h
      simp only [jump, h, Set.mem_ofPred_eq, ite_true, Set.mem_Ioi, h', iff_false]
      norm_num
    · simp only [jump, h, Set.mem_ofPred_eq, ite_false, Set.mem_Ioi, not_le.1 h, iff_true]
      norm_num
  refine ⟨fun x y h => ?_, fun x => ?_, ?_, ?_, fun hc => ?_, ?_⟩
  · unfold jump
    split_ifs <;> first | (exfalso; linarith) | norm_num
  · unfold jump
    split_ifs <;> simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    simp [jump, hx]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [jump, not_le.2 hx]
  · have h1 : Tendsto jump (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [jump, not_le.2 (show (0 : ℝ) < x from hx)]
    have := tendsto_nhds_unique hc.tendsto h1
    simp [jump] at this
  · rintro ⟨q, hq⟩
    rw [e] at hq
    have h1 : 0 < q := hq.1
    have h2 : q ≤ q / 2 := hq.2 (show 0 < q / 2 by linarith)
    linarith

/-- **x.cat.sides.quantile.solution.** -/
theorem quantile :
    (∀ F : ℝ → ℝ, Monotone F → (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x, ContinuousWithinAt F (Set.Ioi x) x) →
      Tendsto F atBot (𝓝 0) → Tendsto F atTop (𝓝 1) →
      -- (a)
      (∀ u, 0 < u → u < 1 →
        ∃ q, IsLeast {x | u ≤ F x} q ∧ ∀ x, q ≤ x ↔ u ≤ F x) ∧
      -- (b)
      ∀ q : ℝ → ℝ, (∀ u, 0 < u → u < 1 → IsLeast {x | u ≤ F x} (q u)) →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → ℝ),
          Measurable U → (∀ ω, 0 < U ω ∧ U ω < 1) →
          (∀ t, 0 ≤ t → t ≤ 1 → P.real {ω | U ω ≤ t} = t) →
          ∀ x, MeasurableSet {ω | q (U ω) ≤ x} ∧ P.real {ω | q (U ω) ≤ x} = F x) ∧
    -- (c)
    ∃ F : ℝ → ℝ, Monotone F ∧ (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      (¬ ∀ x, ContinuousWithinAt F (Set.Ioi x) x) ∧ ¬ ∃ q, IsLeast {x | 1 / 2 ≤ F x} q := by
  refine ⟨fun F hF h01 hr h0 h1 => ⟨fun u hu0 hu1 => ?_, ?_⟩, ?_⟩
  · obtain ⟨q, hq⟩ := exists_least hF hr h0 h1 hu0 hu1
    exact ⟨q, hq, least_iff hF hq⟩
  · intro q hq Ω _ P _ U hm hU law x
    obtain ⟨e, he⟩ := probability hF h01 hq P U hU law x
    exact ⟨e ▸ measurableSet_le hm measurable_const, he⟩
  · obtain ⟨a, b, c, d, e, f⟩ := jump_spec
    exact ⟨jump, a, b, c, d, fun h => e (h 0), f⟩

end Arche.Lessons.Next.N6Sides.DoubleQuantile
