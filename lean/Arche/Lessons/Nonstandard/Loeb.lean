import Arche.Lessons.Nonstandard.LoebExtension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Loeb's measure on `Ω = {1, …, H}`: Step 3, the map `π(k) = st(k / H)` and Lebesgue measure, and the
theorem.
-/

open Filter Topology MeasureTheory Set
open Arche.Lessons.Nonstandard.Shared Arche.Lessons.Nonstandard.LoebCount
open Arche.Lessons.Nonstandard.LoebExtension
namespace Arche.Lessons.Nonstandard.Loeb
noncomputable section

variable {U : Ultrafilter ℕ} {H : Hyper U}

/-- `π(k) = st(k / H)`. -/
def point (H : Hyper U) (k : Omega H) : ℝ := st ((k : Hyper U) / H)

/-! ### Step 3 -/

section Intervals
variable (hH : H ∈ starNat) (hi : ¬ IsFin H)
include hH hi

lemma isFin_point (k : Omega H) : 0 ≤ (k : Hyper U) / H ∧ (k : Hyper U) / H ≤ 1 ∧
    IsFin ((k : Hyper U) / H) := by
  have pos : 0 < H := lt_of_infinite hH hi 0
  have h0 : 0 ≤ (k : Hyper U) / H := div_nonneg (zero_le_one.trans k.2.2.1) pos.le
  have h1 : (k : Hyper U) / H ≤ 1 := (div_le_one pos).mpr k.2.2.2
  exact ⟨h0, h1, 1, by rwa [abs_of_nonneg h0]⟩

/-- `π` has values in `[0, 1]`. -/
lemma point_mem (k : Omega H) : point H k ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1, hf⟩ := isFin_point hH hi k
  constructor
  · rw [← st_real (U := U) 0]; exact st_mono (isFin_real 0) hf h0
  · rw [← st_real (U := U) 1]; exact st_mono hf (isFin_real 1) h1

/-- The set `{k ∈ Ω : a ≤ k/H ≤ b}`. -/
def strip (H : Hyper U) (a b : ℝ) : Set (Omega H) :=
  {k | (a : Hyper U) ≤ (k : Hyper U) / H ∧ (k : Hyper U) / H ≤ b}

/-- `P` of a strip is the length of `[a, b] ∩ [0, 1]`. -/
lemma P_strip {a b : ℝ} (h : max a 0 ≤ min b 1) :
    strip H a b ∈ internals H ∧ P H (strip H a b) = min b 1 - max a 0 := by
  have e : ((↑) '' strip H a b : Set (Hyper U)) = between H (max a 0) (min b 1) := by
    have real_max : ((max a 0 : ℝ) : Hyper U) = max (a : Hyper U) 0 := by
      rcases le_total a 0 with h | h
      · rw [max_eq_right h]; exact (max_eq_right (real_le.mpr h)).symm
      · rw [max_eq_left h]; exact (max_eq_left (real_le.mpr h)).symm
    have real_min : ((min b 1 : ℝ) : Hyper U) = min (b : Hyper U) 1 := by
      rcases le_total b 1 with h | h
      · rw [min_eq_left h]; exact (min_eq_left (real_le.mpr h)).symm
      · rw [min_eq_right h]; exact (min_eq_right (real_le.mpr h)).symm
    ext k
    simp only [between, real_max, real_min, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨k, h, rfl⟩
      obtain ⟨h0, h1, -⟩ := isFin_point hH hi k
      exact ⟨k.2, ⟨h.1, h0⟩, h.2, h1⟩
    · rintro ⟨hk, h1, h2⟩
      exact ⟨⟨k, hk⟩, ⟨h1.1, h2.1⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · change Shared.Internal _
    rw [e]; exact internal_between hH _ _
  · rw [P, e]; exact share_between hH hi (le_max_right _ _) h (min_le_right _ _)

/-- Step 3: `π⁻¹([a, b])` is the intersection of the internal sets `{k : a - 1/m ≤ k/H ≤ b + 1/m}`. -/
theorem preimage_Icc (a b : ℝ) : point H ⁻¹' Icc a b =
    ⋂ m : ℕ, strip H (a - 1 / ((m : ℝ) + 1)) (b + 1 / ((m : ℝ) + 1)) := by
  ext k
  obtain ⟨-, -, hf⟩ := isFin_point hH hi k
  rw [mem_preimage, mem_iInter]
  constructor
  · rintro ⟨h1, h2⟩ m
    have h3 := abs_le.mp (near_st hf (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat)
    have h4 : (a : Hyper U) ≤ point H k := real_le.mpr h1
    have h5 : (point H k : Hyper U) ≤ b := real_le.mpr h2
    have e1 : ((a - 1 / ((m : ℝ) + 1) : ℝ) : Hyper U) = a - ((1 / ((m : ℝ) + 1) : ℝ) : Hyper U) := rfl
    have e2 : ((b + 1 / ((m : ℝ) + 1) : ℝ) : Hyper U) = b + ((1 / ((m : ℝ) + 1) : ℝ) : Hyper U) := rfl
    change _ ≤ _ ∧ _ ≤ _
    rw [e1, e2]
    unfold point at h4 h5
    constructor <;> linarith [h3.1, h3.2]
  · intro h
    have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    constructor
    · refine le_of_tendsto (by simpa only [sub_zero] using lim.const_sub a) (Eventually.of_forall fun m => ?_)
      rw [← st_real (U := U) (a - 1 / ((m : ℝ) + 1))]
      exact st_mono (isFin_real _) hf (h m).1
    · refine ge_of_tendsto (by simpa only [add_zero] using lim.const_add b) (Eventually.of_forall fun m => ?_)
      rw [← st_real (U := U) (b + 1 / ((m : ℝ) + 1))]
      exact st_mono hf (isFin_real _) (h m).2

variable {μ : Measure (Omega H)} (hμ : ∀ A ∈ internals H, μ A = ENNReal.ofReal (P H A))
include hμ

/-- Step 3: `P(π⁻¹([a, b])) = b - a` for `0 ≤ a ≤ b ≤ 1`. -/
theorem measure_Icc {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    MeasurableSet (point H ⁻¹' Icc a b) ∧ μ (point H ⁻¹' Icc a b) = ENNReal.ofReal (b - a) := by
  let S : ℕ → Set (Omega H) := fun m => strip H (a - 1 / ((m : ℝ) + 1)) (b + 1 / ((m : ℝ) + 1))
  have le : ∀ m : ℕ, max (a - 1 / ((m : ℝ) + 1)) 0 ≤ min (b + 1 / ((m : ℝ) + 1)) 1 := fun m => by
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
    exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)
  have hS : ∀ m, S m ∈ internals H := fun m => (P_strip hH hi (le m)).1
  have meas : ∀ m, MeasurableSet (S m) := fun m => MeasurableSpace.measurableSet_generateFrom (hS m)
  have anti : Antitone S := fun m n h k hk => by
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div h
    exact ⟨(real_le.mpr (by linarith)).trans hk.1, hk.2.trans (real_le.mpr (by linarith))⟩
  rw [preimage_Icc hH hi]
  refine ⟨MeasurableSet.iInter meas, ?_⟩
  have value : ∀ m, μ (S m) = ENNReal.ofReal
      (min (b + 1 / ((m : ℝ) + 1)) 1 - max (a - 1 / ((m : ℝ) + 1)) 0) := fun m => by
    rw [hμ _ (hS m), (P_strip hH hi (le m)).2]
  have t1 : Tendsto (fun m => μ (S m)) atTop (𝓝 (μ (⋂ m, S m))) :=
    tendsto_measure_iInter_atTop (fun m => (meas m).nullMeasurableSet) anti
      ⟨0, by rw [value]; exact ENNReal.ofReal_ne_top⟩
  have t2 : Tendsto (fun m => μ (S m)) atTop (𝓝 (ENNReal.ofReal (b - a))) := by
    simp_rw [value]
    refine ENNReal.tendsto_ofReal ?_
    have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := ((lim.const_add b).min (tendsto_const_nhds (x := (1 : ℝ)))).sub
      ((lim.const_sub a).max (tendsto_const_nhds (x := (0 : ℝ))))
    rwa [add_zero, sub_zero, min_eq_left h1, max_eq_left h0] at this
  exact tendsto_nhds_unique t1 t2

/-- The same for all intervals, with `[a, b] ∩ [0, 1]`. -/
lemma measure_Icc' (a b : ℝ) : MeasurableSet (point H ⁻¹' Icc a b) ∧
    μ (point H ⁻¹' Icc a b) = volume (Icc a b ∩ Icc 0 1) := by
  have e : point H ⁻¹' Icc a b = point H ⁻¹' Icc (max a 0) (min b 1) := by
    ext k
    have := point_mem hH hi k
    simp only [mem_preimage, mem_Icc, max_le_iff, le_min_iff] at this ⊢
    tauto
  rw [Icc_inter_Icc, e]
  rcases le_or_gt (max a 0) (min b 1) with h | h
  · rw [Real.volume_Icc]
    exact measure_Icc hH hi hμ (le_max_right _ _) h (min_le_right _ _)
  · rw [Icc_eq_empty h.not_ge, preimage_empty]
    simp

omit hμ in
/-- Step 3: the sets `B` for which `π⁻¹(B)` is in the `σ`-algebra form a `σ`-algebra that contains
the intervals. -/
theorem measurable_point (hμ : ∀ A ∈ internals H, μ A = ENNReal.ofReal (P H A)) :
    Measurable (point H) := by
  rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Icc]
  refine measurable_generateFrom ?_
  rintro _ ⟨a, b, -, rfl⟩
  exact (measure_Icc' hH hi hμ a b).1

/-- Step 3: `B ↦ P(π⁻¹(B))` agrees with the length on the intervals, so it is Lebesgue measure. -/
theorem map_point : μ.map (point H) = volume.restrict (Icc 0 1) := by
  symm
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  rw [Measure.restrict_apply measurableSet_Icc,
    Measure.map_apply (measurable_point hH hi hμ) measurableSet_Icc, (measure_Icc' hH hi hμ a b).2]
end Intervals

/-- `logic.nonstandard.loeb.proof`. Loeb's measure for an infinite `H ∈ *ℕ`. -/
theorem loeb (hU : Free U) (hH : H ∈ starNat) (hi : ¬ IsFin H) :
    -- `|A| = [|Aₙ|]` for all representatives, and so `P` is well defined
    (∀ (A : Set (Omega H)) (B : ℕ → Set ℝ), Represents B ((↑) '' A : Set (Hyper U)) →
      P H A = st ((mk fun n => ((B n).ncard : ℝ)) / H)) ∧
    -- (a)
    IsSetAlgebra (internals H) ∧
    (∃ μ : Measure (Omega H), ∀ A ∈ internals H, μ A = ENNReal.ofReal (P H A)) ∧
    -- (b), for each such measure
    (∀ k, point H k ∈ Icc (0 : ℝ) 1) ∧
    ∀ μ : Measure (Omega H), (∀ A ∈ internals H, μ A = ENNReal.ofReal (P H A)) →
      ∀ B ⊆ Icc (0 : ℝ) 1, MeasurableSet B →
        MeasurableSet (point H ⁻¹' B) ∧ μ (point H ⁻¹' B) = volume B := by
  refine ⟨fun A B hB => by rw [P, share, card_eq hB], algebra hH, exists_measure hU hH hi,
    point_mem hH hi, fun μ hμ B hB mB => ⟨measurable_point hH hi hμ mB, ?_⟩⟩
  rw [← Measure.map_apply (measurable_point hH hi hμ) mB, map_point hH hi hμ,
    Measure.restrict_apply mB, inter_eq_self_of_subset_left hB]

end
end Arche.Lessons.Nonstandard.Loeb
