import Arche.Lessons.Statistics.SharedB
import Mathlib.Probability.HasLawExists
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Arche.Lessons.Statistics.FalseBootstrap
open SharedB

/-- The largest of the first `n` values, for `n ≥ 1`. -/
def top (x : ℕ → ℝ) (n : ℕ) : ℝ := ⨆ i : Fin n, x i

/-- The largest value of the bootstrap sample with the indices `J`, for `n ≥ 1`. -/
def topStar (x : ℕ → ℝ) (n : ℕ) (J : Fin n → Fin n) : ℝ := ⨆ j : Fin n, x (J j)

/-- The uniform law on `[0,θ]`. -/
def U (θ : ℝ) : Measure ℝ := (ENNReal.ofReal θ)⁻¹ • volume.restrict (Icc 0 θ)

/-- The greatest distance of the two distribution functions. -/
def gap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (θ : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ⨆ t : ℝ, |(boot n).real {J | n * (top (fun i => X i ω) n - topStar (fun i => X i ω) n J) ≤ t} -
    P.real {ω' | n * (θ - top (fun i => X i ω') n) ≤ t}|

/-- The claim: the bootstrap works for the largest value. -/
def Claim : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ), 0 < θ →
    ∀ X : ℕ → Ω → ℝ, Sample P (U θ) X → ∀ᵐ ω ∂P, Tendsto (fun n => gap P X θ n ω) atTop (𝓝 0)

lemma U_prob {θ : ℝ} (hθ : 0 < θ) : IsProbabilityMeasure (U θ) := ⟨by
  have a : ENNReal.ofReal θ ≠ 0 := by simpa using hθ
  simp [U, ENNReal.inv_mul_cancel a ENNReal.ofReal_ne_top]⟩

lemma U_point (θ c : ℝ) : U θ {c} = 0 := by
  have : (volume.restrict (Icc 0 θ)) {c} = 0 :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self (measure_singleton c)
  simp [U, this]

lemma U_above (θ : ℝ) : U θ (Ioi θ) = 0 := by
  have : (volume.restrict (Icc 0 θ)) (Ioi θ) = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioi]
    have : Ioi θ ∩ Icc 0 θ = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false]
      constructor
      · rintro ⟨a, _, b⟩; exact a.not_ge b
      · exact False.elim
    rw [this, measure_empty]
  simp [U, this]

/-- The largest value is attained. -/
lemma top_attained (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) : ∃ i : Fin n, x i = top x n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact exists_eq_ciSup_of_finite (f := fun i : Fin n => x i)

/-- If an index of the largest value is drawn, both largest values agree. -/
lemma topStar_eq (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : x i = top x n)
    {J : Fin n → Fin n} (h : ∃ j, J j = i) : topStar x n J = top x n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, rfl⟩ := h
  apply le_antisymm
  · exact ciSup_le fun j => le_ciSup (f := fun i : Fin n => x i) (finite_range _).bddAbove (J j)
  · rw [← hi]
    exact le_ciSup (f := fun j : Fin n => x (J j)) (finite_range _).bddAbove j

/-- The chance that a given index is not drawn. -/
lemma missed {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (boot n).real {J | ¬ ∃ j, J j = i} = (1 - 1 / (n : ℝ)) ^ n := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have s : {J : Fin n → Fin n | ¬ ∃ j, J j = i} =
      (Fintype.piFinset fun _ : Fin n => Finset.univ.erase i : Finset (Fin n → Fin n)) := by
    ext J; simp
  rw [s, boot, measureReal_def, uniformOn_univ, Measure.count_apply_finset,
    Fintype.card_piFinset_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  push_cast [Nat.cast_sub hn]
  rw [← div_pow, sub_div, div_self n0]

/-- The bootstrap probability of drawing the largest value again. -/
lemma jump (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 - (1 - 1 / (n : ℝ)) ^ n ≤ (boot n).real {J | n * (top x n - topStar x n J) = 0} ∧
    1 - 1 / Real.exp 1 ≤ 1 - (1 - 1 / (n : ℝ)) ^ n := by
  have : NeZero n := ⟨by omega⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i, hi⟩ := top_attained x hn
  constructor
  · rw [← missed hn i, ← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    refine measureReal_mono fun J hJ => ?_
    have h : ∃ j, J j = i := by simpa using hJ
    simp [topStar_eq x hn hi h]
  · have a : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / n)) := by
      have := Real.add_one_le_exp (-(1 / (n : ℝ))); linarith
    have b : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one n0]; exact_mod_cast hn
    have c := pow_le_pow_left₀ b a n
    rw [← Real.exp_natCast_mul, show (n : ℝ) * -(1 / n) = -1 by field_simp, Real.exp_neg,
      ← one_div] at c
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {θ : ℝ}

omit [IsProbabilityMeasure P] in
/-- The law of the largest observation has no atoms. -/
lemma top_point (hX : Sample P (U θ) X) {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    P {ω | top (fun i => X i ω) n = c} = 0 := by
  refine measure_mono_null (t := ⋃ i : Fin n, X i ⁻¹' {c}) ?_ (measure_iUnion_null fun i => ?_)
  · intro ω h
    obtain ⟨i, hi⟩ := top_attained (fun i => X i ω) hn
    exact mem_iUnion.mpr ⟨i, hi.trans h⟩
  · rw [← Measure.map_apply (hX.meas i) (measurableSet_singleton c), hX.law, U_point]

omit [IsProbabilityMeasure P] in
/-- Up to an event of probability zero `n(θ - Mₙ) ≤ 0` means `Mₙ = θ`, and this is a null event. -/
lemma original_zero (hX : Sample P (U θ) X) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | n * (θ - top (fun i => X i ω) n) ≤ 0} = 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have above : P (⋃ i : Fin n, X i ⁻¹' Ioi θ) = 0 := measure_iUnion_null fun i => by
    rw [← Measure.map_apply (hX.meas i) measurableSet_Ioi, hX.law, U_above]
  rw [measureReal_def, measure_mono_null (t := {ω | top (fun i => X i ω) n = θ} ∪
    ⋃ i : Fin n, X i ⁻¹' Ioi θ) ?_ (measure_union_null (top_point hX hn θ) above),
    ENNReal.toReal_zero]
  intro ω h
  have h : (n : ℝ) * (θ - top (fun i => X i ω) n) ≤ 0 := h
  have le : θ ≤ top (fun i => X i ω) n := by
    by_contra c
    exact (mul_pos n0 (sub_pos.mpr (not_le.mp c))).not_ge h
  rcases le.eq_or_lt with e | l
  · exact Or.inl e.symm
  · obtain ⟨i, hi⟩ := top_attained (fun i => X i ω) hn
    exact Or.inr (mem_iUnion.mpr ⟨i, l.trans_eq hi.symm⟩)

/-- At `t = 0` the two distribution functions differ by at least `1 - 1/e`. -/
lemma gap_large (hX : Sample P (U θ) X) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    1 - 1 / Real.exp 1 ≤ gap P X θ n ω := by
  have : NeZero n := ⟨by omega⟩
  let x : ℕ → ℝ := fun i => X i ω
  have bd : BddAbove (range fun t : ℝ =>
      |(boot n).real {J | n * (top x n - topStar x n J) ≤ t} -
        P.real {ω' | n * (θ - top (fun i => X i ω') n) ≤ t}|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    have a := measureReal_nonneg (μ := boot n) (s := {J | n * (top x n - topStar x n J) ≤ t})
    have b := measureReal_le_one (μ := boot n) (s := {J | n * (top x n - topStar x n J) ≤ t})
    have c := measureReal_nonneg (μ := P) (s := {ω' | n * (θ - top (fun i => X i ω') n) ≤ t})
    have d := measureReal_le_one (μ := P) (s := {ω' | n * (θ - top (fun i => X i ω') n) ≤ t})
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have z := le_ciSup bd 0
  have j := jump x hn
  have m : (boot n).real {J | n * (top x n - topStar x n J) = 0} ≤
      (boot n).real {J | n * (top x n - topStar x n J) ≤ 0} :=
    measureReal_mono fun J hJ => le_of_eq hJ
  simp only [original_zero hX hn, sub_zero] at z
  exact (j.2.trans (j.1.trans m)).trans ((le_abs_self _).trans z)

lemma large : (0.6 : ℝ) < 1 - 1 / Real.exp 1 := by
  have e := Real.exp_one_gt_d9
  have : 1 / Real.exp 1 < 0.4 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
  linarith

/-- prob.statistics.false-bootstrap.witness. The greatest distance is more than `0.6` for every
sample size and every outcome, so the claim is false. The last part is the closing remark: the
law of `n(θ - Mₙ)` has no jump, while the bootstrap has a jump at zero. -/
theorem witness :
    (∀ θ : ℝ, 0 < θ → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : ℕ → Ω → ℝ), Sample P (U θ) X) ∧
    ¬ Claim ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ)
      (X : ℕ → Ω → ℝ), Sample P (U θ) X → ∀ n : ℕ, 1 ≤ n →
      (∀ ω, 1 - 1 / Real.exp 1 ≤ gap P X θ n ω ∧ 0.6 < gap P X θ n ω) ∧
      (∀ t : ℝ, P.real {ω | n * (θ - top (fun i => X i ω) n) = t} = 0) ∧
      ∀ ω, 1 - 1 / Real.exp 1 ≤ (boot n).real
        {J | n * (top (fun i => X i ω) n - topStar (fun i => X i ω) n J) = 0} := by
  have ex : ∀ θ : ℝ, 0 < θ → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : ℕ → Ω → ℝ), Sample P (U θ) X := fun θ hθ => by
    have := U_prob hθ
    obtain ⟨Ω, i, P, X, m, l, ind, pr⟩ := exists_iid ℕ (U θ)
    exact ⟨Ω, i, P, pr, X, m, ind, fun i => (l i).map_eq⟩
  refine ⟨ex, fun claim => ?_, fun P _ θ X hX n hn => ⟨fun ω => ⟨gap_large hX hn ω,
    large.trans_le (gap_large hX hn ω)⟩, fun t => ?_, fun ω => ?_⟩⟩
  · obtain ⟨Ω, i, P, pr, X, hX⟩ := ex 1 one_pos
    obtain ⟨ω, h⟩ := (claim P 1 one_pos X hX).exists
    have := ge_of_tendsto h (eventually_atTop.mpr ⟨1, fun n hn => gap_large hX hn ω⟩)
    linarith [large]
  · have n0 : (n : ℝ) ≠ 0 := by positivity
    have s : {ω | n * (θ - top (fun i => X i ω) n) = t} =
        {ω | top (fun i => X i ω) n = θ - t / n} := by
      ext ω
      simp only [mem_ofPred_eq]
      constructor
      · intro h; rw [← h]; field_simp; ring
      · intro h; rw [h]; field_simp; ring
    rw [s, measureReal_def, top_point hX hn, ENNReal.toReal_zero]
  · exact (jump (fun i => X i ω) hn).2.trans (jump (fun i => X i ω) hn).1

end Arche.Lessons.Statistics.FalseBootstrap
