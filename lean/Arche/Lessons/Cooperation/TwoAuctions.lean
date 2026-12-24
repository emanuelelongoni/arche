import Arche.Lessons.Cooperation.Revenue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Layercake

/-! Two bidders with independent uniform numbers: the auctions with the first and with the second
price both bring one third on average. The bidders `1, 2` of the text are `0, 1` here. -/

namespace Arche.Lessons.Cooperation.TwoAuctions
open MeasureTheory ProbabilityTheory Set Revenue

/-- Bidder `i` has the higher number. Equal numbers are given to bidder `0`. -/
def Wins (i : Fin 2) (t : Fin 2 → Icc (0 : ℝ) 1) : Prop :=
  if i = 0 then t 1 ≤ t 0 else t 0 < t 1

noncomputable instance (i : Fin 2) (t : Fin 2 → Icc (0 : ℝ) 1) : Decidable (Wins i t) :=
  Classical.dec _

lemma measurable_wins (i : Fin 2) : MeasurableSet {t | Wins i t} := by
  fin_cases i
  · exact measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)
  · exact measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)

/-- The auction in which the winner pays `c i t`. -/
noncomputable def auction (c : Fin 2 → (Fin 2 → Icc (0 : ℝ) 1) → ℝ) (hc : ∀ i, Measurable (c i))
    (hb : ∀ i t, |c i t| ≤ 1) : Mechanism 0 1 (Fin 2) where
  q i t := if Wins i t then 1 else 0
  p i t := if Wins i t then c i t else 0
  measurable_q i := measurable_const.ite (measurable_wins i) measurable_const
  measurable_p i := (hc i).ite (measurable_wins i) measurable_const
  q_nonneg i t := by split_ifs <;> norm_num
  q_le_one i t := by split_ifs <;> norm_num
  p_bounded i := ⟨1, fun t => by split_ifs; exacts [hb i t, by simp]⟩

lemma abs_le_one (x : Icc (0 : ℝ) 1) : |(x : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg x.2.1]; exact x.2.2

/-- Second price: both bid their numbers, and the winner pays the number of the other one. -/
noncomputable def second : Mechanism 0 1 (Fin 2) :=
  auction (fun i t => t (1 - i)) (fun _ => measurable_subtypeVal.comp (measurable_pi_apply _))
    fun _ _ => abs_le_one _

/-- First price: both bid half of their numbers, and the winner pays the own bid. -/
noncomputable def first : Mechanism 0 1 (Fin 2) :=
  auction (fun i t => t i / 2)
    (fun _ => (measurable_subtypeVal.comp (measurable_pi_apply _)).div_const 2)
    fun i t => by
      have := (t i).2.1
      have := (t i).2.2
      rw [abs_of_nonneg (by linarith)]; linarith

/-- In both auctions the object is always sold; the payments add up to the lower number, and to
half of the higher number. -/
lemma sum_payments (t : Fin 2 → Icc (0 : ℝ) 1) :
    ∑ i, second.p i t = min (t 0 : ℝ) (t 1) ∧ ∑ i, first.p i t = 1 / 2 * max (t 0 : ℝ) (t 1) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  change (if Wins 0 t then (t 1 : ℝ) else 0) + (if Wins 1 t then (t 0 : ℝ) else 0) = _ ∧
    (if Wins 0 t then (t 0 : ℝ) / 2 else 0) + (if Wins 1 t then (t 1 : ℝ) / 2 else 0) = _
  rcases le_or_gt (t 1) (t 0) with h | h
  · have h0 : Wins 0 t := h
    have h1 : ¬ Wins 1 t := not_lt.mpr h
    have h' : (t 1 : ℝ) ≤ t 0 := h
    simp only [h0, h1, ite_true, ite_false, min_eq_right h', max_eq_left h']
    constructor <;> ring
  · have h0 : ¬ Wins 0 t := not_le.mpr h
    have h1 : Wins 1 t := h
    have h' : (t 0 : ℝ) ≤ t 1 := le_of_lt h
    simp only [h0, h1, ite_true, ite_false, min_eq_left h', max_eq_right h']
    constructor <;> ring

variable {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}

section Uniform
variable {X : Ω → Icc (0 : ℝ) 1} (hX : Measurable X) (uniform : Measure.map X ℙ = volume)
include hX uniform

/-- An integral over the event `X ≤ s`, for a uniform number `X`. -/
lemma cutoff {G : ℝ → ℝ} (hG : Measurable G) (s : Icc (0 : ℝ) 1) :
    ∫ ω, (if X ω ≤ s then G (X ω) else 0) ∂ℙ = ∫ x in (0 : ℝ)..s, G x := by
  have m : Measurable (indicator (Iic (s : ℝ)) G) := hG.indicator measurableSet_Iic
  calc _ = ∫ ω, indicator (Iic (s : ℝ)) G (X ω) ∂ℙ := rfl
    _ = ∫ x, indicator (Iic (s : ℝ)) G ((x : Icc (0 : ℝ) 1) : ℝ) := by
        rw [← uniform]
        exact (integral_map hX.aemeasurable
          (f := fun x : Icc (0 : ℝ) 1 => indicator (Iic (s : ℝ)) G x)
          (m.comp measurable_subtypeVal).aestronglyMeasurable).symm
    _ = ∫ x in Icc (0 : ℝ) 1, indicator (Iic (s : ℝ)) G x :=
        unitInterval.measurePreserving_subtypeVal.integral_comp
          unitInterval.measurableEmbedding_subtypeVal _
    _ = ∫ x in Icc (0 : ℝ) s, G x := by
        rw [setIntegral_indicator measurableSet_Iic]
        congr 2
        ext x
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans s.2.2⟩, h.2⟩⟩
    _ = _ := by rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le s.2.1]

/-- A single value has the probability `0`, so ties do not matter. -/
lemma no_tie (s : Icc (0 : ℝ) 1) : ∀ᵐ ω ∂ℙ, X ω ≠ s := by
  have : ∀ᵐ x ∂(Measure.map X ℙ), x ≠ s := by rw [uniform]; exact Measure.ae_ne _ s
  exact ae_of_ae_map hX.aemeasurable this

lemma cutoff_lt {G : ℝ → ℝ} (hG : Measurable G) (s : Icc (0 : ℝ) 1) :
    ∫ ω, (if X ω < s then G (X ω) else 0) ∂ℙ = ∫ x in (0 : ℝ)..s, G x := by
  rw [← cutoff hX uniform hG s]
  refine integral_congr_ae ?_
  filter_upwards [no_tie hX uniform s] with ω h
  simp only [h.le_iff_lt]

lemma prob_le (s : Icc (0 : ℝ) 1) : ℙ.real {ω | X ω ≤ s} = s := by
  have : ℙ {ω | X ω ≤ s} = Measure.map X ℙ (Iic s) := (Measure.map_apply hX measurableSet_Iic).symm
  rw [measureReal_def, this, uniform, unitInterval.volume_Iic, ENNReal.toReal_ofReal s.2.1]

lemma prob_gt (s : Icc (0 : ℝ) 1) : ℙ.real {ω | s < X ω} = 1 - s := by
  have : ℙ {ω | s < X ω} = Measure.map X ℙ (Ioi s) := (Measure.map_apply hX measurableSet_Ioi).symm
  rw [measureReal_def, this, uniform, unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr s.2.2)]

/-- The bid `β ≤ 1/2` wins against half of a uniform number with the probability `2β`, whoever
gets the object if the bids are equal. -/
lemma win_probability {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) :
    ℙ.real {ω | (X ω : ℝ) / 2 < β} = 2 * β ∧ ℙ.real {ω | (X ω : ℝ) / 2 ≤ β} = 2 * β := by
  let s : Icc (0 : ℝ) 1 := ⟨2 * β, by linarith, by linarith⟩
  have le : ℙ.real {ω | (X ω : ℝ) / 2 ≤ β} = 2 * β := by
    refine Eq.trans ?_ (prob_le hX uniform s)
    congr 1; ext ω
    change (X ω : ℝ) / 2 ≤ β ↔ (X ω : ℝ) ≤ 2 * β
    constructor <;> intro h <;> linarith
  refine ⟨?_, le⟩
  rw [← le]
  refine measureReal_congr ?_
  filter_upwards [no_tie hX uniform s] with ω h
  have h' : (X ω : ℝ) ≠ 2 * β := fun e => h (Subtype.ext e)
  refine lt_iff_le_and_ne.trans (and_iff_left fun e => h' ?_)
  linarith

end Uniform

/-- The expected utility of a bidder with the number `t` who bids `β` against the bid `X/2` and
pays the own bid. -/
noncomputable def firstUtility (ℙ : Measure Ω) (X : Ω → Icc (0 : ℝ) 1) (t β : ℝ) : ℝ :=
  ∫ ω, (if (X ω : ℝ) / 2 < β then t - β else 0) ∂ℙ

lemma firstUtility_eq {X : Ω → Icc (0 : ℝ) 1} (hX : Measurable X) (t β : ℝ) :
    firstUtility ℙ X t β = (t - β) * ℙ.real {ω | (X ω : ℝ) / 2 < β} := by
  have m : MeasurableSet {ω | (X ω : ℝ) / 2 < β} :=
    measurableSet_lt ((measurable_subtypeVal.comp hX).div_const 2) measurable_const
  have := integral_indicator_const (μ := ℙ) (t - β) m
  rw [smul_eq_mul, mul_comm] at this
  exact this

/-- Halving is the best answer to halving. -/
lemma halving [IsProbabilityMeasure ℙ] {X : Ω → Icc (0 : ℝ) 1} (hX : Measurable X) (uniform : Measure.map X ℙ = volume)
    (t : Icc (0 : ℝ) 1) :
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → firstUtility ℙ X t β = (t - β) * (2 * β) ∧
      firstUtility ℙ X t β = (t : ℝ) ^ 2 / 2 - 2 * (β - t / 2) ^ 2) ∧
    (∀ β : ℝ, 1 / 2 < β → firstUtility ℙ X t β = t - β ∧
      firstUtility ℙ X t β < firstUtility ℙ X t (1 / 2)) ∧
    (∀ β : ℝ, 0 ≤ β → β ≠ t / 2 → firstUtility ℙ X t β < firstUtility ℙ X t (t / 2)) := by
  have t0 := t.2.1
  have t1 := t.2.2
  have small : ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → firstUtility ℙ X t β = (t - β) * (2 * β) :=
    fun β h0 h1 => by rw [firstUtility_eq hX, (win_probability hX uniform h0 h1).1]
  have large : ∀ β : ℝ, 1 / 2 < β → firstUtility ℙ X t β = t - β := fun β h => by
    have : {ω | (X ω : ℝ) / 2 < β} = univ := eq_univ_of_forall fun ω => by
      have := (X ω).2.2
      change (X ω : ℝ) / 2 < β
      linarith
    rw [firstUtility_eq hX, this, probReal_univ, mul_one]
  have half : firstUtility ℙ X t (1 / 2) = t - 1 / 2 := by
    rw [small _ (by norm_num) le_rfl]; ring
  have own : firstUtility ℙ X t (t / 2) = (t : ℝ) ^ 2 / 2 := by
    rw [small _ (by linarith) (by linarith)]; ring
  refine ⟨fun β h0 h1 => ⟨small β h0 h1, by rw [small β h0 h1]; ring⟩,
    fun β h => ⟨large β h, by rw [large β h, half]; linarith⟩, fun β h0 hne => ?_⟩
  rw [own]
  rcases le_or_gt β (1 / 2) with h | h
  · rw [small β h0 h]
    have : 0 < (β - t / 2) ^ 2 := by have := sub_ne_zero.mpr hne; positivity
    nlinarith
  · rw [large β h]
    nlinarith [sq_nonneg ((t : ℝ) - 1)]

variable [IsProbabilityMeasure ℙ]

/-- The expectation of a number in `[0,1]` as the integral of its tail probabilities. -/
lemma tail {Y : Ω → ℝ} (hY : Measurable Y) (h0 : ∀ ω, 0 ≤ Y ω) (h1 : ∀ ω, Y ω ≤ 1) :
    ∫ ω, Y ω ∂ℙ = ∫ s in (0 : ℝ)..1, ℙ.real {ω | s < Y ω} := by
  have int : Integrable Y ℙ := Integrable.of_bound hY.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact h1 ω)
  rw [int.integral_eq_integral_meas_lt (ae_of_all _ h0), intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x hx => hx.1) fun s hs => ?_)
  have : {ω | s < Y ω} = ∅ := eq_empty_of_forall_notMem fun ω (h : s < Y ω) =>
    hs.2 ⟨hs.1, h.le.trans (h1 ω)⟩
  rw [this, measureReal_empty]

variable {T : Fin 2 → Ω → Icc (0 : ℝ) 1} (hT : ∀ i, Measurable (T i)) (ind : iIndepFun T ℙ)
  (uniform : ∀ i, Measure.map (T i) ℙ = volume)
include hT uniform

section Expectations
include ind

/-- The expectation of the lower number. -/
lemma expect_min : (∀ s : Icc (0 : ℝ) 1,
      ℙ.real {ω | (s : ℝ) < min (T 0 ω : ℝ) (T 1 ω)} = (1 - s) ^ 2) ∧
    ∫ ω, min (T 0 ω : ℝ) (T 1 ω) ∂ℙ = ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 := by
  have pair : IndepFun (T 0) (T 1) ℙ := ind.indepFun (by decide)
  have prob : ∀ s : Icc (0 : ℝ) 1,
      ℙ.real {ω | (s : ℝ) < min (T 0 ω : ℝ) (T 1 ω)} = (1 - s) ^ 2 := fun s => by
    have : {ω | (s : ℝ) < min (T 0 ω : ℝ) (T 1 ω)} = T 0 ⁻¹' Ioi s ∩ T 1 ⁻¹' Ioi s := by
      ext ω; exact lt_min_iff (a := (T 0 ω : ℝ)) (b := (T 1 ω : ℝ)) (c := (s : ℝ))
    have h0 := prob_gt (hT 0) (uniform 0) s
    have h1 := prob_gt (hT 1) (uniform 1) s
    rw [measureReal_def] at h0 h1
    rw [this, measureReal_def, pair.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi
      measurableSet_Ioi, ENNReal.toReal_mul, sq]
    exact congrArg₂ (· * ·) h0 h1
  refine ⟨prob, ?_⟩
  have mm : Measurable fun ω => min (T 0 ω : ℝ) (T 1 ω) :=
    (measurable_subtypeVal.comp (hT 0)).min (measurable_subtypeVal.comp (hT 1))
  rw [tail mm
    (fun ω => le_min (T 0 ω).2.1 (T 1 ω).2.1) fun ω => (min_le_left _ _).trans (T 0 ω).2.2]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact prob ⟨s, hs⟩

/-- The expectation of the higher number. -/
lemma expect_max : ∫ ω, max (T 0 ω : ℝ) (T 1 ω) ∂ℙ = 1 - ∫ s in (0 : ℝ)..1, s ^ 2 := by
  have pair : IndepFun (T 0) (T 1) ℙ := ind.indepFun (by decide)
  have mm : Measurable fun ω => max (T 0 ω : ℝ) (T 1 ω) :=
    (measurable_subtypeVal.comp (hT 0)).max (measurable_subtypeVal.comp (hT 1))
  rw [tail mm (fun ω => (T 0 ω).2.1.trans (le_max_left _ _))
    fun ω => max_le (T 0 ω).2.2 (T 1 ω).2.2]
  have : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) = 1 - ∫ s in (0 : ℝ)..1, s ^ 2 := by
    rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
  rw [← this]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  let s' : Icc (0 : ℝ) 1 := ⟨s, hs⟩
  have e : {ω | s < max (T 0 ω : ℝ) (T 1 ω)} = (T 0 ⁻¹' Iic s' ∩ T 1 ⁻¹' Iic s')ᶜ := by
    ext ω
    change s < max (T 0 ω : ℝ) (T 1 ω) ↔ ¬ ((T 0 ω : ℝ) ≤ s ∧ (T 1 ω : ℝ) ≤ s)
    rw [← max_le_iff, not_le]
  have h0 := prob_le (hT 0) (uniform 0) s'
  have h1 := prob_le (hT 1) (uniform 1) s'
  rw [measureReal_def] at h0 h1
  change ℙ.real {ω | s < max (T 0 ω : ℝ) (T 1 ω)} = 1 - s ^ 2
  rw [e, probReal_compl_eq_one_sub ((hT 0 measurableSet_Iic).inter (hT 1 measurableSet_Iic)),
    measureReal_def, pair.measure_inter_preimage_eq_mul _ _ measurableSet_Iic
      measurableSet_Iic, ENNReal.toReal_mul, sq]
  exact congrArg (1 - ·) (congrArg₂ (· * ·) h0 h1)

end Expectations

omit [IsProbabilityMeasure ℙ] in
/-- What a bidder with the number `s` expects if the payment of the winner is `G` of the number
of the other bidder. -/
lemma interim_eq {G : ℝ → ℝ} (hG : Measurable G) (i : Fin 2) (s : Icc (0 : ℝ) 1) :
    interim ℙ T (fun t => if Wins i t then G (t (1 - i)) else 0) i s =
      ∫ x in (0 : ℝ)..s, G x := by
  fin_cases i
  · rw [← cutoff (hT 1) (uniform 1) hG s]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [Wins]
  · rw [← cutoff_lt (hT 0) (uniform 0) hG s]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [Wins]

omit [IsProbabilityMeasure ℙ] in
lemma auction_Q {c : Fin 2 → (Fin 2 → Icc (0 : ℝ) 1) → ℝ} (hc : ∀ i, Measurable (c i))
    (hb : ∀ i t, |c i t| ≤ 1) (i : Fin 2) (s : Icc (0 : ℝ) 1) :
    (auction c hc hb).Q ℙ T i s = s := by
  have := interim_eq hT uniform (G := fun _ => 1) measurable_const i s
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at this
  exact this

omit [IsProbabilityMeasure ℙ] in
lemma second_M (i : Fin 2) (s : Icc (0 : ℝ) 1) :
    second.M ℙ T i s = ∫ x in (0 : ℝ)..s, x :=
  interim_eq hT uniform measurable_id i s

omit [IsProbabilityMeasure ℙ] in
lemma first_M (i : Fin 2) (s : Icc (0 : ℝ) 1) : first.M ℙ T i s = s * (s / 2) := by
  have := interim_eq hT uniform (G := fun _ => (s : ℝ) / 2) measurable_const i s
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [first, auction]

omit [IsProbabilityMeasure ℙ] hT uniform in
/-- Both auctions are incentive compatible, and a bidder with the number `0` has the utility `0`. -/
lemma compatible {m : Mechanism 0 1 (Fin 2)} (hQ : ∀ i s, m.Q ℙ T i s = s)
    (hM : ∀ i s, m.M ℙ T i s = (s : ℝ) ^ 2 / 2) :
    m.Compatible ℙ T ∧ ∀ i, m.U ℙ T i ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  refine ⟨fun i s t => ?_, fun i => ?_⟩
  · rw [Mechanism.U, hQ, hQ, hM, hM]
    nlinarith [sq_nonneg ((t : ℝ) - s)]
  · rw [Mechanism.U, hM]; norm_num

omit uniform in
include ind in
/-- The theorem on the revenue gives the expected payment from the chance to win. -/
lemma payment_from_revenue {m : Mechanism 0 1 (Fin 2)} (hc : m.Compatible ℙ T)
    (hQ : ∀ i s, m.Q ℙ T i s = s) (hU : ∀ i, m.U ℙ T i ⟨0, le_rfl, zero_le_one⟩ = 0)
    (i : Fin 2) (t : Icc (0 : ℝ) 1) :
    m.M ℙ T i t = (t : ℝ) ^ 2 - ∫ s in (0 : ℝ)..t, s := by
  rw [((revenue zero_lt_one T hT ind).1 m hc i).2 t, hQ, hU, sub_zero, sq]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.2.1] at hs
  have mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans t.2.2⟩
  change IccExtend _ _ s = s
  rw [IccExtend_of_mem _ _ mem, hQ]

include ind in
/-- comb.cooperation.eg-two-auctions: both auctions bring `1/3` on average, halving is an
equilibrium for the first price, and the expected payment of a bidder with the number `t` is
`t²/2` by the theorem on the revenue and by direct computation. -/
theorem two_auctions :
    -- the second price
    ((∀ s : Icc (0 : ℝ) 1, ℙ.real {ω | (s : ℝ) < min (T 0 ω : ℝ) (T 1 ω)} = (1 - s) ^ 2) ∧
      ∫ ω, ∑ i, second.p i (fun j => T j ω) ∂ℙ = ∫ ω, min (T 0 ω : ℝ) (T 1 ω) ∂ℙ ∧
      ∫ ω, min (T 0 ω : ℝ) (T 1 ω) ∂ℙ = ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 ∧
      ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 = 1 / 3) ∧
    -- the first price: halving is the best answer to halving
    (∀ i, (∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ℙ.real {ω | (T i ω : ℝ) / 2 < β} = 2 * β ∧
        ℙ.real {ω | (T i ω : ℝ) / 2 ≤ β} = 2 * β) ∧
      ∀ t : Icc (0 : ℝ) 1,
      (∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → firstUtility ℙ (T i) t β = (t - β) * (2 * β) ∧
        firstUtility ℙ (T i) t β = (t : ℝ) ^ 2 / 2 - 2 * (β - t / 2) ^ 2) ∧
      (∀ β : ℝ, 1 / 2 < β → firstUtility ℙ (T i) t β = t - β ∧
        firstUtility ℙ (T i) t β < firstUtility ℙ (T i) t (1 / 2)) ∧
      (∀ β : ℝ, 0 ≤ β → β ≠ t / 2 →
        firstUtility ℙ (T i) t β < firstUtility ℙ (T i) t (t / 2))) ∧
    (∫ ω, ∑ i, first.p i (fun j => T j ω) ∂ℙ = 1 / 2 * ∫ ω, max (T 0 ω : ℝ) (T 1 ω) ∂ℙ ∧
      ∫ ω, max (T 0 ω : ℝ) (T 1 ω) ∂ℙ = 1 - ∫ s in (0 : ℝ)..1, s ^ 2 ∧
      1 / 2 * (1 - ∫ s in (0 : ℝ)..1, s ^ 2) = 1 / 3) ∧
    -- the comparison
    (∀ m, m = first ∨ m = second → m.Compatible ℙ T ∧ ∀ i, (∀ t, m.Q ℙ T i t = t) ∧
      m.U ℙ T i ⟨0, le_rfl, zero_le_one⟩ = 0 ∧
      ∀ t : Icc (0 : ℝ) 1, m.M ℙ T i t = (t : ℝ) ^ 2 - ∫ s in (0 : ℝ)..t, s) ∧
    (∀ t : Icc (0 : ℝ) 1, (t : ℝ) ^ 2 - ∫ s in (0 : ℝ)..t, s = (t : ℝ) ^ 2 / 2) ∧
    (∀ i (t : Icc (0 : ℝ) 1), first.M ℙ T i t = t * (t / 2) ∧
      second.M ℙ T i t = ∫ s in (0 : ℝ)..t, s) := by
  have sq_int : ∫ s in (0 : ℝ)..1, s ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
  refine ⟨⟨(expect_min hT ind uniform).1, ?_, (expect_min hT ind uniform).2, ?_⟩, fun i =>
    ⟨fun β h0 h1 => win_probability (hT i) (uniform i) h0 h1, halving (hT i) (uniform i)⟩,
    ⟨?_, expect_max hT ind uniform, by rw [sq_int]; norm_num⟩, ?_, ?_,
    fun i t => ⟨first_M hT uniform i t, second_M hT uniform i t⟩⟩
  · exact integral_congr_ae (ae_of_all _ fun ω => (sum_payments _).1)
  · rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ 2) 1, sub_self, sub_zero, sq_int]
  · rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => (sum_payments _).2)
  · rintro m hm
    have hQ : ∀ i s, m.Q ℙ T i s = s := by
      rcases hm with rfl | rfl
      · exact auction_Q hT uniform _ _
      · exact auction_Q hT uniform _ _
    have hM : ∀ i s, m.M ℙ T i s = (s : ℝ) ^ 2 / 2 := by
      rcases hm with rfl | rfl
      · intro i s; rw [first_M hT uniform]; ring
      · intro i s; rw [second_M hT uniform, integral_id]; ring
    obtain ⟨hc, hU⟩ := compatible hQ hM
    exact ⟨hc, fun i => ⟨hQ i, hU i, payment_from_revenue hT ind hc hQ hU i⟩⟩
  · intro t; rw [integral_id]; ring

end Arche.Lessons.Cooperation.TwoAuctions
