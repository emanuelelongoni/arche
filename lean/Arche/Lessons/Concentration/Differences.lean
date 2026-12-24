import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Martingale.Basic
import Arche.Lessons.Concentration.Shared

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open Filter hiding join
open scoped Classical
namespace Arche.Lessons.Concentration.Differences

/-- Hoeffding's estimate for the variable with mean `0` that takes only the values `a` and `a+c`. -/
lemma two_values {a c : ℝ} (hc : 0 < c) (ha : a ≤ 0) (hac : 0 ≤ a + c) (s : ℝ) :
    ((a + c) * exp (s * a) - a * exp (s * (a + c))) / c ≤ exp (s ^ 2 * c ^ 2 / 8) := by
  let p := ENNReal.ofReal ((a + c) / c)
  let q := ENNReal.ofReal (-a / c)
  let ν : Measure ℝ := p • Measure.dirac a + q • Measure.dirac (a + c)
  have hp : 0 ≤ (a + c) / c := by positivity
  have hq : 0 ≤ -a / c := div_nonneg (by linarith) hc.le
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, p, q]
    rw [← ENNReal.ofReal_add hp hq, ← add_div, show a + c + -a = c by ring, div_self hc.ne',
      ENNReal.ofReal_one]⟩
  have mean (F : ℝ → ℝ) : ∫ x, F x ∂ν = (a + c) / c * F a + -a / c * F (a + c) := by
    rw [integral_add_measure (Integrable.smul_measure (integrable_dirac (by simp)) (by simp [p]))
      (Integrable.smul_measure (integrable_dirac (by simp)) (by simp [q])), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp [p, q, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq]
  have sub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := ν) (X := fun x => x)
    (a := a) (b := a + c) aemeasurable_id (by
      rw [ae_iff]
      simp only [ν, add_apply, smul_apply, smul_eq_mul]
      simp [Measure.dirac_apply, hc.le])
    (by rw [mean]; field_simp; ring)
  have h := sub.mgf_le s
  rw [mgf, mean] at h
  convert h using 1
  · field_simp; ring
  · congr 1
    simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, norm_eq_abs,
      abs_of_pos hc, NNReal.coe_ofNat]
    ring

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma integrable_end [IsFiniteMeasure P] (hm : m ≤ m0) {D A : Ω → ℝ} {c : ℝ} (hD : Integrable D P)
    (hA : Measurable[m] A) (low : ∀ᵐ ω ∂P, A ω ≤ D ω)
    (high : ∀ᵐ ω ∂P, D ω ≤ A ω + c) : Integrable A P := by
  refine Integrable.mono' (hD.abs.add (integrable_const c))
    (hA.mono hm le_rfl).aestronglyMeasurable ?_
  filter_upwards [low, high] with ω h1 h2
  simp only [Pi.add_apply, norm_eq_abs]
  rw [abs_le]
  constructor <;> cases abs_cases (D ω) <;> linarith

/-- The mean of the step given the past is zero, so zero lies between the ends. -/
lemma ends (hm : m ≤ m0) {D A : Ω → ℝ} {c : ℝ} (hD : Integrable D P)
    (hA : Measurable[m] A) (zero : P[D | m] =ᵐ[P] 0) (low : ∀ᵐ ω ∂P, A ω ≤ D ω)
    (high : ∀ᵐ ω ∂P, D ω ≤ A ω + c) : ∀ᵐ ω ∂P, A ω ≤ 0 ∧ 0 ≤ A ω + c := by
  have hAi := integrable_end hm hD hA low high
  have hA' : P[A | m] = A := condExp_of_stronglyMeasurable hm hA.stronglyMeasurable hAi
  have a0 : ∀ᵐ ω ∂P, A ω ≤ 0 := by
    filter_upwards [condExp_mono (m := m) hAi hD low, zero] with ω h1 h2
    rw [hA', h2] at h1; exact h1
  have ac : ∀ᵐ ω ∂P, 0 ≤ A ω + c := by
    have hi : Integrable (fun ω => A ω + c) P := hAi.add (integrable_const c)
    have e : P[fun ω => A ω + c | m] = fun ω => A ω + c :=
      condExp_of_stronglyMeasurable hm (hA.add_const c).stronglyMeasurable hi
    filter_upwards [condExp_mono (m := m) hD hi high, zero] with ω h1 h2
    rw [e, h2] at h1; exact h1
  filter_upwards [a0, ac] with ω h1 h2 using ⟨h1, h2⟩

/-- The exponential bound for one step, given the past. -/
lemma conditional (hm : m ≤ m0) {D A : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hD : Integrable D P)
    (hA : Measurable[m] A) (zero : P[D | m] =ᵐ[P] 0) (low : ∀ᵐ ω ∂P, A ω ≤ D ω)
    (high : ∀ᵐ ω ∂P, D ω ≤ A ω + c) (s : ℝ) :
    P[fun ω => exp (s * D ω) | m] ≤ᵐ[P] fun _ => exp (s ^ 2 * c ^ 2 / 8) := by
  have mid := ends hm hD hA zero low high
  have a0 : ∀ᵐ ω ∂P, A ω ≤ 0 := mid.mono fun _ h => h.1
  have ac : ∀ᵐ ω ∂P, 0 ≤ A ω + c := mid.mono fun _ h => h.2
  rcases hc.eq_or_lt with rfl | hc
  · have : (fun ω => exp (s * D ω)) =ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [low, high, a0, ac] with ω h1 h2 h3 h4
      rw [show D ω = 0 by linarith]; simp
    refine (condExp_congr_ae this).trans_le ?_
    rw [condExp_const hm]
    exact Eventually.of_forall fun _ => by simp
  let U : Ω → ℝ := fun ω => ((A ω + c) * exp (s * A ω) - A ω * exp (s * (A ω + c))) / c
  let V : Ω → ℝ := fun ω => (exp (s * (A ω + c)) - exp (s * A ω)) / c
  have hU : Measurable[m] U := by fun_prop
  have hV : Measurable[m] V := by fun_prop
  have small (t : ℝ) (ht : |t| ≤ c) : exp (s * t) ≤ exp (|s| * c) :=
    exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul s t).trans_le
      (mul_le_mul_of_nonneg_left ht (abs_nonneg s))))
  have Ab : ∀ᵐ ω ∂P, |A ω| ≤ c ∧ |A ω + c| ≤ c := by
    filter_upwards [a0, ac] with ω h1 h2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have Vb : ∀ᵐ ω ∂P, ‖V ω‖ ≤ exp (|s| * c) / c := by
    filter_upwards [Ab] with ω h
    simp only [V, norm_div, norm_eq_abs, abs_of_pos hc]
    gcongr
    rw [abs_le]
    constructor <;> linarith [small _ h.1, small _ h.2, exp_pos (s * A ω), exp_pos (s * (A ω + c))]
  have Ui : Integrable U P := by
    refine Integrable.mono' (integrable_const (exp (s ^ 2 * c ^ 2 / 8)))
      (hU.mono hm le_rfl).aestronglyMeasurable ?_
    filter_upwards [a0, ac] with ω h1 h2
    have : 0 ≤ U ω := div_nonneg (by
      nlinarith [mul_nonneg h2 (exp_pos (s * A ω)).le,
        mul_nonneg (neg_nonneg.mpr h1) (exp_pos (s * (A ω + c))).le]) hc.le
    rw [norm_of_nonneg this]
    exact two_values hc h1 h2 s
  have VDi : Integrable (V * D) P :=
    hD.bdd_mul (hV.mono hm le_rfl).aestronglyMeasurable Vb
  -- convexity: the exponential function lies below the line through its values at the ends
  have chord : ∀ᵐ ω ∂P, exp (s * D ω) ≤ (U + V * D) ω := by
    filter_upwards [low, high] with ω h1 h2
    have hw : (A ω + c - D ω) / c + (D ω - A ω) / c = 1 := by field_simp; ring
    have := convexOn_exp.2 (mem_univ (s * A ω)) (mem_univ (s * (A ω + c)))
      (div_nonneg (by linarith : 0 ≤ A ω + c - D ω) hc.le)
      (div_nonneg (by linarith : 0 ≤ D ω - A ω) hc.le) hw
    simp only [smul_eq_mul] at this
    refine (le_of_eq (congrArg exp ?_)).trans (this.trans (le_of_eq ?_))
    · field_simp; ring
    · simp only [Pi.add_apply, Pi.mul_apply, U, V]; field_simp; ring
  have Ei : Integrable (fun ω => exp (s * D ω)) P := by
    refine Integrable.mono' (Ui.add VDi)
      (measurable_exp.comp_aemeasurable (hD.aemeasurable.const_mul s)).aestronglyMeasurable ?_
    filter_upwards [chord] with ω h
    rwa [norm_of_nonneg (exp_pos _).le]
  filter_upwards [condExp_mono (m := m) Ei (Ui.add VDi) chord, condExp_add Ui VDi m,
    condExp_mul_of_stronglyMeasurable_left hV.stronglyMeasurable VDi hD, zero, a0, ac]
    with ω h1 h2 h3 h4 h5 h6
  rw [h2, Pi.add_apply, h3, Pi.mul_apply, h4,
    condExp_of_stronglyMeasurable hm hU.stronglyMeasurable Ui] at h1
  simp only [Pi.zero_apply, mul_zero, add_zero] at h1
  exact h1.trans (two_values hc h5 h6 s)

variable {n : ℕ} {ℱ : Filtration (Fin (n + 1)) m0} {M : Fin (n + 1) → Ω → ℝ} {A : Fin n → Ω → ℝ}
  {c : Fin n → ℝ}

omit [IsProbabilityMeasure P] in
/-- The mean of a step given the past is zero. -/
lemma increment [IsFiniteMeasure P] (hM : Martingale M ℱ P) (j : Fin n) :
    P[fun ω => M j.succ ω - M j.castSucc ω | ℱ j.castSucc] =ᵐ[P] 0 := by
  filter_upwards [condExp_sub (hM.integrable j.succ) (hM.integrable j.castSucc) (ℱ j.castSucc),
    hM.condExp_ae_eq (Fin.castSucc_lt_succ (i := j)).le] with ω h1 h2
  have h3 := condExp_of_stronglyMeasurable (ℱ.le j.castSucc) (hM.stronglyMeasurable j.castSucc)
    (hM.integrable j.castSucc)
  change (P[M j.succ - M j.castSucc | ℱ j.castSucc]) ω = 0
  rw [h1, Pi.sub_apply, h2, h3, sub_self]

/-- The exponential mean after `t` steps, by induction on `t`. -/
lemma exponential (hM : Martingale M ℱ P) (hc : ∀ i, 0 ≤ c i)
    (hA : ∀ i, Measurable[ℱ i.castSucc] (A i))
    (low : ∀ i, ∀ᵐ ω ∂P, A i ω ≤ M i.succ ω - M i.castSucc ω)
    (high : ∀ i, ∀ᵐ ω ∂P, M i.succ ω - M i.castSucc ω ≤ A i ω + c i) (s : ℝ) (t : Fin (n + 1)) :
    Integrable (fun ω => exp (s * (M t ω - M 0 ω))) P ∧
      ∫ ω, exp (s * (M t ω - M 0 ω)) ∂P ≤
        exp (s ^ 2 * (∑ i with Fin.castSucc i < t, c i ^ 2) / 8) := by
  have int (t : Fin (n + 1)) (hB : ∃ B, ∀ᵐ ω ∂P, |M t ω - M 0 ω| ≤ B) :
      Integrable (fun ω => exp (s * (M t ω - M 0 ω))) P := by
    obtain ⟨B, hB⟩ := hB
    have hi := ((hM.integrable t).sub (hM.integrable 0)).aemeasurable
    refine Integrable.mono' (integrable_const (exp (|s| * B)))
      (measurable_exp.comp_aemeasurable (hi.const_mul s)).aestronglyMeasurable ?_
    filter_upwards [hB] with ω h
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left h (abs_nonneg s))))
  suffices (∃ B, ∀ᵐ ω ∂P, |M t ω - M 0 ω| ≤ B) ∧ ∫ ω, exp (s * (M t ω - M 0 ω)) ∂P ≤
      exp (s ^ 2 * (∑ i with Fin.castSucc i < t, c i ^ 2) / 8) from ⟨int t this.1, this.2⟩
  induction t using Fin.induction with
  | zero => exact ⟨⟨0, by simp⟩, by simp⟩
  | succ j ih =>
    obtain ⟨hB, ih⟩ := ih
    let D : Ω → ℝ := fun ω => M j.succ ω - M j.castSucc ω
    let G : Ω → ℝ := fun ω => exp (s * (M j.castSucc ω - M 0 ω))
    have hm := ℱ.le j.castSucc
    have hD : Integrable D P := (hM.integrable _).sub (hM.integrable _)
    have zero : P[D | ℱ j.castSucc] =ᵐ[P] 0 := increment hM j
    have hB' : ∃ B, ∀ᵐ ω ∂P, |M j.succ ω - M 0 ω| ≤ B := by
      obtain ⟨B, hB⟩ := hB
      refine ⟨B + c j, ?_⟩
      filter_upwards [hB, ends hm hD (hA j) zero (low j) (high j), low j, high j]
        with ω h1 h2 h3 h4
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine ⟨hB', ?_⟩
    have hG : Measurable[ℱ j.castSucc] G := by
      have h0 : Measurable[ℱ j.castSucc] (M 0) :=
        (hM.stronglyMeasurable 0).measurable.mono (ℱ.mono (Fin.zero_le _)) le_rfl
      exact measurable_exp.comp
        (((hM.stronglyMeasurable j.castSucc).measurable.sub h0).const_mul s)
    have split : (fun ω => exp (s * (M j.succ ω - M 0 ω))) = G * fun ω => exp (s * D ω) := by
      funext ω
      simp only [Pi.mul_apply, G, D, ← exp_add]
      congr 1; ring
    have GE : Integrable (G * fun ω => exp (s * D ω)) P := split ▸ int j.succ hB'
    have Ei : Integrable (fun ω => exp (s * D ω)) P := by
      refine Integrable.mono' (integrable_const (exp (|s| * c j)))
        (measurable_exp.comp_aemeasurable (hD.aemeasurable.const_mul s)).aestronglyMeasurable ?_
      filter_upwards [ends hm hD (hA j) zero (low j) (high j), low j, high j] with ω h2 h3 h4
      rw [norm_of_nonneg (exp_pos _).le]
      refine exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg s))))
      constructor <;> simp only [D] <;> linarith [h2.1, h2.2]
    have pull := condExp_mul_of_stronglyMeasurable_left hG.stronglyMeasurable GE Ei
    have bound := conditional hm (hc j) hD (hA j) zero (low j) (high j) s
    calc ∫ ω, exp (s * (M j.succ ω - M 0 ω)) ∂P
        = ∫ ω, (P[G * fun ω => exp (s * D ω) | ℱ j.castSucc]) ω ∂P := by
          rw [integral_condExp hm, split]
      _ ≤ ∫ ω, G ω * exp (s ^ 2 * c j ^ 2 / 8) ∂P := by
          refine integral_mono_ae integrable_condExp ((int _ hB).mul_const _) ?_
          filter_upwards [pull, bound] with ω h1 h2
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = (∫ ω, G ω ∂P) * exp (s ^ 2 * c j ^ 2 / 8) := integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (exp_pos _).le
      _ = _ := by
          have : Finset.univ.filter (fun i : Fin n => i.castSucc < j.succ) =
              insert j (Finset.univ.filter fun i : Fin n => i.castSucc < j.castSucc) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
            omega
          rw [this, Finset.sum_insert (by simp), ← exp_add]
          congr 1; ring

/-- prob.concentration.differences.proof, step 1, part (a) of the theorem. -/
theorem martingale (hM : Martingale M ℱ P) (hc : ∀ i, 0 ≤ c i)
    (hA : ∀ i, Measurable[ℱ i.castSucc] (A i))
    (low : ∀ i, ∀ᵐ ω ∂P, A i ω ≤ M i.succ ω - M i.castSucc ω)
    (high : ∀ i, ∀ᵐ ω ∂P, M i.succ ω - M i.castSucc ω ≤ A i ω + c i)
    (pos : 0 < ∑ i, c i ^ 2) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ M (Fin.last n) ω - M 0 ω} ≤ exp (-2 * r ^ 2 / ∑ i, c i ^ 2) := by
  obtain ⟨hi, he⟩ := exponential hM hc hA low high (4 * r / ∑ i, c i ^ 2) (Fin.last n)
  have := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => M (Fin.last n) ω - M 0 ω) r
    (div_nonneg (by linarith) pos.le : 0 ≤ 4 * r / ∑ i, c i ^ 2) hi
  refine this.trans ((mul_le_mul_of_nonneg_left he (exp_pos _).le).trans (le_of_eq ?_))
  rw [← exp_add, Finset.filter_true_of_mem fun i _ => Fin.castSucc_lt_last i]
  congr 1
  field_simp
  ring

/-! ### Functions of independent variables -/

open Shared

/-- The essential infimum over one variable depends measurably on the others. -/
lemma measurable_essInf {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {g : α → β → ℝ} (hg : Measurable fun p : α × β => g p.1 p.2)
    {B : ℝ} (hB : ∀ x y, |g x y| ≤ B) : Measurable fun x => essInf (g x) ν := by
  refine measurable_of_Ioi fun a => ?_
  have e : (fun x => essInf (g x) ν) ⁻¹' Ioi a =
      ⋃ q : {q : ℚ // a < q}, {x | ν {y | g x y < q} = 0} := by
    ext x
    have bdd : BddAbove {a | ν {y | g x y < a} = 0} := by
      refine ⟨B, fun b hb => le_of_not_gt fun h => ?_⟩
      have : {y | g x y < b} = univ := eq_univ_of_forall fun y =>
        lt_of_le_of_lt (le_abs_self _) ((hB x y).trans_lt h)
      simp [this] at hb
    have ne : {a | ν {y | g x y < a} = 0}.Nonempty := by
      refine ⟨-B, ?_⟩
      have : {y | g x y < -B} = ∅ := eq_empty_of_forall_notMem fun y (hy : g x y < -B) =>
        absurd (abs_le.mp (hB x y)).1 (not_le.mpr hy)
      simp [this]
    simp only [mem_preimage, mem_Ioi, essInf_eq_sSup, lt_csSup_iff bdd ne, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨b, hb, hab⟩
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
      exact ⟨⟨q, h1⟩, measure_mono_null (fun y (hy : g x y < q) => hy.trans h2) hb⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, hq, q.2⟩
  rw [e]
  refine MeasurableSet.iUnion fun q => ?_
  have : MeasurableSet {p : α × β | g p.1 p.2 < q} := measurableSet_lt hg measurable_const
  exact measurable_measure_prodMk_left this (measurableSet_singleton 0)

variable {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
  [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, E i) → ℝ}

/-- The places that are known at the time `t`. -/
def before (t : Fin (n + 1)) : Set (Fin n) := {i | i.castSucc < t}

/-- The σ-algebras generated by the first variables. -/
def past (E : Fin n → Type*) [∀ i, MeasurableSpace (E i)] :
    Filtration (Fin (n + 1)) (MeasurableSpace.pi : MeasurableSpace (∀ i, E i)) where
  seq t := known E (before t)
  mono' _ _ h := known_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := known_le _

/-- The means `f_t` of `f` after the first `t` variables have been revealed form a martingale. -/
lemma revealed (hm : Measurable f) (hf : Integrable f (Measure.pi μ)) :
    Martingale (fun t => mean μ (before t) f) (past E) (Measure.pi μ) := by
  refine ⟨fun t => (measurable_mean_known μ _ hm).stronglyMeasurable, @fun s t h => ?_⟩
  refine (condExp_congr_ae (mean_eq_condExp μ (before t) hm hf)).trans ?_
  exact (condExp_condExp_of_le ((past E).mono h) (known_le _)).trans
    (mean_eq_condExp μ (before s) hm hf).symm

lemma mean_abs_le {B : ℝ} (hB : ∀ x, |f x| ≤ B) (S : Set (Fin n)) (x : ∀ i, E i) :
    |mean μ S f x| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi μ) (f := fun y => f (join S x y))
    (Eventually.of_forall fun y => hB _)
  simpa [mean] using this

/-- The means `f_t` vary with a single variable by no more than `f`. -/
lemma mean_change {c : Fin n → ℝ} (hm : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (change : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) (S : Set (Fin n)) {i : Fin n}
    {x y : ∀ i, E i} (h : ∀ j, j ≠ i → x j = y j) : |mean μ S f x - mean μ S f y| ≤ c i := by
  have int (x) : Integrable (fun z => f (join S x z)) (Measure.pi μ) :=
    Integrable.of_bound (hm.comp ((measurable_join S).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable B
      (Eventually.of_forall fun z => hB _)
  unfold mean
  rw [← integral_sub (int x) (int y)]
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi μ)
    (f := fun z => f (join S x z) - f (join S y z)) (C := c i)
    (Eventually.of_forall fun z => change i _ _ fun j hj => by simp only [join, h j hj])
  simpa using this

/-- The theorem of McDiarmid on the product space. -/
lemma product {c : Fin n → ℝ} (hm : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (change : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    (pos : 0 < ∑ i, c i ^ 2) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi μ).real {x | r ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      exp (-2 * r ^ 2 / ∑ i, c i ^ 2) := by
  have hf : Integrable f (Measure.pi μ) :=
    Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall hB)
  have ne : Nonempty (∀ i, E i) := ⟨fun i => (μ i).nonempty_of_neZero.some⟩
  obtain ⟨x0⟩ := ne
  let M := fun t => mean μ (before t) f
  -- the essential infimum of `f_{i+1}` over the variable at the place `i`
  let L (i : Fin n) (x : ∀ i, E i) : ℝ := essInf (fun v => M i.succ (Function.update x i v)) (μ i)
  have hMm (t) : Measurable (M t) := measurable_mean μ _ hm
  have hup (i : Fin n) : Measurable fun p : (∀ i, E i) × E i => Function.update p.1 i p.2 := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_fst
  have Lm (i) : Measurable (L i) := measurable_essInf (μ i) ((hMm i.succ).comp (hup i))
    (fun x v => mean_abs_le μ hB _ _)
  have Lknown (i : Fin n) : Measurable[past E i.castSucc] (L i) := by
    refine measurable_of_join (Lm i) fun x y => ?_
    refine congrArg (fun g => essInf g (μ i)) (funext fun v => ?_)
    change mean μ (before i.succ) f _ = mean μ (before i.succ) f _
    rw [← mean_join μ (before i.succ) f (Function.update x i v)
      (Function.update (join (before i.castSucc) x y) i v)]
    refine congrArg (mean μ _ f) (funext fun j => ?_)
    by_cases h : j = i
    · subst h; simp [join, before]
    · have : j ∈ before i.succ ↔ j ∈ before i.castSucc := by
        simp only [before, mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        have := Fin.val_ne_of_ne h
        omega
      by_cases hj : j ∈ before i.castSucc <;> simp [join, this, hj, h]
  have bound (i : Fin n) (x) : IsBoundedUnder (· ≥ ·) (ae (μ i))
      (fun v => M i.succ (Function.update x i v)) :=
    isBoundedUnder_of ⟨-B, fun v => (abs_le.mp (mean_abs_le μ hB _ _)).1⟩
  have bound' (i : Fin n) (x) : IsBoundedUnder (· ≤ ·) (ae (μ i))
      (fun v => M i.succ (Function.update x i v)) :=
    isBoundedUnder_of ⟨B, fun v => (abs_le.mp (mean_abs_le μ hB _ _)).2⟩
  have low (i : Fin n) : ∀ᵐ x ∂Measure.pi μ, L i x ≤ M i.succ x := by
    have hs : MeasurableSet {x | L i x ≤ M i.succ x} := measurableSet_le (Lm i) (hMm _)
    rw [← (preserving_join μ {i}ᶜ).map_eq,
      ae_map_iff (measurable_join _).aemeasurable hs,
      Measure.ae_prod_iff_ae_ae (p := fun p => L i (join {i}ᶜ p.1 p.2) ≤ M i.succ (join {i}ᶜ p.1 p.2))
        (measurable_join _ hs)]
    refine Eventually.of_forall fun x => ?_
    have h : ∀ᵐ v ∂μ i, L i x ≤ M i.succ (Function.update x i v) := ae_essInf_le (bound i x)
    filter_upwards [(measurePreserving_eval μ i).quasiMeasurePreserving.ae h] with y hy
    have e : join {i}ᶜ x y = Function.update x i (y i) := by
      funext j
      by_cases h : j = i
      · subst h; simp [join]
      · simp [join, h]
    have e' : L i (Function.update x i (y i)) = L i x := by simp [L]
    simpa [e, e'] using hy
  have high (i : Fin n) (x) : M i.succ x ≤ L i x + c i := by
    have : M i.succ x - c i ≤ L i x := by
      refine le_essInf_of_ae_le _ (Eventually.of_forall fun v => ?_) (bound' i x).isCoboundedUnder_ge
      have := mean_change μ hm hB change (before i.succ) (i := i) (x := x)
        (y := Function.update x i v) (fun j hj => (Function.update_of_ne hj _ _).symm)
      have := (abs_le.mp this).2
      simp only [M]; linarith
    linarith
  have := martingale (revealed μ hm hf) (c := c)
    (A := fun i x => L i x - M i.castSucc x)
    (fun i => (abs_nonneg _).trans (change i x0 x0 fun _ _ => rfl))
    (fun i => (Lknown i).sub (measurable_mean_known μ _ hm))
    (fun i => (low i).mono fun x h => sub_le_sub_right h _)
    (fun i => Eventually.of_forall fun x => by have := high i x; simp only [M] at *; linarith)
    pos hr
  have last : before (Fin.last n) = univ := eq_univ_of_forall fun i => Fin.castSucc_lt_last i
  have zero : before (0 : Fin (n + 1)) = ∅ := eq_empty_of_forall_notMem fun i hi => by
    simp [before] at hi
  simpa only [last, zero, mean_univ, mean_empty] using this

/-- prob.concentration.differences.proof, step 2, part (b): the theorem of McDiarmid. -/
theorem mcdiarmid {X : ∀ i, Ω → E i} (hX : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (hm : Measurable f) (bounded : ∃ B, ∀ x, |f x| ≤ B) {c : Fin n → ℝ}
    (change : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    (pos : 0 < ∑ i, c i ^ 2) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ f (fun i => X i ω) - ∫ ω, f (fun i => X i ω) ∂P} ≤
      exp (-2 * r ^ 2 / ∑ i, c i ^ 2) := by
  obtain ⟨B, hB⟩ := bounded
  have (i : Fin n) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  have law := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).mp ind
  have hX' : Measurable fun ω i => X i ω := Measurable.of_eval hX
  have := product (fun i => P.map (X i)) hm hB change pos hr
  rw [← law, integral_map hX'.aemeasurable hm.aestronglyMeasurable, map_measureReal_apply hX'
    (measurableSet_le measurable_const (hm.sub_const _))] at this
  exact this

/-- prob.concentration.differences.proof: both parts of the theorem together. -/
theorem both {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {c : Fin n → ℝ} (pos : 0 < ∑ i, c i ^ 2) {r : ℝ} (hr : 0 ≤ r) :
    (∀ (ℱ : Filtration (Fin (n + 1)) m0) (M : Fin (n + 1) → Ω → ℝ) (A : Fin n → Ω → ℝ),
      Martingale M ℱ P → (∀ i, 0 ≤ c i) → (∀ i, Measurable[ℱ i.castSucc] (A i)) →
      (∀ i, ∀ᵐ ω ∂P, A i ω ≤ M i.succ ω - M i.castSucc ω) →
      (∀ i, ∀ᵐ ω ∂P, M i.succ ω - M i.castSucc ω ≤ A i ω + c i) →
      P.real {ω | r ≤ M (Fin.last n) ω - M 0 ω} ≤ exp (-2 * r ^ 2 / ∑ i, c i ^ 2)) ∧
    ∀ (E : Fin n → Type*) [∀ i, MeasurableSpace (E i)] (f : (∀ i, E i) → ℝ)
      (X : ∀ i, Ω → E i), (∀ i, Measurable (X i)) → iIndepFun X P → Measurable f →
      (∃ B, ∀ x, |f x| ≤ B) →
      (∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) →
      P.real {ω | r ≤ f (fun i => X i ω) - ∫ ω, f (fun i => X i ω) ∂P} ≤
        exp (-2 * r ^ 2 / ∑ i, c i ^ 2) :=
  ⟨fun _ _ _ hM hc hA low high => martingale hM hc hA low high pos hr,
    fun _ _ _ _ hX ind hm bounded change => mcdiarmid hX ind hm bounded change pos hr⟩

end Arche.Lessons.Concentration.Differences
