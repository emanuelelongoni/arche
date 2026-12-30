import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Zero

/-! The four comparisons for one observation. The order on risks permits infinite losses. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.One

open MeasureTheory hiding pdf
open ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared
variable {d : ℕ}

open Arche.Lessons.Statistics.SteinParadox

abbrev Rule := V 1 → V 1

def mse (δ : Rule) (t : V 1) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖δ x - t‖ ^ 2) ∂observe t

def Better (δ γ : Rule) := Measurable δ ∧ (∀ t, mse δ t ≤ mse γ t) ∧ ∃ t, mse δ t < mse γ t

lemma risk {δ : Rule} (h : FiniteRisk δ) (t : V 1) :
    mse δ t = ENNReal.ofReal (cost δ t) :=
  (ofReal_integral_eq_lintegral_ofReal (h t) (.of_forall fun _ => sq_nonneg _)).symm

lemma raw (t : V 1) : mse id t = 1 := by rw [risk safe_id.2.1, risk_id]; simp

lemma unbeaten (δ : Rule) : ¬Better δ id := by
  rintro ⟨hm, hl, t, ht⟩
  have hf : FiniteRisk δ := by
    intro s
    refine ⟨((hm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)).mpr ?_⟩
    exact (hl s).trans_lt (by rw [raw]; exact ENNReal.one_lt_top)
  have hs : Safe δ := by
    refine ⟨hm, hf, fun s => ?_⟩
    have le := hl s
    rw [risk hf, risk safe_id.2.1, risk_id] at le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp le
  rw [risk hf, (Zero.admissible hs).2, raw, ENNReal.ofReal_one] at ht
  exact lt_irrefl _ ht

def twice (x : V 1) := (2 : ℝ) • x

lemma linear (t : V 1) :
    (∫ x, x 0 - t 0 ∂observe t) = 0 := by
  rw [observe, embedding.integral_map]
  change (∫ x, x 0 - t 0 ∂law t.ofLp 1) = 0
  rw [integral_comp_eval (μ := fun j => normal (t j) 1) (i := 0)
    (f := fun z => z - t 0) (by fun_prop)]
  have hi : Integrable (fun z : ℝ => z) (normal (t 0) 1) :=
    (memLp_id_gaussianReal (μ := t 0) (v := ((1 : ℝ) ^ 2).toNNReal) 1).integrable le_rfl
  rw [integral_sub hi (integrable_const (t 0))]
  simp

lemma doubled (t : V 1) :
    Integrable (fun x => ‖twice x - t‖ ^ 2) (observe t) ∧ cost twice t = 4 + (t 0) ^ 2 := by
  have hi : Integrable (fun x => x 0 - t 0) (observe t) := by
    rw [observe, embedding.integrable_map_iff]
    exact (dev_memLp t.ofLp 1 0).integrable (by norm_num)
  have hs := (safe_id.2.1 t).const_mul 4
  simp only [id_eq] at hs
  have hg := hi.const_mul (4 * t 0)
  have hc : Integrable (fun _ => (t 0) ^ 2) (observe t) := integrable_const _
  have he (x : V 1) : ‖twice x - t‖ ^ 2 =
      4 * ‖x - t‖ ^ 2 + (4 * t 0) * (x 0 - t 0) + (t 0) ^ 2 := by
    simp [twice, EuclideanSpace.real_norm_sq_eq]
    ring
  unfold cost
  simp_rw [he]
  refine ⟨(hs.add hg).add hc, ?_⟩
  have hp : Integrable (fun x => 4 * ‖x - t‖ ^ 2 + (4 * t 0) * (x 0 - t 0)) (observe t) :=
    hs.add hg
  rw [integral_add hp hc, integral_add hs hg, integral_const_mul, integral_const_mul, linear]
  have hid := risk_id t
  simp only [cost, id_eq, Nat.cast_one] at hid
  simp [hid]

lemma beats_double : Better id twice := by
  have h (t : V 1) : mse id t < mse twice t := by
    rw [risk safe_id.2.1, risk_id, risk (δ := twice) (fun s => (doubled s).1), (doubled t).2,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    norm_num
    linarith [sq_nonneg (t 0)]
  exact ⟨measurable_id, fun t => (h t).le, 0, h 0⟩

def constant (c : V 1) : Rule := fun _ => c
def seven : V 1 := WithLp.toLp 2 ![(7 : ℝ)]

lemma perfect (c : V 1) : mse (constant c) c = 0 := by simp [mse, constant]

lemma incomparable (c : V 1) : ¬Better id (constant c) ∧ ¬Better (constant c) id := by
  refine ⟨fun h => ?_, unbeaten _⟩
  have le := h.2.1 c
  rw [perfect, raw] at le
  exact one_pos.not_ge le

theorem best_at_one_truth :
    (∀ δ, ¬Better δ id) ∧
    mse (constant 0) 0 = 0 ∧ mse (constant 0) 0 < mse id 0 ∧
    mse (constant seven) seven = 0 ∧ mse (constant seven) seven < mse id seven ∧
    ¬Better id (constant 0) ∧ ¬Better id (constant seven) ∧
    Better id twice ∧ (∀ t, mse id t = 1) ∧ FiniteRisk twice ∧
    (∀ t, cost twice t = 4 + (t 0) ^ 2) :=
  ⟨unbeaten, perfect _, by rw [perfect, raw]; exact zero_lt_one,
    perfect _, by rw [perfect, raw]; exact zero_lt_one, (incomparable _).1, (incomparable _).1,
    beats_double, raw, fun t => (doubled t).1, fun t => (doubled t).2⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.One
