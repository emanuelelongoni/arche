import Arche.Lessons.Next.N12Averages.Lead
import Mathlib.Probability.Independence.InfinitePi

/-!
# Heads and tails do not even out

The claim `prob.averages.false-paid-back` and its refutation, for every sequence of independent fair
tosses on every probability space.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.LeadPaidBack
open MeasureTheory ProbabilityTheory Finset Filter Lead

/-- The claim: one `K` bounds the difference after `n` tosses with a chance of at least `1/2`,
for every `n ≥ 1`. -/
def Claim {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Bool) : Prop :=
  ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → 1 / 2 ≤ μ.real {ω | |(lead X (range n) ω : ℝ)| ≤ K}

/-- One fair toss. -/
def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- Endless tosses of a fair coin exist, so the refutation is not about nothing. -/
theorem endless : FairTosses (Measure.infinitePi fun _ : ℕ => coin) fun i ω => ω i where
  meas i := measurable_pi_apply i
  indep := iIndepFun_infinitePi (X := fun _ b => b) fun _ => measurable_id
  heads i := by
    have k := (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) i).measure_preimage
      (measurableSet_singleton (α := Bool) true).nullMeasurableSet
    have e : {ω : ℕ → Bool | ω i = true} = Function.eval i ⁻¹' ({true} : Set Bool) := rfl
    rw [measureReal_def, e, k]
    simp [coin]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Bool}

/-- At most `K + 1` values, each with a chance of at most `1/√(n+1)`. -/
lemma small (h : FairTosses μ X) {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    μ.real {ω | |(lead X (range n) ω : ℝ)| ≤ K} ≤ (K + 1) / √(n + 1) := by
  simpa using lead_near (range n) h hK

/-- For `n ≥ 4 (K+1)²` the bound is smaller than `1/2`. -/
lemma below_half (h : FairTosses μ X) {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (hn : 4 * (K + 1) ^ 2 ≤ n) :
    μ.real {ω | |(lead X (range n) ω : ℝ)| ≤ K} < 1 / 2 := by
  refine (small h hK n).trans_lt ?_
  have k : 2 * (K + 1) < √((n : ℝ) + 1) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  linarith

/-- For every bound the chance of staying below it tends to zero. -/
lemma vanishes (h : FairTosses μ X) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => μ.real {ω | |(lead X (range n) ω : ℝ)| ≤ K}) atTop (nhds 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (small h hK) ?_
  refine Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp ?_) _
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

omit [MeasurableSpace Ω] in
/-- The share of heads is `1/2 + D_n / (2n)`. -/
lemma share (X : ℕ → Ω → Bool) (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    (heads X (range n) ω : ℝ) / n = 1 / 2 + lead X (range n) ω / (2 * n) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  rw [lead_eq]
  push_cast [card_range]
  field_simp
  ring

/-- `prob.averages.false-paid-back.witness`. No `K` has the property that is claimed: the chance of
`|D_n| ≤ K` is below `1/2` for all `n ≥ 4 (K+1)²`, and it tends to `0`. The share of heads is
`1/2 + D_n / (2n)`. Such tosses exist. -/
theorem not_paid_back :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → Bool), FairTosses μ X →
      ¬ Claim μ X ∧
      (∀ K : ℝ, 0 ≤ K →
        (∀ n : ℕ, 4 * (K + 1) ^ 2 ≤ n →
          μ.real {ω | |(lead X (range n) ω : ℝ)| ≤ K} ≤ (K + 1) / √(n + 1) ∧
          (K + 1) / √((n : ℝ) + 1) < 1 / 2) ∧
        Tendsto (fun n : ℕ => μ.real {ω | |(lead X (range n) ω : ℝ)| ≤ K}) atTop (nhds 0)) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ω,
        (heads X (range n) ω : ℝ) / n = 1 / 2 + lead X (range n) ω / (2 * n)) ∧
    ∃ (μ : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → Bool),
      IsProbabilityMeasure μ ∧ FairTosses μ X := by
  refine ⟨fun Ω _ μ _ X h => ⟨?_, fun K hK => ⟨fun n hn => ⟨small h hK n, ?_⟩, vanishes h hK⟩,
    share X⟩, _, _, inferInstance, endless⟩
  · rintro ⟨K, hK⟩
    -- a negative `K` may be replaced by `0`
    obtain ⟨n, hn⟩ := exists_nat_ge (4 * (max K 0 + 1) ^ 2)
    have m0 := le_max_right K 0
    have n1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have up : μ.real {ω | |(lead X (range n) ω : ℝ)| ≤ K} ≤
        μ.real {ω | |(lead X (range n) ω : ℝ)| ≤ max K 0} :=
      measureReal_mono (fun ω (a : _ ≤ _) => a.trans (le_max_left K 0)) (measure_ne_top _ _)
    linarith [hK n n1, below_half h m0 n hn]
  · have k : 2 * (K + 1) < √((n : ℝ) + 1) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith

end Arche.Lessons.Next.N12Averages.LeadPaidBack
