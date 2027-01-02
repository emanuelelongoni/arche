import Arche.Lessons.Statistics.CramerRaoCoin

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket2.Risk
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open Arche.Lessons.Statistics.Defs Arche.Lessons.Statistics.CramerRao
open Arche.Lessons.Statistics.CramerRaoCoin
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def mse (P : Measure Ω) (T : Ω → ℝ) (θ : ℝ) := ∫ x, (T x - θ)^2 ∂P

lemma decomp (T : Ω → ℝ) (θ : ℝ) (h : MemLp T 2 P) :
    mse P T θ = Var[T; P] + ((∫ x, T x ∂P) - θ)^2 := by
  have v := variance_eq_sub (h.sub (memLp_const θ))
  change Var[fun x => T x - θ; P] = mse P T θ - (∫ x, T x - θ ∂P)^2 at v
  rw [variance_sub_const h.aestronglyMeasurable, integral_sub (h.integrable one_le_two) (integrable_const θ)] at v
  simp at v
  linarith

def average (X : Fin 4 → Ω → ℝ) (ω : Ω) := (1 / 4 : ℝ) * (∑ i, X i ω)

theorem variance_plus_bias (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) :
    (∀ T : Ω → ℝ, MemLp T 2 P → (∫ x, T x ∂P) = θ → Var[T; P] = 9 → mse P T θ = 9) ∧
    (∀ T : Ω → ℝ, MemLp T 2 P → (∫ x, T x ∂P) = θ - 2 → Var[T; P] = 4 → mse P T θ = 8) ∧
    (∀ X : Fin 4 → Ω → ℝ, (∀ i, MemLp (X i) 2 P) → iIndepFun X P →
      (∀ i, (∫ x, X i x ∂P) = θ) → (∀ i, Var[X i; P] = 16) →
      Var[average X; P] = 4 ∧ (∫ x, average X x + 1 ∂P) = θ + 1 ∧
      mse P (fun x => average X x + 1) θ = 5) := by
  refine ⟨fun T h e v => ?_, fun T h e v => ?_, fun X h ind e v => ?_⟩
  · rw [decomp T θ h, e, v]; ring
  · rw [decomp T θ h, e, v]; ring
  have ha : MemLp (average X) 2 P :=
    (memLp_finsetSum Finset.univ (fun i _ => h i)).const_mul _
  have va : Var[average X; P] = 4 := by
    have q := IndepFun.variance_sum (s := Finset.univ) (X := X) (fun i _ => h i)
      (fun _ _ _ _ ne => ind.indepFun ne)
    unfold average
    rw [variance_const_mul]
    rw [show (fun ω => ∑ i, X i ω) = ∑ i, X i by ext ω; simp]
    rw [q]
    simp [v]
    norm_num
  have ea : (∫ x, average X x + 1 ∂P) = θ + 1 := by
    rw [integral_add (ha.integrable one_le_two) (integrable_const _)]
    unfold average
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (h i).integrable one_le_two)]
    simp [e]
  refine ⟨va, ea, ?_⟩
  rw [decomp (fun x => average X x + 1) θ (ha.add (memLp_const 1)), variance_add_const ha.aestronglyMeasurable, va, ea]
  ring

def first (x : Fin 2 → Bool) : ℝ := if x 0 then 1 else 0

lemma first_mean {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ x, first x ∂tosses 2 t) = t := by
  have := coin_prob (unit ht)
  refine (integral_comp_eval (μ := fun _ : Fin 2 => coin t) (i := 0)
    (f := fun b : Bool => if b then (1 : ℝ) else 0) Measurable.of_discrete.aestronglyMeasurable).trans ?_
  rw [(coin_density (unit ht)).integral_eq, integral_count]
  simp [coinMass]

lemma efficient (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < info (tosses 2) (prodDensity coinMass 2) t ∧
    info (tosses 2) (prodDensity coinMass 2) t < ∞ ∧
    (∫ x, proportion 2 x ∂tosses 2 t) = t ∧
    Var[proportion 2; tosses 2 t] = 1 / (info (tosses 2) (prodDensity coinMass 2) t).toReal := by
  have pos := ht.1
  have sub := sub_pos.mpr ht.2
  have i : info (tosses 2) (prodDensity coinMass 2) t =
      ENNReal.ofReal (2 / (t * (1 - t))) := by
    unfold tosses
    rw [info_prod smoothOne ht (by rw [info_coin ht]; exact ENNReal.ofReal_lt_top),
      info_coin ht, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [i, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top,
    proportion_mean (by decide) ht, ?_⟩
  rw [((coinExample ht).2.2.2.2 2 (by decide)).2.2]
  push_cast
  field_simp

lemma four_better (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x, proportion 4 x ∂tosses 4 t) = t ∧
    Var[proportion 4; tosses 4 t] < Var[proportion 2; tosses 2 t] := by
  refine ⟨proportion_mean (by decide) ht, ?_⟩
  rw [((coinExample ht).2.2.2.2 2 (by decide)).2.2, ((coinExample ht).2.2.2.2 4 (by decide)).2.2]
  push_cast
  linarith [mul_pos ht.1 (sub_pos.mpr ht.2)]

/-- Each observation consists of a pair of independent coin tosses. A second such
observation gives four tosses. On the particular draw (tails, heads), reporting the
first toss alone is closer than reporting the efficient proportion when t = 1/8. -/
theorem what_the_limit_says :
    (∀ {μ : Measure Ω} [SigmaFinite μ] {Θ : Set ℝ} {Q : ℝ → Measure Ω}
      {p : ℝ → Ω → ℝ} {T S : Ω → ℝ},
      Smooth μ Θ Q p S → Measurable S → (∀ t ∈ Θ, Integrable (fun x => S x ^ 2) (Q t)) →
      (∀ t ∈ Θ, ∫ x, S x ∂Q t = t) →
      (∀ t ∈ Θ, Var[T; Q t] = 1 / (info Q p t).toReal) →
      ∀ t ∈ Θ, 0 < info Q p t → info Q p t < ∞ → Var[T; Q t] ≤ Var[S; Q t]) ∧
    Smooth (Measure.pi fun _ : Fin 2 => (Measure.count : Measure Bool)) (Ioo 0 1)
      (tosses 2) (prodDensity coinMass 2) (proportion 2) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, 0 < info (tosses 2) (prodDensity coinMass 2) t ∧
      info (tosses 2) (prodDensity coinMass 2) t < ∞ ∧
      (∫ x, proportion 2 x ∂tosses 2 t) = t ∧
      Var[proportion 2; tosses 2 t] = 1 / (info (tosses 2) (prodDensity coinMass 2) t).toReal) ∧
    mse (tosses 2 (1/8)) (fun _ => 1/8) (1/8) < mse (tosses 2 (1/8)) (proportion 2) (1/8) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, (∫ x, proportion 4 x ∂tosses 4 t) = t ∧
      Var[proportion 4; tosses 4 t] < Var[proportion 2; tosses 2 t]) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, (∫ x, first x ∂tosses 2 t) = t) ∧
    (let x := ![false, true]
     0 < (tosses 2 (1/8)).real {x} ∧ |first x - 1/8| < |proportion 2 x - 1/8|) := by
  refine ⟨?_, smooth _, efficient, ?_, four_better, fun _ h => first_mean h, ?_⟩
  · intro μ _ Θ Q p T S hs hm hi hu hv t ht h0 hfin
    rw [hv t ht]
    exact (cramerRao.1 hs hm hi).2.1 hu t ht h0 hfin
  · have ht : (1/8 : ℝ) ∈ Ioo 0 1 := by norm_num
    have := coin_prob (unit ht)
    have h := variance_eq_integral (μ := tosses 2 (1/8)) (X := proportion 2)
      Measurable.of_discrete.aemeasurable
    rw [proportion_mean (by decide) ht] at h
    unfold mse
    rw [← h, ((coinExample ht).2.2.2.2 2 (by decide)).2.2]
    norm_num
  · dsimp only
    rw [tosses_singleton (by norm_num)]
    have n : heads ![false, true] = 1 := by decide
    norm_num [first, proportion, n]

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket2.Risk
