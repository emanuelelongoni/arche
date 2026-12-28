import Mathlib

namespace Arche.Lessons.Astra.AnaRates3.Doses

open Real Set Filter Finset
open scoped Topology
noncomputable section

/-- Each inter-dose interval starts immediately after a tablet and ends
immediately before the next one. -/
def Decay (a τ : ℝ) (x : ℝ → ℝ) :=
  ContinuousOn x (Icc 0 τ) ∧ ∀ t ∈ Ioo 0 τ, HasDerivAt x (-a * x t) t

/-- The integrating factor from ana.rates.memory in the homogeneous case. -/
lemma factor {a τ : ℝ} (ht : 0 < τ) {x : ℝ → ℝ} (hx : Decay a τ x) :
    x τ = exp (-a * τ) * x 0 := by
  let y := fun t => exp (a * t) * x t
  have cy : ContinuousOn y (Icc 0 τ) := ContinuousOn.mul (by fun_prop) hx.1
  have dy (t : ℝ) (h : t ∈ Ioo 0 τ) : HasDerivAt y 0 t := by
    refine ((((hasDerivAt_id' t).const_mul a).exp).mul (hx.2 t h)).congr_deriv ?_
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f' := fun _ => (0 : ℝ)) ht.le cy (fun t h => (dy t h).hasDerivWithinAt)
    intervalIntegrable_const
  have e : exp (a * τ) * x τ = x 0 := by simpa [y, sub_eq_zero] using eq.symm
  rw [← e, ← mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul]

/-- Index zero is before any dose. After the first dose D all later doses are d. -/
def amount (q d D : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => D
  | n + 2 => q * amount q d D (n+1) + d

def Run (a τ d D : ℝ) (X : ℕ → ℝ) :=
  X 0 = 0 ∧ X 1 = D ∧ ∀ n : ℕ, ∃ x : ℝ → ℝ, Decay a τ x ∧
    x 0 = X (n+1) ∧ X (n+2) = x τ + d

lemma model {a τ : ℝ} (ht : 0 < τ) (d D : ℝ) (X : ℕ → ℝ) :
    Run a τ d D X ↔ X = amount (exp (-a * τ)) d D := by
  constructor
  · rintro ⟨hz, hf, step⟩
    funext n
    cases n with
    | zero => exact hz
    | succ n =>
      induction n with
      | zero => exact hf
      | succ n ih =>
        obtain ⟨x, hx, init, next⟩ := step n
        rw [next, factor ht hx, init, ih]
        rfl
  · rintro rfl
    refine ⟨rfl, rfl, fun n => ?_⟩
    let z := amount (exp (-a * τ)) d D (n+1)
    refine ⟨fun t => exp (-a * t) * z, ⟨by fun_prop, fun t _ => ?_⟩,
      by simp [z], rfl⟩
    refine ((((hasDerivAt_id' t).const_mul (-a)).exp).mul_const z).congr_deriv ?_
    ring

lemma series (q d : ℝ) (n : ℕ) :
    amount q d d n = d * ∑ i ∈ range n, q^i := by
  induction n with
  | zero => simp [amount]
  | succ n ih =>
    have step : amount q d d (n+1) = q * amount q d d n + d := by
      cases n <;> simp [amount]
    rw [step, ih, sum_range_succ']
    simp_rw [pow_succ, ← sum_mul]
    ring

lemma load {q d : ℝ} (hq : q < 1) (D : ℝ) :
    (∀ n : ℕ, 1 ≤ n → amount q d D n = d/(1-q)) ↔ D = d/(1-q) := by
  constructor
  · exact fun h => h 1 le_rfl
  · rintro rfl n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have step : amount q d (d/(1-q)) (n+1) = q * amount q d (d/(1-q)) n + d := by
        cases n with
        | zero => omega
        | succ n => rfl
      rw [step, ih]
      have h := sub_pos.mpr hq
      field_simp
      ring

theorem certificate {a τ d : ℝ} (ha : 0 < a) (ht : 0 < τ) (hd : 0 < d) :
    let q := exp (-a * τ)
    q ∈ Set.Ioo 0 1 ∧
    (∀ x, Decay a τ x → x τ = q * x 0) ∧
    (∀ D X, Run a τ d D X ↔ X = amount q d D) ∧
    (∀ n : ℕ, amount q d d n = d * (1 - q^n) / (1 - q)) ∧
    Tendsto (amount q d d) atTop (𝓝 (d/(1-q))) ∧
    0 < d/(1-q) ∧ (∀ D, (∀ n : ℕ, 1 ≤ n → amount q d D n = d/(1-q)) ↔ D = d/(1-q)) ∧
    (q = 1/2 →
      (∀ n : ℕ, amount q d d n = 2*d*(1 - (1/2 : ℝ)^n)) ∧
      Tendsto (amount q d d) atTop (𝓝 (2*d)) ∧
      ∀ D, (∀ n : ℕ, 1 ≤ n → amount q d D n = 2*d) ↔ D = 2*d) := by
  intro q
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) ht)
  have form (n : ℕ) : amount q d d n = d * (1 - q^n)/(1-q) := by
    rw [series, eq_div_iff (sub_pos.mpr hq).ne', mul_assoc, geom_sum_mul_neg]
  have lim : Tendsto (amount q d d) atTop (𝓝 (d/(1-q))) := by
    have z := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ q from (exp_pos _).le) hq
    rw [funext form]
    simpa using (((z.const_sub 1).const_mul d).div_const (1-q))
  refine ⟨⟨exp_pos _, hq⟩, fun _ => factor ht, model ht d, form, lim,
    div_pos hd (sub_pos.mpr hq), load hq, fun half => ?_⟩
  have twice : d / (1-q) = 2*d := by rw [half]; ring
  rw [← twice]
  refine ⟨?_, lim, load hq⟩
  intro n
  rw [form, half]
  ring

end
end Arche.Lessons.Astra.AnaRates3.Doses
