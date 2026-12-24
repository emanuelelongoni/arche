import Arche.Lessons.Processes.DiscreteChain
import Arche.Lessons.Processes.RateMatrices

/-!
Part (c) of `prob.processes.markov`, a chain read at the times of an independent Poisson process,
and the whole statement.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Processes.Clock
open Shared Poisson DiscreteChain RateMatrices
noncomputable section

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℝ≥0} {N : ℝ≥0 → Ω → ℕ}

/-! ### The increments of the clock -/

/-- What is used of the Poisson process. -/
structure IsClock (P : Measure Ω) (r : ℝ≥0) (N : ℝ≥0 → Ω → ℕ) : Prop where
  meas : ∀ t, Measurable (N t)
  increments : Increments P r N
  zero : ∀ᵐ ω ∂P, N 0 ω = 0
  mono : ∀ᵐ ω ∂P, Monotone fun t => N t ω

/-- A Poisson process is almost surely equal to a clock. -/
lemma exists_clock (hr : 0 < r) (hN : IsPoisson P r N) :
    ∃ N', IsClock P r N' ∧ ∀ᵐ ω ∂P, ∀ t, N t ω = N' t ω := by
  obtain ⟨T, hT, e⟩ := hN
  refine ⟨fun t ω => count (fun i => T i ω) t, ⟨fun t => (measurable_count _).comp hT.measurable,
    (MemoryIncrements.increments hr).1 _ ⟨T, hT, ae_of_all _ fun _ _ => rfl⟩, ?_, ?_⟩, e⟩
  · filter_upwards [hT.good hr] with ω h using by simpa using count_zero h
  · filter_upwards [hT.good hr] with ω h s t hst using count_mono h s.2 hst

namespace IsClock
variable (h : IsClock P r N)
include h

lemma isProbabilityMeasure : IsProbabilityMeasure P :=
  (h.increments 0 (fun _ => 0) rfl (Subsingleton.strictMono (α := Fin 1) _)).1.isProbabilityMeasure

/-- The mean of a product of functions of the increments. -/
lemma mean_prod {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (t0 : t 0 = 0) (ht : StrictMono t)
    (g : Fin m → ℕ → ℝ≥0∞) :
    ∫⁻ ω, ∏ j, g j (N (t j.succ) ω - N (t j.castSucc) ω) ∂P =
      ∏ j, ∫⁻ n, g j n ∂poissonMeasure (r * (t j.succ - t j.castSucc)) := by
  obtain ⟨h1, h2⟩ := h.increments m t t0 ht
  have mD (j : Fin m) : Measurable fun ω => N (t j.succ) ω - N (t j.castSucc) ω :=
    (h.meas _).sub (h.meas _)
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    (h1.comp g fun j => measurable_of_countable _)
    fun j => (measurable_of_countable _).comp (mD j)).trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← h2 j, lintegral_map (measurable_of_countable _) (mD j)]
  rfl

lemma law (t : ℝ≥0) : P.map (N t) = poissonMeasure (r * t) := by
  have := h.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
  · rw [Measure.map_congr h.zero, Measure.map_const, measure_univ, one_smul, mul_zero]
    refine Measure.ext_of_singleton fun n => ?_
    rw [poissonMeasure_singleton]
    rcases n with - | n <;> simp
  · have := (h.increments 1 ![0, t] rfl (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i; simpa using ht)).2 0
    simp only [Fin.isValue, Fin.succ_zero_eq_one, cons_val_one, cons_val_fin_one, Fin.castSucc_zero,
      cons_val_zero, tsub_zero] at this
    rw [← this]
    refine Measure.map_congr ?_
    filter_upwards [h.zero] with ω h0
    rw [h0, tsub_zero]

/-- The increments after `t₀` are independent of `N_{t₀}` too. -/
lemma mean (m : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ j < m, t j < t (j + 1)) (g₀ : ℕ → ℝ≥0∞)
    (g : ℕ → ℕ → ℝ≥0∞) :
    ∫⁻ ω, g₀ (N (t 0) ω) * ∏ j ∈ Finset.range m, g j (N (t (j + 1)) ω - N (t j) ω) ∂P =
      (∫⁻ ω, g₀ (N (t 0) ω) ∂P) *
        ∏ j ∈ Finset.range m, ∫⁻ n, g j n ∂poissonMeasure (r * (t (j + 1) - t j)) := by
  have := h.isProbabilityMeasure
  have hs : StrictMono fun j : Fin (m + 1) => t j :=
    Fin.strictMono_iff_lt_succ.2 fun j => ht j j.2
  simp_rw [Finset.prod_range]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t 0) with h0 | h0
  · have e : ∀ᵐ ω ∂P, g₀ (N (t 0) ω) = g₀ 0 := by
      filter_upwards [h.zero] with ω h1; rw [← h0, h1]
    have key := h.mean_prod (fun j : Fin (m + 1) => t j) h0.symm hs fun j => g j
    simp only [Fin.val_succ, Fin.val_castSucc] at key
    rw [lintegral_congr_ae e, lintegral_const, measure_univ, mul_one, ← key]
    refine Eq.trans ?_ (lintegral_const_mul _ (Finset.measurable_fun_prod _ fun j _ =>
      (measurable_of_countable (g j)).comp ((h.meas (t (j + 1))).sub (h.meas (t j)))))
    refine lintegral_congr_ae ?_
    filter_upwards [e] with ω h1
    rw [h1]
  · have key := h.mean_prod (Fin.cons 0 fun j : Fin (m + 1) => t j) rfl
      (Fin.strictMono_iff_lt_succ.2 fun j => by
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using h0
        · simpa using ht j j.2) (Fin.cons g₀ fun j : Fin m => g j)
    simp only [Fin.prod_univ_succ, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, tsub_zero, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at key
    rw [← h.law, lintegral_map (measurable_of_countable _) (h.meas _)] at key
    rw [← key]
    refine lintegral_congr_ae ?_
    filter_upwards [h.zero] with ω h1
    rw [h1, tsub_zero]

end IsClock

/-! ### Step 3 -/

variable [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] {p : S → S → ℝ}
  {Y : ℕ → Ω → S}

omit [Countable S] in
/-- The mean over `n = N_{t₀}`. -/
lemma law_at (hN : IsClock P r N)
    (hi : IndepFun (fun ω n => Y n ω) (fun ω t => N t ω) P) (t : ℝ≥0) (x : S) :
    P {ω | Y (N t ω) ω = x} = ∫⁻ ω, P {ω' | Y (N t ω) ω' = x} ∂P :=
  mean_over (C := fun n => {y : ℕ → S | y n = x}) (hN.meas t)
    (hi.comp measurable_id (measurable_pi_apply t))
    fun n => (measurableSet_singleton x).preimage (measurable_pi_apply n)

/-- The increments have the values `n₁, …, n_m` and `N_{t₀} = n₀`: use the Markov property of `Y`,
and take the mean over the `n_k`. -/
theorem joint (hY : IsChain P p Y) (hN : IsClock P r N)
    (hi : IndepFun (fun ω n => Y n ω) (fun ω t => N t ω) P) (m : ℕ) (t : ℕ → ℝ≥0)
    (ht : ∀ j < m, t j < t (j + 1)) (x : ℕ → S) :
    P {ω | ∀ j ≤ m, Y (N (t j) ω) ω = x j} = P {ω | Y (N (t 0) ω) ω = x 0} *
      ∏ j ∈ Finset.range m,
        ∫⁻ n, steps p n (x j) (x (j + 1)) ∂poissonMeasure (r * (t (j + 1) - t j)) := by
  have e := mean_over (P := P) (W := fun ω n => Y n ω)
    (Z := fun ω (j : Finset.range (m + 1)) => N (t j) ω)
    (C := fun b => {y : ℕ → S | ∀ j : Finset.range (m + 1), y (b j) = x j})
    (measurable_pi_iff.2 fun j => hN.meas _)
    (hi.comp measurable_id (measurable_pi_iff.2 fun j => measurable_pi_apply _)) fun b => by
      have : {y : ℕ → S | ∀ j : Finset.range (m + 1), y (b j) = x j} =
        ⋂ j : Finset.range (m + 1), {y | y (b j) = x j} := by ext; simp
      rw [this]
      exact .iInter fun j => (measurableSet_singleton _).preimage (measurable_pi_apply (b j))
  simp only [mem_ofPred_eq, Subtype.forall, Finset.mem_range, Nat.lt_succ_iff] at e
  rw [e, law_at hN hi, ← hN.mean m t ht (fun n => P {ω' | Y n ω' = x 0})
    fun j n => steps p n (x j) (x (j + 1))]
  refine lintegral_congr_ae ?_
  filter_upwards [hN.mono] with ω h
  exact (hY.many_times m (fun j => N (t j) ω) (fun j hj => h (ht j hj).le) x).2

variable {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ}

lemma steps_matrix {M : Matrix S S ℝ} (hM : M ∈ rowStochastic ℝ S) (n : ℕ) (i j : S) :
    steps (fun i j => M i j) n i j = ENNReal.ofReal ((M ^ n) i j) := by
  induction n generalizing j with
  | zero => by_cases h : i = j <;> simp [steps, h]
  | succ n ih =>
    have h0 := (pow_mem hM n).1
    rw [steps, tsum_fintype, pow_succ, Matrix.mul_apply,
      ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (h0 i l) (hM.1 l j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ih, ENNReal.ofReal_mul (h0 i l)]

/-- The formula of the first step for the mean of `P^n`. -/
lemma mean_steps (hQ : IsRate Q) (hr : 0 < r) (hq : ∀ i, -Q i i ≤ r) (t : ℝ≥0) (i j : S) :
    ∫⁻ n, steps (fun i j => jump r Q i j) n i j ∂poissonMeasure (r * t) =
      ENNReal.ofReal (NormedSpace.exp ((t : ℝ) • Q) i j) := by
  have hJ := jump_stochastic (by exact_mod_cast hr) hQ hq
  have hs : HasSum (fun n => weight (r * t) n * (jump r Q ^ n) i j)
      (NormedSpace.exp ((t : ℝ) • Q) i j) :=
    Pi.hasSum.1 (Pi.hasSum.1 (mixture (by exact_mod_cast hr.ne') Q t) i) j
  have h0 (n : ℕ) : 0 ≤ weight (r * t) n * (jump r Q ^ n) i j :=
    mul_nonneg (weight_nonneg (by positivity) n) ((pow_mem hJ n).1 i j)
  rw [lintegral_countable', ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h0 hs.summable]
  refine tsum_congr fun n => ?_
  rw [steps_matrix hJ, poissonMeasure_singleton, mul_comm,
    ← ENNReal.ofReal_mul (by positivity)]
  simp [weight]

/-- Part (c). -/
theorem conditional [MeasurableSpace S] [MeasurableSingletonClass S] {Y : ℕ → Ω → S}
    (hQ : IsRate Q) (hr : 0 < r) (hq : ∀ i, -Q i i ≤ r)
    (hY : IsChain P (fun i j => jump r Q i j) Y) (hN : IsPoisson P r N)
    (hi : IndepFun (fun ω n => Y n ω) (fun ω t => N t ω) P) {m : ℕ} {t : Fin (m + 1) → ℝ≥0}
    (ht : StrictMono t) (x : Fin (m + 1) → S) (h0 : P {ω | Y (N (t 0) ω) ω = x 0} ≠ 0) :
    P[|{ω | Y (N (t 0) ω) ω = x 0}].real {ω | ∀ k : Fin m, Y (N (t k.succ) ω) ω = x k.succ} =
      ∏ k : Fin m, NormedSpace.exp (((t k.succ : ℝ) - t k.castSucc) • Q) (x k.castSucc) (x k.succ) := by
  obtain ⟨N', hN', e⟩ := exists_clock hr hN
  have := hN'.isProbabilityMeasure
  have hi' : IndepFun (fun ω n => Y n ω) (fun ω t => N' t ω) P :=
    hi.congr .rfl (by filter_upwards [e] with ω h using funext h)
  let u : ℕ → ℝ≥0 := fun j => if h : j < m + 1 then t ⟨j, h⟩ else 0
  let y : ℕ → S := fun j => if h : j < m + 1 then x ⟨j, h⟩ else x 0
  have ut (j : Fin (m + 1)) : u j = t j := by simp only [u, dite_eq_left j.2]
  have yx (j : Fin (m + 1)) : y j = x j := by simp only [y, dite_eq_left j.2]
  have u0 : u 0 = t 0 := ut 0
  have y0 : y 0 = x 0 := yx 0
  have key := joint hY hN' hi' m u (fun j hj => by
    rw [show u j = _ from ut ⟨j, by omega⟩, show u (j + 1) = _ from ut ⟨j + 1, by omega⟩]
    exact ht (Fin.mk_lt_mk.2 j.lt_succ_self)) y
  rw [u0, y0] at key
  have e0 : {ω | Y (N (t 0) ω) ω = x 0} =ᵐ[P] {ω | Y (N' (t 0) ω) ω = x 0} := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [e] with ω h
    rw [h]
  have m0 : MeasurableSet {ω | Y (N' (t 0) ω) ω = x 0} := by
    have : {ω | Y (N' (t 0) ω) ω = x 0} = ⋃ n, {ω | Y n ω = x 0} ∩ {ω | N' (t 0) ω = n} := by
      ext; simp
    rw [this]
    exact .iUnion fun n => (hY.meas n (measurableSet_singleton _)).inter
      (hN'.meas _ (measurableSet_singleton _))
  have e1 : ({ω | ∀ k : Fin m, Y (N (t k.succ) ω) ω = x k.succ} ∩
      {ω | Y (N (t 0) ω) ω = x 0} : Set Ω) =ᵐ[P] {ω | ∀ j ≤ m, Y (N' (u j) ω) ω = y j} := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [e] with ω h
    refine ⟨fun h1 j hj => ?_, fun h1 => ⟨fun k => ?_, ?_⟩⟩
    · rw [show u j = _ from ut ⟨j, by omega⟩, show y j = _ from yx ⟨j, by omega⟩, ← h]
      rcases j with - | j
      · exact h1.2
      · exact h1.1 ⟨j, by omega⟩
    · have := h1 (k.succ : Fin (m + 1)) (by simp)
      rwa [ut, yx, ← h] at this
    · have := h1 (0 : Fin (m + 1)) (by simp)
      rwa [ut, yx, ← h] at this
  rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀' (m0.nullMeasurableSet.congr e0.symm), measure_congr e1, key,
    ← measure_congr e0, ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul,
    Finset.prod_range, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have e2 : (t k.castSucc : ℝ≥0) ≤ t k.succ := (ht k.castSucc_lt_succ).le
  rw [mean_steps hQ hr hq, show u (k + 1) = _ from ut k.succ, show u k = _ from ut k.castSucc,
    show y (k + 1) = _ from yx k.succ, show y k = _ from yx k.castSucc, NNReal.coe_sub e2,
    ENNReal.toReal_ofReal ((stochastic_exp hQ (sub_nonneg.2 (NNReal.coe_le_coe.2 e2))).1 _ _)]

/-- **`prob.processes.markov.proof`**, with a finite nonempty set `S` of states.
(a) For a rate matrix `Q` the matrices `e^{tQ}`, `t ≥ 0`, are stochastic, `e^{(s+t)Q} = e^{sQ} e^{tQ}`,
and `e^{tQ} → 1` for `t → 0`.
(b) Every family of stochastic matrices `P_t`, `t ≥ 0`, with `P_{s+t} = P_s P_t` and `P_t → 1` for
`t → 0`, `t > 0`, is `e^{tQ}` with a unique rate matrix `Q`.
(c) For `r > 0` with `r ≥ -q_ii` the matrix `P = 1 + Q / r` is stochastic, and a chain `Y` with this
matrix, read at the times `N_t` of an independent Poisson process with the rate `r`, has the
conditional probabilities of the text. -/
theorem markov {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] :
    (∀ Q : Matrix S S ℝ, IsRate Q →
      (∀ t : ℝ, 0 ≤ t → NormedSpace.exp (t • Q) ∈ rowStochastic ℝ S) ∧
      (∀ s t : ℝ, NormedSpace.exp ((s + t) • Q) =
        NormedSpace.exp (s • Q) * NormedSpace.exp (t • Q)) ∧
      Tendsto (fun t : ℝ => NormedSpace.exp (t • Q)) (𝓝 0) (𝓝 1)) ∧
    (∀ A : ℝ → Matrix S S ℝ, (∀ t, 0 ≤ t → A t ∈ rowStochastic ℝ S) →
      (∀ s t, 0 ≤ s → 0 ≤ t → A (s + t) = A s * A t) → Tendsto A (𝓝[>] 0) (𝓝 1) →
      ∃! Q, IsRate Q ∧ ∀ t, 0 ≤ t → A t = NormedSpace.exp (t • Q)) ∧
    ∀ Q : Matrix S S ℝ, IsRate Q → ∀ r : ℝ≥0, 0 < r → (∀ i, -Q i i ≤ r) →
      (1 + (1 / (r : ℝ)) • Q) ∈ rowStochastic ℝ S ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → S) (N : ℝ≥0 → Ω → ℕ),
        IsChain P (fun i j => (1 + (1 / (r : ℝ)) • Q) i j) Y → IsPoisson P r N →
        IndepFun (fun ω n => Y n ω) (fun ω t => N t ω) P →
        ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), StrictMono t → ∀ x : Fin (m + 1) → S,
          P {ω | Y (N (t 0) ω) ω = x 0} ≠ 0 →
          P[|{ω | Y (N (t 0) ω) ω = x 0}].real
              {ω | ∀ k : Fin m, Y (N (t k.succ) ω) ω = x k.succ} =
            ∏ k : Fin m, NormedSpace.exp (((t k.succ : ℝ) - t k.castSucc) • Q)
              (x k.castSucc) (x k.succ) :=
  ⟨fun _ hQ => semigroup hQ, fun _ h1 h2 h3 => (IsSemigroup.mk h1 h2 h3).existsUnique,
    fun _ hQ _ hr hq => ⟨jump_stochastic (by exact_mod_cast hr) hQ hq,
      fun _ _ _ _ _ hY hN hi _ _ ht x h0 => conditional hQ hr hq hY hN hi ht x h0⟩⟩

end
end Arche.Lessons.Processes.Clock
