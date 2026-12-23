import Arche.Lessons.Processes.QueueModel

/-!
A queue with one server: `prob.processes.queue.proof`. The definitions are in `QueueModel.lean`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Processes.Queue
open Shared Poisson DiscreteChain RateMatrices Clock QueueModel
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l m : ℝ≥0} {π : ℕ → ℝ}
  {Y : ℕ → Ω → ℕ} {N : ℝ≥0 → Ω → ℕ}

/-! ### Step 1: from continuous to discrete time -/

/-- `P(Y_n = k)`. -/
def row (P : Measure Ω) (Y : ℕ → Ω → ℕ) (n k : ℕ) : ℝ := P.real {ω | Y n ω = k}

section
variable (h : IsQueue P l m Y N) (hl : 0 < l) (hπ : HasLaw P Y N π 0) (h0 : ∀ k, 0 ≤ π k)
include h hl

/-- `X_t` has the distribution `∑ e^{-at} (at)ⁿ / n! π Pⁿ`. -/
lemma law_eq (t : ℝ≥0) (k : ℕ) : HasSum (fun n => weight ((l + m) * t) n * row P Y n k)
    (P.real {ω | Y (N t ω) ω = k}) := by
  have hr : 0 < l + m := by positivity
  obtain ⟨N', hN', e⟩ := exists_clock hr h.clock
  have := hN'.isProbabilityMeasure
  have hi : IndepFun (fun ω n => Y n ω) (fun ω t => N' t ω) P :=
    h.indep.congr .rfl (by filter_upwards [e] with ω h using funext h)
  have e1 : {ω | Y (N t ω) ω = k} =ᵐ[P] {ω | Y (N' t ω) ω = k} := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [e] with ω h
    rw [h]
  have e2 : P {ω | Y (N t ω) ω = k} =
      ∑' n, ENNReal.ofReal (weight ((l + m) * t) n * row P Y n k) := by
    rw [measure_congr e1, law_at hN' hi, ← lintegral_map (f := fun n => P {ω' | Y n ω' = k})
      (measurable_of_countable _) (hN'.meas t), hN'.law, lintegral_countable']
    refine tsum_congr fun n => ?_
    rw [poissonMeasure_singleton, mul_comm, ENNReal.ofReal_mul (weight_nonneg (by positivity) n),
      row, ofReal_measureReal]
    simp [weight]
  have h0 (n : ℕ) : 0 ≤ weight ((l + m) * t) n * row P Y n k :=
    mul_nonneg (weight_nonneg (by positivity) n) measureReal_nonneg
  have hs : Summable fun n => weight ((l + m) * t) n * row P Y n k :=
    .of_nonneg_of_le h0 (fun n => mul_le_of_le_one_right (weight_nonneg (by positivity) n)
      measureReal_le_one) (weight_sum _).summable
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs] at e2
  rw [measureReal_def, e2, ENNReal.toReal_ofReal (tsum_nonneg h0)]
  exact hs.hasSum

include hπ h0 in
lemma row_zero : row P Y 0 = π := by
  funext k
  have h1 := law_eq h hl 0 k
  have h2 : HasSum (fun n => weight ((l + m) * (0 : ℝ≥0)) n * row P Y n k)
      (weight ((l + m) * (0 : ℝ≥0)) 0 * row P Y 0 k) :=
    hasSum_single 0 fun n hn => by simp [weight, hn]
  have h3 := h1.unique h2
  rw [measureReal_def, hπ k, ENNReal.toReal_ofReal (h0 k)] at h3
  simpa [weight] using h3.symm

omit hl in
lemma row_succ (n : ℕ) : row P Y (n + 1) = next l m (row P Y n) := by
  have hc := h.chain
  have : IsProbabilityMeasure P := by
    obtain ⟨T, hT, -⟩ := h.clock; exact hT.indep.isProbabilityMeasure
  funext k
  have e := sum_values (P := P) (hc.meas n) {ω | Y (n + 1) ω = k}
  have e' : ∀ i, P ({ω | Y (n + 1) ω = k} ∩ {ω | Y n ω = i}) =
      ENNReal.ofReal (row P Y n i * chance l m i k) := fun i => by
    have := hc.one_step (n := n) (E := univ) ⟨univ, by simp⟩ i k
    simp only [univ_inter] at this
    rw [inter_comm, this, row, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  simp_rw [e'] at e
  have h0 (i : ℕ) : 0 ≤ row P Y n i * chance l m i k :=
    mul_nonneg measureReal_nonneg (chance_nonneg i k)
  rw [row, measureReal_def, e, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun i => ENNReal.toReal_ofReal (h0 i)

include hπ h0

/-- If `π P = π`, then `X_t` has the distribution `π` for all `t`. -/
lemma law_of_next (hn : next l m π = π) (t : ℝ≥0) : HasLaw P Y N π t := by
  have hrow (n : ℕ) : row P Y n = π := by
    induction n with
    | zero => exact row_zero h hl hπ h0
    | succ n ih => rw [row_succ h, ih, hn]
  have : IsProbabilityMeasure P := by
    obtain ⟨T, hT, -⟩ := h.clock; exact hT.indep.isProbabilityMeasure
  intro k
  have h1 := law_eq h hl t k
  simp_rw [hrow] at h1
  have h2 := (weight_sum ((l + m) * t)).mul_right (π k)
  rw [one_mul] at h2
  rw [← h1.unique h2, ofReal_measureReal]

/-- If `X_t` has the distribution `π` for all `t`, then `π P = π`: the terms with `n ≥ 2` have a
total mass of at most `(at)² / 2`; divide by `t` and let `t → 0`. -/
lemma next_of_law (ht : ∀ t, HasLaw P Y N π t) : next l m π = π := by
  have : IsProbabilityMeasure P := by
    obtain ⟨T, hT, -⟩ := h.clock; exact hT.indep.isProbabilityMeasure
  have hr : (0 : ℝ) < l + m := by positivity
  rw [← row_zero h hl hπ h0, ← row_succ h, row_zero h hl hπ h0]
  funext k
  -- the bound for `x = a t`
  have bound (x : ℝ) (hx : 0 < x) : |row P Y 1 k - π k| ≤ x / 2 * Real.exp x := by
    have h1 := law_eq h hl (x / (l + m)).toNNReal k
    rw [measureReal_def, ht _ k, ENNReal.toReal_ofReal (h0 k),
      Real.coe_toNNReal _ (by positivity), mul_div_cancel₀ _ hr.ne'] at h1
    have h2 := (weight_sum x).mul_right (π k)
    rw [one_mul] at h2
    have h3 := h1.sub h2
    simp_rw [sub_self, ← mul_sub] at h3
    set d := fun n => row P Y n k - π k with hd
    have d0 : d 0 = 0 := by simp [hd, row_zero h hl hπ h0]
    have hd1 (n : ℕ) : |d n| ≤ 1 := by
      have a1 : 0 ≤ row P Y n k := measureReal_nonneg
      have a2 : row P Y n k ≤ 1 := measureReal_le_one
      have a3 : π k ≤ 1 := by rw [← row_zero h hl hπ h0]; exact measureReal_le_one
      have := h0 k
      exact abs_le.2 ⟨by simp only [hd]; linarith, by simp only [hd]; linarith⟩
    have h4 : HasSum (fun n => weight x (n + 2) * d (n + 2)) (-(weight x 1 * d 1)) := by
      have := (hasSum_nat_add_iff' (f := fun n => weight x n * d n) 2).2 h3
      rwa [Finset.sum_range_succ, Finset.sum_range_one, d0, mul_zero, zero_add, zero_sub] at this
    have h5 (n : ℕ) : ‖weight x (n + 2) * d (n + 2)‖ ≤ x ^ 2 / 2 * weight x n := by
      rw [norm_mul, Real.norm_of_nonneg (weight_nonneg hx.le _), Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (weight_nonneg hx.le _) (hd1 _)).trans ?_
      have : (2 * n.factorial : ℝ) ≤ (n + 2).factorial := by
        have : 2 * n.factorial ≤ (n + 2).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        exact_mod_cast this
      calc weight x (n + 2) ≤ Real.exp (-x) * x ^ (n + 2) / (2 * n.factorial) := by
            unfold weight; gcongr
        _ = _ := by unfold weight; field_simp; ring
    have h6 := tsum_of_norm_bounded ((weight_sum x).mul_left (x ^ 2 / 2)) h5
    rw [h4.tsum_eq, norm_neg, norm_mul, Real.norm_of_nonneg (weight_nonneg hx.le _),
      Real.norm_eq_abs, mul_one] at h6
    have h7 : weight x 1 = Real.exp (-x) * x := by simp [weight]
    rw [h7] at h6
    have h8 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    calc |d 1| = Real.exp x / x * (Real.exp (-x) * x * |d 1|) := by
          field_simp; rw [mul_comm] at h8; linear_combination (-|d 1|) * h8
      _ ≤ Real.exp x / x * (x ^ 2 / 2) := by gcongr
      _ = _ := by field_simp
  have lim : Tendsto (fun x : ℝ => x / 2 * Real.exp x) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun x : ℝ => x / 2 * Real.exp x := by fun_prop
    have := this.tendsto 0
    simp only [zero_div, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with x hx using bound x hx)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

end

/-- Step 1: `π` is stationary for `X` exactly if `π P = π`. -/
theorem stationary_iff (hl : 0 < l) (h0 : ∀ k, 0 ≤ π k) (h1 : HasSum π 1) :
    Stationary l m π ↔ next l m π = π := by
  refine ⟨fun h => ?_, fun h => ⟨⟨h0, h1⟩, fun Ω _ P Y N hQ hπ => law_of_next hQ hl hπ h0 h⟩⟩
  obtain ⟨Ω, _, P, Y, N, hQ, hπ⟩ := exists_model (m := m) hl h0 h1
  exact next_of_law hQ hl hπ h0 (h.2 Ω P Y N hQ hπ)

/-! ### Step 2: balance -/

lemma next_zero (π : ℕ → ℝ) : next l m π 0 = m / (l + m) * (π 0 + π 1) := by
  rw [next, tsum_eq_sum (s := {0, 1}) fun i hi => ?_]
  · rw [Finset.sum_pair (by norm_num)]; simp [chance]; ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have : 0 ≠ i - 1 := by omega
    simp [chance, this]

lemma next_succ (π : ℕ → ℝ) (k : ℕ) :
    next l m π (k + 1) = (l * π k + m * π (k + 2)) / (l + m) := by
  rw [next, tsum_eq_sum (s := {k, k + 2}) fun i hi => ?_]
  · rw [Finset.sum_pair (by omega)]; simp [chance]; ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h1 : k + 1 ≠ i - 1 := by omega
    have h2 : k ≠ i := by omega
    simp [chance, h1, h2]

/-- `π P = π` holds exactly if `l π_k = m π_{k+1}` for all `k`. -/
theorem balance (hl : 0 < l) (π : ℕ → ℝ) :
    next l m π = π ↔ ∀ k, l * π k = m * π (k + 1) := by
  have hr : (l + m : ℝ) ≠ 0 := by positivity
  constructor
  · intro h k
    induction k with
    | zero =>
      have := congrFun h 0
      rw [next_zero, div_mul_eq_mul_div, div_eq_iff hr] at this
      linarith
    | succ k ih =>
      have := congrFun h (k + 1)
      rw [next_succ, div_eq_iff hr] at this
      linarith
  · intro h
    funext k
    rcases k with - | k
    · rw [next_zero, div_mul_eq_mul_div, div_eq_iff hr]; linarith [h 0]
    · rw [next_succ, div_eq_iff hr]; linarith [h k, h (k + 1)]

/-! ### Step 3 -/

lemma geometric (hm : 0 < m) (h : ∀ k, l * π k = m * π (k + 1)) (k : ℕ) :
    π k = ((l : ℝ) / m) ^ k * π 0 := by
  have hm : (m : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_right_comm, ← ih, ← mul_right_inj' hm, ← h k]; field_simp

/-- **`prob.processes.queue.proof`**, for a queue with the rates `l > 0` of arrivals and `m > 0` of
the server.
(a) If `l < m`, then with `ρ = l / m` the distribution `π_k = (1 - ρ) ρᵏ` is stationary, it is the
only stationary one, and its mean is `ρ / (1 - ρ)`.
(b) If `l ≥ m`, there is no stationary distribution. -/
theorem queue (hl : 0 < l) (hm : 0 < m) :
    (l < m → Stationary l m (fun k => (1 - (l : ℝ) / m) * (l / m) ^ k) ∧
      (∀ π, Stationary l m π → π = fun k => (1 - (l : ℝ) / m) * (l / m) ^ k) ∧
      HasSum (fun k : ℕ => (k : ℝ) * ((1 - (l : ℝ) / m) * (l / m) ^ k))
        ((l : ℝ) / m / (1 - l / m))) ∧
    (m ≤ l → ∀ π, ¬ Stationary l m π) := by
  have hm' : (0 : ℝ) < m := by positivity
  set ρ : ℝ := (l : ℝ) / m with hρ
  have r0 : 0 < ρ := by positivity
  refine ⟨fun hlm => ?_, fun hlm π h => ?_⟩
  · have r1 : ρ < 1 := (div_lt_one hm').2 (by exact_mod_cast hlm)
    have g := hasSum_geometric_of_lt_one r0.le r1
    refine ⟨?_, fun π h => ?_, ?_⟩
    · have s := g.mul_left (1 - ρ)
      rw [mul_inv_cancel₀ (by linarith)] at s
      refine (stationary_iff hl (fun k => mul_nonneg (by linarith) (by positivity)) s).2
        ((balance hl _).2 fun k => ?_)
      rw [pow_succ, hρ]; field_simp
    · have hk : ∀ k, π k = ρ ^ k * π 0 := geometric hm ((balance hl π).1 ((stationary_iff hl h.1.1 h.1.2).1 h))
      have s := g.mul_right (π 0)
      simp_rw [← hk] at s
      have h1 := s.unique h.1.2
      have : π 0 = 1 - ρ := by
        have : 1 - ρ ≠ 0 := by linarith
        field_simp at h1; exact h1
      funext k
      rw [hk, this, mul_comm]
    · have := (hasSum_coe_mul_geometric_of_norm_lt_one (r := ρ)
        (by rwa [Real.norm_of_nonneg r0.le])).mul_left (1 - ρ)
      have e : (1 - ρ) * (ρ / (1 - ρ) ^ 2) = ρ / (1 - ρ) := by
        have : 1 - ρ ≠ 0 := by linarith
        field_simp
      rw [e] at this
      exact this.congr_fun fun k => by ring
  · have r1 : 1 ≤ ρ := (one_le_div₀ hm').2 (by exact_mod_cast hlm)
    have hk := geometric hm ((balance hl π).1 ((stationary_iff hl h.1.1 h.1.2).1 h))
    have a := h.1.2.summable.tendsto_atTop_zero
    have b : π 0 ≤ 0 := ge_of_tendsto' a fun k => by
      rw [hk k]; exact le_mul_of_one_le_left (h.1.1 0) (one_le_pow₀ r1)
    have c : π = fun _ => 0 := by
      funext k; rw [hk k, le_antisymm b (h.1.1 0), mul_zero]
    have := h.1.2
    rw [c] at this
    exact one_ne_zero (this.unique hasSum_zero)

end
end Arche.Lessons.Processes.Queue
