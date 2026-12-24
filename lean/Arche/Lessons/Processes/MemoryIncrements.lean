import Arche.Lessons.Processes.Memory
import Arche.Lessons.Processes.Jumps

/-!
The increments of the Poisson process by the loss of memory, continued: after a fixed time a new
Poisson process begins, the number of events has a Poisson distribution, and part (a) follows by
induction. The converse (b) uses the common lemma in `Jumps.lean`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Processes.MemoryIncrements
open Shared Poisson Memory
noncomputable section

variable {r : ℝ≥0}

/-- After the time `s` the events are counted by the new waiting times. -/
lemma count_add {x : ℕ → ℝ} (h : Good x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h' : Good (renew s x)) : count x (s + t) = count x s + count (renew s x) t := by
  set n := count x s with hn
  set k := count (renew s x) t with hk
  have e (j : ℕ) : arrival (renew s x) (j + 1) = arrival x (n + (j + 1)) - s := by
    induction j with
    | zero => simp [arrival, renew, fresh, hn]
    | succ j ih =>
      rw [arrival_succ, ih, show n + (j + 1 + 1) = n + (j + 1) + 1 by omega, arrival_succ x]
      simp only [renew, fresh, ← hn]
      rw [show n + 1 + j = n + (j + 1) by omega]; ring
  obtain ⟨a, b⟩ := (count_eq h' ht k).mp hk.symm
  refine (count_eq h (add_nonneg hs ht) _).mpr ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with z | z
    · rw [z, add_zero]; linarith [arrival_count_le h hs]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
      rw [hj, Nat.succ_eq_add_one, e] at a
      rw [hj, Nat.succ_eq_add_one]; linarith
  · rw [e] at b
    rw [add_assoc]; linarith

lemma renew_law (hr : 0 < r) (s : ℝ≥0) : (seqLaw r).map (renew s) = seqLaw r := by
  have := prob_seq hr
  have := congrArg (Measure.map Prod.snd) (split_at hr s)
  rwa [Measure.map_map measurable_snd ((measurable_path s).prodMk (measurable_renew s)),
    Measure.map_snd_prod, Measure.map_apply (measurable_path s) .univ, preimage_univ, measure_univ,
    one_smul] at this

/-- **Step 1.** For `s ≥ 0` the process `N'_t = N_{s+t} - N_s` is a Poisson process with the rate `r`,
and it is independent of the path `(N_u)_{u ≤ s}`. -/
theorem new_start (hr : 0 < r) (s : ℝ≥0) :
    IsPoisson (seqLaw r) r (fun t x => count x (s + t : ℝ≥0) - count x s) ∧
    IndepFun (path s) (fun x (t : ℝ≥0) => count x (s + t : ℝ≥0) - count x s) (seqLaw r) ∧
    ∀ᵐ x ∂seqLaw r, ∀ t : ℝ≥0, count x (s + t : ℝ≥0) - count x s = count (renew s x) t := by
  have := prob_seq hr
  have e := split_at hr s
  have mr := measurable_renew s
  have law := renew_law hr s
  have wait : Waiting (seqLaw r) r fun i x => renew s x i :=
    .of_map_eq hr (fun i => (measurable_pi_apply i).comp mr) law
  have ae : ∀ᵐ x ∂seqLaw r, ∀ t : ℝ≥0,
      count x (s + t : ℝ≥0) - count x s = count (renew s x) t := by
    filter_upwards [good_seq hr, wait.good hr] with x h h' t
    rw [NNReal.coe_add, count_add h s.coe_nonneg t.coe_nonneg h', Nat.add_sub_cancel_left]
  refine ⟨⟨_, wait, ae⟩, ?_, ae⟩
  have ind : IndepFun (path s) (renew s) (seqLaw r) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_path s).aemeasurable mr.aemeasurable, e,
      law]
  have := ind.comp measurable_id (measurable_pi_iff.mpr fun t : ℝ≥0 => measurable_count t)
  refine this.congr .rfl ?_
  filter_upwards [ae] with x hx
  exact funext fun t => (hx t).symm

/-- Condition on `T₁ = a`: `N_t = n + 1` means `a ≤ t` and `n` further events in the time `t - a`. -/
lemma count_cons {a : ℝ} (ha : 0 < a) {y : ℕ → ℝ} (h : Good y) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    count (cons (a, y)) t = n + 1 ↔ a ≤ t ∧ count y (t - a) = n := by
  have g : Good (cons (a, y)) := by
    refine ⟨fun i => by cases i with
      | zero => exact ha
      | succ i => exact h.1 i, ?_⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [arrival_cons]
    exact tendsto_atTop_add_const_left _ _ h.2
  rw [count_eq g ht, arrival_cons, arrival_cons]
  have nn : 0 ≤ arrival y n := by simpa using h.strictMono.monotone (Nat.zero_le n)
  constructor
  · rintro ⟨p, q⟩
    exact ⟨by linarith, (count_eq h (by linarith) n).mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨p, q⟩
    have := (count_eq h (by linarith) n).mp q
    exact ⟨by linarith, by linarith⟩

/-- **Step 2.** `N_t` has the Poisson distribution with the mean `r t`: the recursion
`p_{n+1}(t) = ∫_0^t r e^{-ra} p_n(t-a) da`. -/
theorem number (hr : 0 < r) (n : ℕ) : ∀ t : ℝ, 0 ≤ t → seqLaw r {x | count x t = n} =
    ENNReal.ofReal (Real.exp (-(r * t)) * (r * t) ^ n / n.factorial) := by
  have := prob_exp hr
  have := prob_seq hr
  obtain ⟨mc, c⟩ := cons_law hr
  induction n with
  | zero =>
    intro t ht
    have e : seqLaw r {x | count x t = 0} = expMeasure r (Ioi t) := by
      rw [← (waiting_seq hr).law 0, Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi]
      refine measure_congr ?_
      filter_upwards [good_seq hr] with x h
      simpa [arrival, ht] using count_eq h ht 0
    rw [e, exp_tail hr ht]; simp
  | succ n ih =>
    intro t ht
    have ms : MeasurableSet {x : ℕ → ℝ | count x t = n + 1} :=
      measurable_count t (measurableSet_singleton _)
    have pos : ∀ᵐ a ∂expMeasure r, 0 < a := by
      refine (prob_compl_eq_zero_iff measurableSet_Ioi).mpr ?_
      rw [exp_tail hr le_rfl]; simp
    have recur : seqLaw r {x | count x t = n + 1} = ∫⁻ a in Iic t,
        ENNReal.ofReal (Real.exp (-(r * (t - a))) * (r * (t - a)) ^ n / n.factorial)
          ∂expMeasure r := by
      nth_rw 1 [← c]
      rw [Measure.map_apply mc ms, Measure.prod_apply (mc ms), ← lintegral_indicator measurableSet_Iic]
      refine lintegral_congr_ae ?_
      filter_upwards [pos] with a ha
      by_cases hat : a ≤ t
      · rw [indicator_of_mem (mem_Iic.mpr hat), ← ih _ (sub_nonneg.mpr hat)]
        refine measure_congr ?_
        filter_upwards [good_seq hr] with y h
        exact (count_cons ha h ht n).trans (and_iff_right hat)
      · rw [indicator_of_notMem (by simpa using hat)]
        refine measure_mono_null (fun y hy => ?_) (ae_iff.mp (good_seq hr))
        exact fun h => hat ((count_cons ha h ht n).mp hy).1
    rw [recur, show expMeasure r = volume.withDensity (exponentialPDF r) from rfl,
      restrict_withDensity measurableSet_Iic, lintegral_withDensity_eq_lintegral_mul _
        (measurable_expPDF r) (by fun_prop)]
    have dens : ∫⁻ a in Iic t, (exponentialPDF r * fun a =>
        ENNReal.ofReal (Real.exp (-(r * (t - a))) * (r * (t - a)) ^ n / n.factorial)) a =
        ∫⁻ a in Icc 0 t, ENNReal.ofReal
          (Real.exp (-(r * t)) * r ^ (n + 1) / n.factorial * (t - a) ^ n) := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun a => ?_
      by_cases h0 : 0 ≤ a
      · by_cases h1 : a ≤ t
        · rw [indicator_of_mem (mem_Iic.mpr h1),
            indicator_of_mem (show a ∈ Icc 0 t from ⟨h0, h1⟩), Pi.mul_apply,
            exponentialPDF_of_nonneg h0,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show -((r : ℝ) * t) = -(r * a) + -(r * (t - a)) by ring, Real.exp_add,
            mul_pow]
          ring
        · rw [indicator_of_notMem (by simpa using h1),
            indicator_of_notMem (show a ∉ Icc 0 t from fun h => h1 h.2)]
      · rw [indicator_of_notMem (show a ∉ Icc 0 t from fun h => h0 h.1), indicator_apply]
        split_ifs
        · rw [Pi.mul_apply, exponentialPDF_of_neg (not_le.mp h0), zero_mul]
        · rfl
    have int : ∫ a in (0 : ℝ)..t, (t - a) ^ n = t ^ (n + 1) / (n + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun a => a ^ n) t]
      simp [integral_pow]
    rw [dens, ← ofReal_integral_eq_lintegral_ofReal, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul, int]
    · congr 1
      rw [Nat.factorial_succ]; push_cast
      field_simp
      ring
    · exact (by fun_prop : Continuous fun a : ℝ =>
        Real.exp (-(r * t)) * r ^ (n + 1) / n.factorial * (t - a) ^ n).integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
      have := sub_nonneg.mpr ha.2
      positivity

lemma poisson_value (hr : 0 < r) (t : ℝ≥0) (n : ℕ) :
    seqLaw r {x | count x t = n} = poissonMeasure (r * t) {n} := by
  rw [number hr n t t.coe_nonneg, poissonMeasure_singleton]; simp

/-- **Step 3**, part (a) for the sequence of waiting times on its own space. -/
theorem increments_seq (hr : 0 < r) : Increments (seqLaw r) r fun t x => count x t := by
  have := prob_seq hr
  intro m t t0 ht
  refine indep_of_values (fun j => (measurable_count _).sub (measurable_count _)) _ ?_
  suffices H : ∀ k : Fin m → ℕ, seqLaw r {x | ∀ j : Fin m,
      count x (t j.succ) - count x (t j.castSucc) = k j} =
        ∏ j, poissonMeasure (r * (t j.succ - t j.castSucc)) {k j} from H
  induction m with
  | zero => intro k; simp
  | succ m ih =>
    intro k
    set s := t (Fin.last m).castSucc with hs
    set l := t (Fin.last (m + 1)) - s with hl
    have hsl : t (Fin.last (m + 1)) = s + l :=
      (add_tsub_cancel_of_le (ht.monotone (Fin.le_last _))).symm
    obtain ⟨-, ind, ae⟩ := new_start hr s
    -- the first `m` increments are determined by the path up to `s`
    have le (j : Fin (m + 1)) : t j.castSucc ∈ Iic s :=
      ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
    let C : Set (Iic s → ℕ) := {q | ∀ j : Fin m,
      q ⟨t j.succ.castSucc, le _⟩ - q ⟨t j.castSucc.castSucc, le _⟩ = k j.castSucc}
    have mC : MeasurableSet C := by
      have : C = ⋂ j : Fin m, {q | q ⟨t j.succ.castSucc, le _⟩ -
          q ⟨t j.castSucc.castSucc, le _⟩ = k j.castSucc} := by ext q; simp [C]
      rw [this]
      refine .iInter fun j => ?_
      have : Measurable fun q : Iic s → ℕ => q ⟨t j.succ.castSucc, le _⟩ -
          q ⟨t j.castSucc.castSucc, le _⟩ := (measurable_pi_apply _).sub (measurable_pi_apply _)
      exact this (measurableSet_singleton _)
    have i := ind.measure_inter_preimage_eq_mul C {q | q l = k (Fin.last m)} mC
      (measurable_pi_apply l (measurableSet_singleton _))
    have e₁ : {x : ℕ → ℝ | ∀ j : Fin (m + 1),
        count x (t j.succ) - count x (t j.castSucc) = k j} =
        path s ⁻¹' C ∩ (fun x (u : ℝ≥0) => count x (s + u : ℝ≥0) - count x s) ⁻¹'
          {q | q l = k (Fin.last m)} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, C, path, Fin.forall_fin_succ',
        ← hsl, Fin.succ_last, Fin.succ_castSucc]
      rfl
    have e₂ : seqLaw r (path s ⁻¹' C) = ∏ j : Fin m,
        poissonMeasure (r * (t j.succ.castSucc - t j.castSucc.castSucc)) {k j.castSucc} :=
      ih (fun j => t j.castSucc) t0 (ht.comp Fin.strictMono_castSucc) fun j => k j.castSucc
    have e₃ : seqLaw r ((fun x (u : ℝ≥0) => count x (s + u : ℝ≥0) - count x s) ⁻¹'
        {q | q l = k (Fin.last m)}) = poissonMeasure (r * l) {k (Fin.last m)} := by
      rw [← poisson_value hr]
      have mv : MeasurableSet {x : ℕ → ℝ | count x l = k (Fin.last m)} :=
        measurable_count l (measurableSet_singleton _)
      nth_rw 2 [← renew_law hr s]
      rw [Measure.map_apply (measurable_renew s) mv]
      refine measure_congr ?_
      filter_upwards [ae] with x hx
      simp only [mem_preimage, mem_ofPred_eq, hx]
    rw [e₁, i, e₂, e₃, Fin.prod_univ_castSucc]
    rfl

/-- **`prob.processes.increments`**, proved by the loss of memory
(`prob.processes.increments.proof-by-memory`).
(a) A Poisson process with the rate `r > 0` has independent increments with Poisson distributions.
(b) Conversely, a process with this property and with increasing paths that are continuous from the
right and start at `0` is a Poisson process with the rate `r`: it counts the arrivals after
independent exponential waiting times; and almost surely all its jumps have the height `1`. -/
theorem increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hr : 0 < r) :
    (∀ N : ℝ≥0 → Ω → ℕ, IsPoisson P r N → Increments P r N) ∧
    ∀ M : ℝ≥0 → Ω → ℕ, Increments P r M → (∀ t, Measurable (M t)) →
      (∀ᵐ ω ∂P, Jumps.Path fun t => M t ω) →
      IsPoisson P r M ∧ ∀ᵐ ω ∂P, ∀ t, 0 < t → ∀ᶠ s in 𝓝[<] t, M t ω ≤ M s ω + 1 :=
  ⟨fun _ hN => increments_of_seq hr (increments_seq hr) hN,
    fun _ hM mm paths => Jumps.converse hr (increments_seq hr) hM mm paths⟩

end
end Arche.Lessons.Processes.MemoryIncrements
