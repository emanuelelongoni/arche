import Arche.Lessons.Martingales.SharedDraws

open MeasureTheory ProbabilityTheory Filter Finset
open Arche.Lessons.Martingales.SharedDraws
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Martingales.Patterns

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {ξ : ℕ → Ω → A} {P : A → ℝ} {w : ℕ → A} {l : ℕ}

/-- The word `w 0, …, w (l - 1)` appears as the block of the last `l` of the first `n` draws. -/
def appears (ξ : ℕ → Ω → A) (w : ℕ → A) (l n : ℕ) : Set Ω :=
  {ω | l ≤ n ∧ ∀ i < l, ξ (n - l + i) ω = w i}

/-- The number of draws until the word appears for the first time. -/
def wait (ξ : ℕ → Ω → A) (w : ℕ → A) (l : ℕ) : Ω → WithTop ℕ := first (appears ξ w l)

/-- The lengths `k` for which the first `k` letters are the same word as the last `k` letters. -/
def overlaps (w : ℕ → A) (l : ℕ) : Finset ℕ := {k ∈ Icc 1 l | ∀ i < k, w i = w (l - k + i)}

/-- The amount after `j` won bets. -/
def prize (P : A → ℝ) (w : ℕ → A) (j : ℕ) : ℝ := ∏ i ∈ range j, (P (w i))⁻¹

/-- What the gambler who comes before the draw `s` has after the first `n` draws: they have bet
`min(n - s, l)` times, and have the prize if all these bets were won. -/
def purse (ξ : ℕ → Ω → A) (P : A → ℝ) (w : ℕ → A) (l s n : ℕ) (ω : Ω) : ℝ :=
  if ∀ i < min (n - s) l, ξ (s + i) ω = w i then prize P w (min (n - s) l) else 0

/-- What all gamblers together have after `n` draws. -/
def income (ξ : ℕ → Ω → A) (P : A → ℝ) (w : ℕ → A) (l n : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ range n, purse ξ P w l s n ω

/-- The gain of a bet of the amount `1` on the letter `w j`. -/
def gain (P : A → ℝ) (w : ℕ → A) (j : ℕ) (x : A) : ℝ := (if x = w j then (P (w j))⁻¹ else 0) - 1

omit mΩ [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma purse_step {s n : ℕ} (h : s ≤ n) (ω : Ω) : purse ξ P w l s (n + 1) ω =
    purse ξ P w l s n ω + if n - s < l then purse ξ P w l s n ω * gain P w (n - s) (ξ n ω) else 0 := by
  by_cases h3 : n - s < l
  · rw [ite_eq_left h3]
    unfold purse
    rw [show min (n + 1 - s) l = n - s + 1 by omega, show min (n - s) l = n - s by omega]
    have last : s + (n - s) = n := by omega
    by_cases h2 : ∀ i < n - s, ξ (s + i) ω = w i
    · rw [ite_eq_left h2, gain]
      by_cases h4 : ξ n ω = w (n - s)
      · rw [ite_eq_left h4, ite_eq_left, prize, prize, prod_range_succ]
        · ring
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a | a
          · exact h2 i a
          · rw [a, last, h4]
      · rw [ite_eq_right h4, ite_eq_right]
        · ring
        · intro c
          have := c (n - s) (by omega)
          rw [last] at this
          exact h4 this
    · rw [ite_eq_right h2, ite_eq_right fun c => h2 fun i hi => c i (by omega)]
      ring
  · rw [ite_eq_right h3, add_zero]
    unfold purse
    rw [show min (n + 1 - s) l = l by omega, show min (n - s) l = l by omega]

omit mΩ [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma purse_start (n : ℕ) (ω : Ω) : purse ξ P w l n n ω = 1 := by simp [purse, prize]

/-- The letters are independent, and each letter `a` has the probability `P a > 0`. -/
structure Letters (ξ : ℕ → Ω → A) (μ : Measure Ω) (P : A → ℝ) : Prop where
  meas : ∀ i, Measurable (ξ i)
  indep : iIndepFun ξ μ
  prob : ∀ i a, μ.real {ω | ξ i ω = a} = P a
  pos : ∀ a, 0 < P a

namespace Letters
variable (W : Letters ξ μ P)
include W

lemma le_one (a : A) : P a ≤ 1 := by rw [← W.prob 0]; exact measureReal_le_one

lemma one_le_prize (j : ℕ) : 1 ≤ prize P w j :=
  by
  induction j with
  | zero => simp [prize]
  | succ j ih =>
    rw [prize, prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le ih ((one_le_inv₀ (W.pos _)).mpr (W.le_one _))

lemma prize_mono {i j : ℕ} (h : i ≤ j) : prize P w i ≤ prize P w j := by
  refine monotone_nat_of_le_succ (f := prize P w) (fun j => ?_) h
  rw [show prize P w (j + 1) = prize P w j * (P (w j))⁻¹ from prod_range_succ _ _]
  exact le_mul_of_one_le_right (zero_le_one.trans (W.one_le_prize j)) ((one_le_inv₀ (W.pos _)).mpr (W.le_one _))

lemma purse_bound (s n : ℕ) (ω : Ω) : |purse ξ P w l s n ω| ≤ prize P w l := by
  unfold purse
  split_ifs
  · rw [abs_of_pos (by linarith [W.one_le_prize (w := w) (min (n - s) l)])]
    exact W.prize_mono (min_le_right _ _)
  · rw [abs_zero]
    linarith [W.one_le_prize (w := w) l]

lemma gain_bound (j : ℕ) (x : A) : |gain P w j x| ≤ (P (w j))⁻¹ := by
  have := (one_le_inv₀ (W.pos (w j))).mpr (W.le_one _)
  unfold gain
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma purse_meas (s n : ℕ) : Measurable[past W.meas n] (purse ξ P w l s n) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {ω | ∀ i < min (n - s) l, ξ (s + i) ω = w i} =
      ⋂ i ∈ range (min (n - s) l), ξ (s + i) ⁻¹' {w i} := by ext; simp
  rw [this]
  refine Finset.measurableSet_biInter _ fun i hi => ?_
  have := mem_range.mp hi
  exact past_measurable W.meas (by omega) (measurableSet_singleton _)

lemma gain_mean (j n : ℕ) :
    Integrable (fun ω => gain P w j (ξ n ω)) μ ∧ ∫ ω, gain P w j (ξ n ω) ∂μ = 0 := by
  have m : MeasurableSet {ω | ξ n ω = w j} := W.meas n (measurableSet_singleton _)
  have i : Integrable ({ω | ξ n ω = w j}.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator m
  have e : (fun ω => gain P w j (ξ n ω)) =
      fun ω => (P (w j))⁻¹ * {ω | ξ n ω = w j}.indicator 1 ω - 1 := by
    funext ω
    by_cases h : ξ n ω = w j <;> simp [gain, Set.indicator, h]
  rw [e]
  refine ⟨(i.const_mul _).sub (integrable_const _), ?_⟩
  rw [integral_sub (i.const_mul _) (integrable_const _), integral_const_mul,
    integral_indicator_one m, W.prob, inv_mul_cancel₀ (W.pos _).ne']
  simp

omit W [IsProbabilityMeasure μ] in
/-- The change of the balance at the draw `n`: at most `l` gamblers play. -/
lemma balance_step (n : ℕ) (ω : Ω) : income ξ P w l (n + 1) ω - (n + 1 : ℕ) =
    income ξ P w l n ω - n + ∑ j ∈ range l,
      (if j ≤ n then purse ξ P w l (n - j) n ω else 0) * gain P w j (ξ n ω) := by
  have a : income ξ P w l (n + 1) ω = income ξ P w l n ω + 1 + ∑ s ∈ range (n + 1),
      if n - s < l then purse ξ P w l s n ω * gain P w (n - s) (ξ n ω) else 0 := by
    unfold income
    rw [sum_congr rfl fun s hs => purse_step (Nat.lt_succ_iff.mp (mem_range.mp hs)) ω,
      sum_add_distrib, sum_range_succ (fun s => purse ξ P w l s n ω), purse_start]
  have b : ∑ s ∈ range (n + 1),
      (if n - s < l then purse ξ P w l s n ω * gain P w (n - s) (ξ n ω) else 0) =
      ∑ j ∈ range l, (if j ≤ n then purse ξ P w l (n - j) n ω else 0) * gain P w j (ξ n ω) := by
    rw [← sum_range_reflect]
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter, ← sum_filter]
    refine sum_congr ?_ fun j hj => ?_
    · ext j; simp; omega
    · have : j ≤ n := by simp at hj; omega
      simp only [Nat.add_sub_cancel, show n - (n - j) = j by omega]
  rw [a, b]
  push_cast
  ring

/-- Step 1. The income minus the payments is a martingale with bounded steps. -/
lemma balance : Martingale (fun n ω => income ξ P w l n ω - n) (past W.meas) μ := by
  refine fair_bets W.meas W.indep (range l)
    (Y := fun j n ω => if j ≤ n then purse ξ P w l (n - j) n ω else 0) (g := gain P w)
    (c := fun _ => prize P w l) (x := 0) (fun j n => ?_) (fun j n ω => ?_)
    (fun j => ?_) (fun j n => (W.gain_mean j n).1) (fun j n => (W.gain_mean j n).2)
    (fun ω => by simp [income]) balance_step
  · by_cases h : j ≤ n
    · simpa only [h, ite_true] using W.purse_meas (n - j) n
    · simpa only [h, ite_false] using measurable_const
  · split_ifs
    · exact W.purse_bound _ _ _
    · rw [abs_zero]; linarith [W.one_le_prize (w := w) l]
  · exact (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const).sub_const _

lemma balance_bound (n : ℕ) (ω : Ω) :
    |(income ξ P w l (n + 1) ω - (n + 1 : ℕ)) - (income ξ P w l n ω - n)| ≤
      ∑ j ∈ range l, prize P w l * (P (w j))⁻¹ := by
  rw [balance_step, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have z : 0 ≤ prize P w l := by linarith [W.one_le_prize (w := w) l]
  refine mul_le_mul ?_ (W.gain_bound j _) (abs_nonneg _) z
  split_ifs
  · exact W.purse_bound _ _ _
  · rwa [abs_zero]

lemma wait_stopping : IsStoppingTime (past W.meas) (wait ξ w l) := by
  refine first_stopping fun n => ?_
  by_cases h : l ≤ n
  · have : appears ξ w l n = ⋂ i ∈ range l, ξ (n - l + i) ⁻¹' {w i} := by
      ext; simp [appears, h]
    rw [this]
    refine MeasurableSet.biInter (m := past W.meas n) (Set.to_countable _) fun i hi => ?_
    have := mem_range.mp hi
    exact past_measurable W.meas (by omega) (measurableSet_singleton _)
  · have : appears ξ w l n = ∅ := by ext; simp [appears, h]
    rw [this]
    exact @MeasurableSet.empty _ (past W.meas n)

/-- Step 2. The waiting time has a finite mean. -/
lemma stepTwo (hl : 0 < l) : ∫⁻ ω, ENat.toENNReal (wait ξ w l ω) ∂μ < ∞ := by
  have pos : 0 < ∏ i ∈ range l, P (w i) := prod_pos fun i _ => W.pos _
  refine block_mean W.meas W.indep W.wait_stopping hl (ρ := ∏ i ∈ range l, P (w i)) pos
    (prod_le_one₀ (fun i _ => (W.pos _).le) fun i _ => W.le_one _)
    (fun j => {ω | ∀ i ∈ Finset.Ico (j * l) ((j + 1) * l), ξ i ω ∈ ({w (i - j * l)} : Set A)})
    (fun j => ?_) (fun j => ?_) ?_
  · have : {ω | ∀ i ∈ Finset.Ico (j * l) ((j + 1) * l), ξ i ω ∈ ({w (i - j * l)} : Set A)} =
        ⋂ i ∈ Finset.Ico (j * l) ((j + 1) * l), ξ i ⁻¹' {w (i - j * l)} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun i hi =>
      draw_measurable (S := Set.Ico _ _) (Finset.mem_Ico.mp hi) (measurableSet_singleton _)
  · rw [all_draws W.indep _ (C := fun i => {w (i - j * l)}) fun _ => measurableSet_singleton _]
    simp only [Set.mem_singleton_iff, W.prob]
    rw [prod_Ico_eq_prod_range]
    simp [add_mul]
  · intro j ω hw _
    refine first_le.mpr ⟨(j + 1) * l, le_rfl, by rw [add_mul]; omega, fun i hi => ?_⟩
    rw [show (j + 1) * l - l = j * l by rw [add_mul]; omega]
    have := hw (j * l + i) (Finset.mem_Ico.mpr ⟨by omega, by rw [add_mul]; omega⟩)
    simpa using this

omit W in
/-- Step 3. At the time `T` the gamblers have together the constant of the theorem. -/
lemma income_at {n : ℕ} {ω : Ω} (h : wait ξ w l ω = WithTop.some n) :
    income ξ P w l n ω = ∑ k ∈ overlaps w l, prize P w k := by
  obtain ⟨⟨hn, last⟩, before⟩ := first_mem h
  have each : ∀ k ∈ Icc 1 n, purse ξ P w l (n - k) n ω = if k ∈ overlaps w l then prize P w k else 0 := by
    intro k hk
    obtain ⟨k1, k2⟩ := mem_Icc.mp hk
    unfold purse
    by_cases kl : k ≤ l
    · have e : min (n - (n - k)) l = k := by omega
      rw [e]
      refine if_congr ?_ rfl rfl
      simp only [overlaps, mem_filter, mem_Icc, k1, kl, and_self, true_and]
      refine forall₂_congr fun i hi => ?_
      have := last (l - k + i) (by omega)
      rw [show n - l + (l - k + i) = n - k + i by omega] at this
      rw [this, eq_comm]
    · have e : min (n - (n - k)) l = l := by omega
      rw [e, ite_eq_right, ite_eq_right]
      · intro c; simp [overlaps] at c; omega
      · intro c
        refine before (n - k + l) (by omega) ⟨by omega, fun i hi => ?_⟩
        rw [Nat.add_sub_cancel]
        exact c i hi
  calc income ξ P w l n ω = ∑ k ∈ Icc 1 n, purse ξ P w l (n - k) n ω := by
        refine sum_nbij' (fun s => n - s) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
        · intro s hs; simp at hs ⊢; omega
        · intro s hs; simp at hs ⊢; omega
        · intro s hs; simp at hs ⊢; omega
        · intro s hs; simp at hs ⊢; omega
        · intro s hs; simp at hs; rw [show n - (n - s) = s by omega]
    _ = _ := by
        rw [sum_congr rfl each, ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext k; simp [overlaps]; omega

/-- The last step: income and payment have the same mean at the time `T`. -/
lemma stepThree (hl : 0 < l) : ∫⁻ ω, ENat.toENNReal (wait ξ w l ω) ∂μ =
    ENNReal.ofReal (∑ k ∈ overlaps w l, prize P w k) := by
  have fin := W.stepTwo (w := w) hl
  have T := W.wait_stopping (w := w) (l := l)
  obtain ⟨int, eq⟩ := mean_toReal T fin
  have ae : ∀ᵐ ω ∂μ, wait ξ w l ω < ⊤ := time_finite T fin
  obtain ⟨use, _, ui⟩ := Stopping.stopping (W.balance (w := w) (l := l)) T ae
  have fair := (use (ui fin.ne ⟨_, fun n => ae_of_all _ (W.balance_bound n)⟩)).2
  have val : ∀ᵐ ω ∂μ, stoppedValue (fun n ω => income ξ P w l n ω - n) (wait ξ w l) ω =
      ∑ k ∈ overlaps w l, prize P w k - (((wait ξ w l ω).untopD 0 : ℕ) : ℝ) := by
    filter_upwards [ae] with ω h
    obtain ⟨t, e⟩ := WithTop.ne_top_iff_exists.mp h.ne
    rw [Stopping.value_coe e.symm, income_at e.symm, ← e, WithTop.untopD_coe]
  rw [integral_congr_ae val, integral_sub (integrable_const _) int] at fair
  simp only [integral_const, probReal_univ, one_smul, income, range_zero, sum_empty,
    Nat.cast_zero, sub_zero] at fair
  rw [eq, ← sub_eq_zero.mp fair]

end Letters

/-- prob.martingales.patterns.proof. The mean waiting time for a word `w` of length `l ≥ 1` is the
sum of `1/(p(w₁)⋯p(w_k))` over the lengths `k` of its overlaps with itself. -/
theorem waiting (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    (hP : ∀ i a, μ.real {ω | ξ i ω = a} = P a) (h0 : ∀ a, 0 < P a) (hl : 1 ≤ l) :
    ∫⁻ ω, ENat.toENNReal (wait ξ w l ω) ∂μ =
      ENNReal.ofReal (∑ k ∈ overlaps w l, 1 / ∏ i ∈ range k, P (w i)) := by
  rw [Letters.stepThree ⟨hm, hi, hP, h0⟩ hl]
  simp [prize]

end Arche.Lessons.Martingales.Patterns
