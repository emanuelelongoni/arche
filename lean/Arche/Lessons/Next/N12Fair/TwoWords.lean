import Arche.Lessons.Martingales.Patterns

/-!
# Which word comes first

The letters are the independent draws `ξ 0, ξ 1, …`, and a word of length `l` is given by the letters
`w 0, …, w (l - 1)`. The queue of players, its balance and the time `wait ξ w l`, at which the word
`w` appears for the first time, are those of the certificate of `prob.martingales.patterns`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.TwoWords
open MeasureTheory ProbabilityTheory Filter
open Arche.Lessons.Martingales Arche.Lessons.Martingales.SharedDraws
open Arche.Lessons.Martingales.Patterns
open scoped ENNReal Topology

section words
variable {A : Type*} [DecidableEq A]

/-- The word `u` is a block of consecutive letters of the word `v`. -/
def Block (u : ℕ → A) (l : ℕ) (v : ℕ → A) (m : ℕ) : Prop :=
  ∃ j, j + l ≤ m ∧ ∀ i < l, v (j + i) = u i

/-- The number `(r, s)`: the sum of `1 / (p(s_1) ⋯ p(s_k))` over all `k ≥ 1`, at most as large as the
lengths `l` and `m` of `r` and `s`, for which the last `k` letters of `r` are the first `k` letters
of `s`. -/
def meet (P : A → ℝ) (r : ℕ → A) (l : ℕ) (s : ℕ → A) (m : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 (min l m)).filter fun k => ∀ i < k, r (l - k + i) = s i,
    1 / ∏ i ∈ Finset.range k, P (s i)

lemma meet_self (P : A → ℝ) (s : ℕ → A) (m : ℕ) :
    meet P s m s m = ∑ k ∈ overlaps s m, prize P s k := by
  unfold meet overlaps
  rw [min_self]
  refine Finset.sum_congr (Finset.filter_congr fun k _ => ?_) fun k _ => by simp [prize]
  exact forall₂_congr fun i _ => eq_comm

end words

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {ξ : ℕ → Ω → A} {P : A → ℝ} {u v : ℕ → A} {l m : ℕ}

/-- The number of draws until one of the two words appears. -/
def either (ξ : ℕ → Ω → A) (u : ℕ → A) (l : ℕ) (v : ℕ → A) (m : ℕ) (ω : Ω) : WithTop ℕ :=
  min (wait ξ u l ω) (wait ξ v m ω)

omit mΩ [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- If `u` appears at the time `n` and `v` not later than at the time `n`, one is a block of the
other. -/
lemma no_block (hu : ¬ Block u l v m) (hv : ¬ Block v m u l) {n k : ℕ} {ω : Ω}
    (h : ω ∈ appears ξ u l n) (h' : ω ∈ appears ξ v m k) (kn : k ≤ n) (nk : n - l ≤ k - m ∨ k = n) :
    False := by
  obtain ⟨a, b⟩ := h
  obtain ⟨c, d⟩ := h'
  by_cases le : n - l ≤ k - m
  · refine hv ⟨k - m - (n - l), by omega, fun i hi => ?_⟩
    rw [← d i hi, ← b _ (by omega)]
    congr 1
    omega
  · have : k = n := nk.resolve_left le
    refine hu ⟨n - l - (k - m), by omega, fun i hi => ?_⟩
    rw [← b i hi, ← d _ (by omega)]
    congr 1
    omega

omit mΩ [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The two words cannot appear at the same draw. -/
lemma not_both (hu : ¬ Block u l v m) (hv : ¬ Block v m u l) {ω : Ω}
    (h : either ξ u l v m ω < ⊤) : wait ξ u l ω < wait ξ v m ω ∨ wait ξ v m ω < wait ξ u l ω := by
  refine lt_or_gt_of_ne fun e => ?_
  rw [either, ← e, min_self] at h
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
  exact no_block hu hv (first_mem hn.symm).1 (first_mem (e.symm.trans hn.symm)).1 le_rfl (.inr rfl)

omit mΩ [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- If `u` has just appeared, and `v` not yet, the players who bet on `v` have `(u, v)` coins. -/
lemma income_other (hu : ¬ Block u l v m) {n : ℕ} {ω : Ω} (h : wait ξ u l ω = WithTop.some n)
    (h' : wait ξ u l ω < wait ξ v m ω) : income ξ P v m n ω = meet P u l v m := by
  obtain ⟨hn, last⟩ := (first_mem h).1
  rw [h] at h'
  have before := lt_first.mp h'
  have each : ∀ k ∈ Finset.Icc 1 n, purse ξ P v m (n - k) n ω =
      if k ∈ (Finset.Icc 1 (min l m)).filter fun k => ∀ i < k, u (l - k + i) = v i then
        1 / ∏ i ∈ Finset.range k, P (v i) else 0 := by
    intro k hk
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.mp hk
    unfold purse
    by_cases km : k ≤ m
    · rw [show min (n - (n - k)) m = k by omega]
      refine if_congr ?_ (by simp [prize]) rfl
      by_cases kl : k ≤ l
      · simp only [Finset.mem_filter, Finset.mem_Icc, k1, le_min_iff, kl, km, and_self, true_and]
        refine forall₂_congr fun i hi => ?_
        have := last (l - k + i) (by omega)
        rw [show n - l + (l - k + i) = n - k + i by omega] at this
        rw [this]
      · -- a number `k` larger than the length of `u` does not occur
        refine iff_of_false (fun c => hu ⟨k - l, by omega, fun i hi => ?_⟩) fun c => ?_
        · rw [← c (k - l + i) (by omega), ← last i hi]
          congr 1
          omega
        · simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff] at c
          omega
    · rw [show min (n - (n - k)) m = m by omega, ite_eq_right, ite_eq_right]
      · intro c
        simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff] at c
        omega
      · intro c
        refine before (n - k + m) (by omega) ⟨by omega, fun i hi => ?_⟩
        rw [Nat.add_sub_cancel]
        exact c i hi
  calc income ξ P v m n ω = ∑ k ∈ Finset.Icc 1 n, purse ξ P v m (n - k) n ω := by
        refine Finset.sum_nbij' (fun s => n - s) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
        · intro s hs; simp at hs ⊢; omega
        · intro s hs; simp at hs ⊢; omega
        · intro s hs; simp at hs ⊢; omega
        · intro s hs; simp at hs ⊢; omega
        · intro s hs; simp at hs; rw [show n - (n - s) = s by omega]
    _ = _ := by
        rw [Finset.sum_congr rfl each, ← Finset.sum_filter, meet]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
        constructor
        · exact fun a => a.2
        · exact fun a => ⟨⟨a.1.1, by omega⟩, a⟩

/-- The time as a real number. -/
def num (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ := ((τ ω).untopD 0 : ℕ)

variable (W : Letters ξ μ P)
include W

lemma either_stopping : IsStoppingTime (past W.meas) (either ξ u l v m) :=
  W.wait_stopping.min W.wait_stopping

lemma either_mean (hl : 1 ≤ l) :
    ∫⁻ ω, ENat.toENNReal (either ξ u l v m ω) ∂μ < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (W.stepTwo (w := u) hl)
  exact ENat.toENNReal_le.mpr (min_le_left _ _)

lemma either_finite (hl : 1 ≤ l) : ∀ᵐ ω ∂μ, either ξ u l v m ω < ⊤ :=
  time_finite (either_stopping W) (either_mean W hl)

/-- The players who bet on `w` have paid as much as they have, on average, at every time with a
finite mean. -/
lemma paid (w : ℕ → A) (k : ℕ) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (past W.meas) τ)
    (fin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ < ∞) :
    Integrable (num τ) μ ∧ Integrable (stoppedValue (income ξ P w k) τ) μ ∧
      ∫ ω, num τ ω ∂μ = ∫ ω, stoppedValue (income ξ P w k) τ ω ∂μ := by
  have int : Integrable (num τ) μ := (mean_toReal hτ fin).1
  have ae := time_finite hτ fin
  obtain ⟨use, _, ui⟩ := Stopping.stopping (W.balance (w := w) (l := k)) hτ ae
  obtain ⟨i, fair⟩ := use (ui fin.ne ⟨_, fun n => ae_of_all _ (W.balance_bound n)⟩)
  have e : ∀ᵐ ω ∂μ, stoppedValue (fun n ω => income ξ P w k n ω - n) τ ω + num τ ω =
      stoppedValue (income ξ P w k) τ ω := by
    filter_upwards [ae] with ω h
    obtain ⟨t, e⟩ := WithTop.ne_top_iff_exists.mp h.ne
    rw [Stopping.value_coe e.symm, Stopping.value_coe e.symm, num, ← e, WithTop.untopD_coe]
    ring
  refine ⟨int, (i.add int).congr e, ?_⟩
  rw [← integral_congr_ae e, integral_add i int, fair]
  simp [income]

lemma wait_event (w w' : ℕ → A) (k k' : ℕ) :
    MeasurableSet {ω | wait ξ w k ω < wait ξ w' k' ω} := by
  have e : {ω | wait ξ w k ω < wait ξ w' k' ω} =
      ⋃ n : ℕ, {ω | wait ξ w k ω ≤ n} ∩ {ω | wait ξ w' k' ω ≤ n}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, not_le]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne_top
      exact ⟨n, hn.symm.le, hn.trans_lt h⟩
    · rintro ⟨n, a, b⟩
      exact a.trans_lt b
  rw [e]
  exact MeasurableSet.iUnion fun n => ((past W.meas).le n _ (W.wait_stopping n)).inter
    ((past W.meas).le n _ (W.wait_stopping n)).compl

/-- The chances to be first have the sum `1`. -/
lemma chances (hu : ¬ Block u l v m) (hv : ¬ Block v m u l) (hl : 1 ≤ l) :
    μ.real {ω | wait ξ u l ω < wait ξ v m ω} + μ.real {ω | wait ξ v m ω < wait ξ u l ω} = 1 := by
  rw [← measureReal_union (Set.disjoint_left.mpr fun ω
    (a : wait ξ u l ω < wait ξ v m ω) (b : wait ξ v m ω < wait ξ u l ω) => lt_asymm a b)
    (wait_event W _ _ _ _)]
  refine (measureReal_congr ?_).trans (probReal_univ (μ := μ))
  filter_upwards [either_finite W (v := v) (m := m) hl] with ω h
  exact iff_of_true (not_both hu hv h) trivial

omit [Fintype A] [DecidableEq A] in
/-- `u` can be the first, because the first letters can form `u`. -/
lemma can_win (hv : ¬ Block v m u l) : 0 < μ.real {ω | wait ξ u l ω < wait ξ v m ω} := by
  have first : 0 < μ.real {ω | ∀ i ∈ Finset.range l, ξ i ω ∈ ({u i} : Set A)} := by
    rw [all_draws W.indep _ (C := fun i => {u i}) fun _ => measurableSet_singleton _]
    simp only [Set.mem_singleton_iff, W.prob]
    exact Finset.prod_pos fun i _ => W.pos _
  refine first.trans_le (measureReal_mono fun ω hω => ?_)
  have hω : ∀ i < l, ξ i ω = u i := fun i hi => hω i (Finset.mem_range.mpr hi)
  have a : wait ξ u l ω ≤ WithTop.some l :=
    first_le.mpr ⟨l, le_rfl, le_rfl, fun i hi => by rw [Nat.sub_self, zero_add]; exact hω i hi⟩
  refine lt_of_le_of_lt a (lt_first.mpr fun k hk ⟨c, d⟩ => hv ⟨k - m, by omega, fun i hi => ?_⟩)
  rw [← d i hi, hω _ (by omega)]

/-- Step 1. The equation for the players who bet on `v`. -/
lemma equation (hu : ¬ Block u l v m) (hv : ¬ Block v m u l) (hl : 1 ≤ l) :
    ∫ ω, num (either ξ u l v m) ω ∂μ =
      μ.real {ω | wait ξ u l ω < wait ξ v m ω} * meet P u l v m +
        μ.real {ω | wait ξ v m ω < wait ξ u l ω} * meet P v m v m := by
  rw [(paid W v m (either_stopping W) (either_mean W hl)).2.2]
  have e : ∀ᵐ ω ∂μ, stoppedValue (income ξ P v m) (either ξ u l v m) ω =
      {ω | wait ξ u l ω < wait ξ v m ω}.indicator (fun _ => meet P u l v m) ω +
        {ω | wait ξ v m ω < wait ξ u l ω}.indicator (fun _ => meet P v m v m) ω := by
    filter_upwards [either_finite W (v := v) (m := m) hl] with ω h
    rcases not_both hu hv h with a | a
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp a.ne_top
      have t : either ξ u l v m ω = WithTop.some n := (min_eq_left a.le).trans hn.symm
      rw [Stopping.value_coe t, income_other hu hn.symm a, Set.indicator_of_mem a,
        Set.indicator_of_notMem (fun b => lt_asymm a b), add_zero]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp a.ne_top
      have t : either ξ u l v m ω = WithTop.some n := (min_eq_right a.le).trans hn.symm
      rw [Stopping.value_coe t, Letters.income_at hn.symm,
        Set.indicator_of_notMem (fun b => lt_asymm a b), Set.indicator_of_mem a, zero_add, meet_self]
  have mu := wait_event W u v l m
  have mv := wait_event W v u m l
  rw [integral_congr_ae e, integral_add ((integrable_const _).indicator mu)
    ((integrable_const _).indicator mv), integral_indicator_const _ mu, integral_indicator_const _ mv]
  rfl

/-- Step 3. If `u` is the first, the mean number of further draws until `v` appears is
`(v, v) - (u, v)`. So this number is positive. -/
lemma further (hu : ¬ Block u l v m) (hv : ¬ Block v m u l) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ∫ ω in {ω | wait ξ u l ω < wait ξ v m ω}, (num (wait ξ v m) ω - num (wait ξ u l) ω) ∂μ =
      μ.real {ω | wait ξ u l ω < wait ξ v m ω} * (meet P v m v m - meet P u l v m) ∧
    0 < meet P v m v m - meet P u l v m := by
  have mU := wait_event W u v l m
  have pU := can_win W (u := u) (l := l) hv
  have fv := W.stepTwo (w := v) hm
  obtain ⟨iv, _, ev⟩ := paid W v m W.wait_stopping fv
  obtain ⟨it, _, _⟩ := paid W v m (either_stopping W (u := u) (v := v) (m := m)) (either_mean W hl)
  -- when `v` appears, the players have `(v, v)` coins
  have full : ∫ ω, num (wait ξ v m) ω ∂μ = meet P v m v m := by
    rw [ev, meet_self]
    have : ∀ᵐ ω ∂μ, stoppedValue (income ξ P v m) (wait ξ v m) ω =
        ∑ k ∈ overlaps v m, prize P v k := by
      filter_upwards [time_finite W.wait_stopping fv] with ω h
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
      rw [Stopping.value_coe hn.symm, Letters.income_at hn.symm]
    rw [integral_congr_ae this]
    simp
  have eq := equation W hu hv hl
  have sum := chances W hu hv hl
  -- further draws are needed only if `u` is the first
  have only : ∫ ω in {ω | wait ξ u l ω < wait ξ v m ω}, (num (wait ξ v m) ω - num (wait ξ u l) ω) ∂μ =
      ∫ ω, (num (wait ξ v m) ω - num (either ξ u l v m) ω) ∂μ := by
    rw [← integral_indicator mU]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases a : wait ξ u l ω < wait ξ v m ω
    · rw [Set.indicator_of_mem a]
      simp only [num, either, min_eq_left a.le]
    · rw [Set.indicator_of_notMem a]
      simp only [num, either, min_eq_right (not_lt.mp a), sub_self]
  have value : ∫ ω in {ω | wait ξ u l ω < wait ξ v m ω},
      (num (wait ξ v m) ω - num (wait ξ u l) ω) ∂μ =
      μ.real {ω | wait ξ u l ω < wait ξ v m ω} * (meet P v m v m - meet P u l v m) := by
    rw [only, integral_sub iv it, full, eq]
    linear_combination (-(meet P v m v m)) * sum
  refine ⟨value, ?_⟩
  -- it is at least the chance of `u`, since at least one more draw is needed
  have low : μ.real {ω | wait ξ u l ω < wait ξ v m ω} ≤ ∫ ω in {ω | wait ξ u l ω < wait ξ v m ω},
      (num (wait ξ v m) ω - num (wait ξ u l) ω) ∂μ := by
    have iu := (paid W v m W.wait_stopping (W.stepTwo (w := u) hl)).1
    calc _ = ∫ _ω in {ω | wait ξ u l ω < wait ξ v m ω}, (1 : ℝ) ∂μ := by simp
      _ ≤ _ := by
        refine setIntegral_mono_on_ae (integrable_const _).integrableOn (iv.sub iu).integrableOn mU ?_
        filter_upwards [time_finite W.wait_stopping fv] with ω h a
        have a : wait ξ u l ω < wait ξ v m ω := a
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp a.ne_top
        rw [← hn, ← hk, WithTop.coe_lt_coe] at a
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast a
        rw [num, num, ← hn, ← hk, WithTop.untopD_coe, WithTop.untopD_coe]
        linarith
  rw [value] at low
  exact pos_of_mul_pos_right (pU.trans_le low) pU.le

omit W in
/-- prob.martingales.two-words.proof. Letters of a finite alphabet are drawn independently, each with
a chance `P a > 0`, and none of the words `u`, `v` of the lengths `l, m ≥ 1` is a block of the other.
Then `a = (u,u) - (u,v)` and `b = (v,v) - (v,u)` are positive, almost surely one of the two words
appears, and `u` appears before `v` with the chance `b / (a + b)`. -/
theorem two_words (hξ : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    (hP : ∀ i a, μ.real {ω | ξ i ω = a} = P a) (h0 : ∀ a, 0 < P a) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hu : ¬ Block u l v m) (hv : ¬ Block v m u l) :
    0 < meet P u l u l - meet P u l v m ∧ 0 < meet P v m v m - meet P v m u l ∧
    (∀ᵐ ω ∂μ, ∃ n, ω ∈ appears ξ u l n ∨ ω ∈ appears ξ v m n) ∧
    μ.real {ω | wait ξ u l ω < wait ξ v m ω} = (meet P v m v m - meet P v m u l) /
      ((meet P u l u l - meet P u l v m) + (meet P v m v m - meet P v m u l)) := by
  have W : Letters ξ μ P := ⟨hξ, hi, hP, h0⟩
  let pu := μ.real {ω | wait ξ u l ω < wait ξ v m ω}
  let pv := μ.real {ω | wait ξ v m ω < wait ξ u l ω}
  have pu0 : 0 < pu := can_win W hv
  have pv0 : 0 < pv := can_win W hu
  have sum : pu + pv = 1 := chances W hu hv hl
  -- Step 2: the two equations and their difference
  have e1 := equation W hu hv hl
  have e2 := equation W hv hu hm
  have same : either ξ v m u l = either ξ u l v m := funext fun ω => min_comm _ _
  rw [same, e1] at e2
  have diff : pu * (meet P u l u l - meet P u l v m) = pv * (meet P v m v m - meet P v m u l) := by
    linear_combination (-1 : ℝ) * e2
  -- Step 3: the sum of the two differences is positive, and they have the same sign
  have d1 := (further W hu hv hl hm).2
  have d2 := (further W hv hu hm hl).2
  generalize ha : meet P u l u l - meet P u l v m = a at *
  generalize hb : meet P v m v m - meet P v m u l = b at *
  have ab : 0 < a + b := by linarith
  have a0 : 0 < a := by
    by_contra c
    have b0 : 0 < b := by linarith
    have := mul_pos pv0 b0
    have := mul_nonpos_of_nonneg_of_nonpos pu0.le (not_lt.mp c)
    linarith
  have b0 : 0 < b := pos_of_mul_pos_right (diff ▸ mul_pos pu0 a0) pv0.le
  refine ⟨a0, b0, ?_, ?_⟩
  · filter_upwards [either_finite W (u := u) (v := v) (m := m) hl] with ω h
    rcases min_lt_iff.mp h with h | h <;>
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
    · exact ⟨n, .inl (first_mem hn.symm).1⟩
    · exact ⟨n, .inr (first_mem hn.symm).1⟩
  · rw [eq_div_iff ab.ne']
    change pu * (a + b) = b
    linear_combination diff + b * sum

end Arche.Lessons.Next.N12Fair.TwoWords
