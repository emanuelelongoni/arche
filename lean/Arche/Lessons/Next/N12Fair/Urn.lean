import Arche.Lessons.Next.N12Fair.NoDebts
import Arche.Lessons.Next.N12Walks.Shared

/-!
# The urn in which each colour drawn becomes more frequent

`D n` is the draw with the number `n + 1`, and `true` is red. Before it the urn holds `n + 2` balls.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.Urn
open MeasureTheory ProbabilityTheory Filter
open Arche.Lessons.Martingales.SharedDraws
open Arche.Lessons.Next.N12Walks.Shared (ext)
open scoped ENNReal Topology

/-- The number of red balls after `n` draws with the results `x`. -/
def red (x : ℕ → Bool) (n : ℕ) : ℕ := 1 + ((Finset.range n).filter fun i => x i = true).card

lemma red_succ (x : ℕ → Bool) (n : ℕ) : red x (n + 1) = red x n + if x n = true then 1 else 0 := by
  rw [red, red, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]; ring
  · rfl

lemma red_congr {x y : ℕ → Bool} {n : ℕ} (h : ∀ i < n, x i = y i) : red x n = red y n := by
  rw [red, red]
  congr 2
  exact Finset.filter_congr fun i hi => by rw [h i (Finset.mem_range.mp hi)]

lemma red_le (x : ℕ → Bool) (n : ℕ) : red x n ≤ n + 1 := by
  have := Finset.card_filter_le (Finset.range n) fun i => x i = true
  rw [Finset.card_range] at this
  unfold red
  omega

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {D : ℕ → Ω → Bool}

/-- The draws from the urn: after `n` draws with any results `w`, the next ball is red with the
chance "number of red balls, divided by `n + 2`". -/
structure Draws (D : ℕ → Ω → Bool) (μ : Measure Ω) : Prop where
  meas : ∀ n, Measurable (D n)
  draw : ∀ (n : ℕ) (w : ℕ → Bool), μ.real {ω | (∀ i < n, D i ω = w i) ∧ D n ω = true} =
    red w n / (n + 2) * μ.real {ω | ∀ i < n, D i ω = w i}

/-- The number of red balls after `n` draws. -/
def R (D : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : ℕ := red (fun i => D i ω) n

/-- The share of the red balls after `n` draws. -/
def share (D : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : ℝ := R D n ω / (n + 2)

/-- The results of the first `n` draws. -/
def past_draws (D : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : Fin n → Bool := fun i => D i ω

omit mΩ in
lemma R_past (n : ℕ) (ω : Ω) : R D n ω = red (ext (past_draws D n ω)) n :=
  red_congr fun i hi => by simp [ext, hi, past_draws]

omit mΩ in
lemma R_succ (n : ℕ) (ω : Ω) : R D (n + 1) ω = R D n ω + if D n ω = true then 1 else 0 :=
  red_succ _ _

omit mΩ in
lemma share_mem (n : ℕ) (ω : Ω) : share D n ω ∈ Set.Icc (0 : ℝ) 1 := by
  have : (R D n ω : ℝ) ≤ n + 1 := by exact_mod_cast red_le (fun i => D i ω) n
  refine ⟨by unfold share; positivity, ?_⟩
  rw [share, div_le_one (by positivity)]
  linarith

namespace Draws
variable (U : Draws D μ)
include U

lemma past_meas (n : ℕ) : Measurable (past_draws D n) := measurable_pi_iff.mpr fun i => U.meas i

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma R_meas (n : ℕ) : Measurable[past U.meas n] (R D n) := by
  have e : R D n = fun ω => 1 + ∑ i ∈ Finset.range n, if D i ω = true then 1 else 0 := by
    ext ω; rw [R, red, Finset.card_filter]
  rw [e]
  refine measurable_const.add (Finset.measurable_sum _ fun i hi => ?_)
  exact Measurable.ite (past_measurable U.meas (Finset.mem_range.mp hi) (measurableSet_singleton _))
    measurable_const measurable_const

/-- If `R n = r`, the next draw is red with the chance `r / (n + 2)`: for every function `f` of the
first `n` draws, the mean of `f` over the event "red" is the mean of `f` times the share. -/
lemma next (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ∫ ω, f (past_draws D n ω) * (if D n ω = true then 1 else 0) ∂μ =
      ∫ ω, f (past_draws D n ω) * share D n ω ∂μ := by
  have ev (w : Fin n → Bool) : {ω | past_draws D n ω = w} = {ω | ∀ i < n, D i ω = ext w i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff, past_draws]
    exact ⟨fun h i hi => by simpa [ext, hi] using h ⟨i, hi⟩,
      fun h i => by simpa [ext, i.2] using h i i.2⟩
  have mw (w : Fin n → Bool) : MeasurableSet {ω | past_draws D n ω = w} :=
    U.past_meas n (measurableSet_singleton w)
  have md : MeasurableSet {ω | D n ω = true} := U.meas n (measurableSet_singleton true)
  have left (ω) : f (past_draws D n ω) * (if D n ω = true then 1 else 0) =
      ∑ w, f w * ({ω | past_draws D n ω = w} ∩ {ω | D n ω = true}).indicator (1 : Ω → ℝ) ω := by
    rw [Finset.sum_eq_single (past_draws D n ω)]
    · simp [Set.indicator]
    · intro w _ h
      simp [Set.indicator, h.symm]
    · simp
  have right (ω) : f (past_draws D n ω) * share D n ω =
      ∑ w, f w * (red (ext w) n / (n + 2)) * {ω | past_draws D n ω = w}.indicator (1 : Ω → ℝ) ω := by
    rw [Finset.sum_eq_single (past_draws D n ω)]
    · simp [Set.indicator, share, R_past]
    · intro w _ h
      simp [Set.indicator, h.symm]
    · simp
  simp_rw [left, right]
  have one {S : Set Ω} (hS : MeasurableSet S) : Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [integral_finsetSum _ fun w _ => (one ((mw w).inter md)).const_mul _,
    integral_finsetSum _ fun w _ => (one (mw w)).const_mul _]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_const_mul, integral_const_mul, integral_indicator_one ((mw w).inter md),
    integral_indicator_one (mw w), mul_assoc, ev w]
  exact congrArg (f w * ·) (U.draw n (ext w))

/-! ### All numbers are equally likely -/

omit [IsProbabilityMeasure μ] in
lemma R_event (n k : ℕ) : MeasurableSet {ω | R D n ω = k} :=
  (past U.meas).le n _ (U.R_meas n (measurableSet_singleton k))

/-- The two terms of the display. -/
lemma draw_from (n k : ℕ) :
    μ.real {ω | R D n ω = k ∧ D n ω = true} = μ.real {ω | R D n ω = k} * (k / (n + 2)) ∧
    μ.real {ω | R D n ω = k ∧ D n ω = false} =
      μ.real {ω | R D n ω = k} * ((n + 2 - k) / (n + 2)) := by
  have md : MeasurableSet {ω | D n ω = true} := U.meas n (measurableSet_singleton true)
  have mk := U.R_event n k
  have first : μ.real {ω | R D n ω = k ∧ D n ω = true} = μ.real {ω | R D n ω = k} * (k / (n + 2)) := by
    have := U.next n fun w => if red (ext w) n = k then 1 else 0
    simp_rw [← R_past] at this
    have a : (fun ω => (if R D n ω = k then (1 : ℝ) else 0) * if D n ω = true then 1 else 0) =
        ({ω | R D n ω = k} ∩ {ω | D n ω = true}).indicator 1 := by
      ext ω; by_cases h : R D n ω = k <;> simp [Set.indicator, h]
    have b : (fun ω => (if R D n ω = k then (1 : ℝ) else 0) * share D n ω) =
        fun ω => {ω | R D n ω = k}.indicator 1 ω * ((k : ℝ) / (n + 2)) := by
      ext ω; by_cases h : R D n ω = k <;> simp [Set.indicator, h, share]
    rw [a, b, integral_mul_const, integral_indicator_one (mk.inter md),
      integral_indicator_one mk] at this
    exact this
  refine ⟨first, ?_⟩
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {ω | R D n ω = k}) md
  have e : {ω | R D n ω = k} \ {ω | D n ω = true} = {ω | R D n ω = k ∧ D n ω = false} := by
    ext ω; simp
  have e' : {ω | R D n ω = k} ∩ {ω | D n ω = true} = {ω | R D n ω = k ∧ D n ω = true} := rfl
  rw [e, e', first] at split
  rw [← eq_sub_iff_add_eq'] at split
  rw [split]
  field_simp

lemma equal (n : ℕ) : ∀ k, 1 ≤ k → k ≤ n + 1 → μ.real {ω | R D n ω = k} = 1 / (n + 1) := by
  induction n with
  | zero =>
    intro k h1 h2
    have : k = 1 := by omega
    simp [this, R, red]
  | succ n ih =>
    intro k h1 h2
    -- the last draw was red, from `k - 1`, or blue, from `k`
    have e : {ω | R D (n + 1) ω = k} =
        {ω | R D n ω = k - 1 ∧ D n ω = true} ∪ {ω | R D n ω = k ∧ D n ω = false} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, R_succ]
      cases D n ω <;> simp
      omega
    have dis : Disjoint {ω | R D n ω = k - 1 ∧ D n ω = true} {ω | R D n ω = k ∧ D n ω = false} :=
      Set.disjoint_left.mpr fun ω a b => by have := a.2.symm.trans b.2; simp at this
    rw [e, measureReal_union dis ((U.R_event n k).inter (U.meas n (measurableSet_singleton false))),
      (U.draw_from n (k - 1)).1, (U.draw_from n k).2]
    have a : μ.real {ω | R D n ω = k - 1} * (((k - 1 : ℕ) : ℝ) / (n + 2)) =
        1 / (n + 1) * ((k - 1) / (n + 2)) := by
      by_cases h : k = 1
      · simp [h]
      · rw [ih (k - 1) (by omega) (by omega), Nat.cast_sub h1, Nat.cast_one]
    have b : μ.real {ω | R D n ω = k} * (((n : ℝ) + 2 - k) / (n + 2)) =
        1 / (n + 1) * ((n + 2 - k) / (n + 2)) := by
      by_cases h : k = n + 2
      · simp [h]
      · rw [ih k h1 (by omega)]
    rw [a, b]
    push_cast
    field_simp
    ring

/-! ### The share is a fair game -/

lemma fair : Martingale (share D) (past U.meas) μ := by
  have ad (n) : Measurable[past U.meas n] (share D n) :=
    (measurable_from_top (f := fun k : ℕ => (k : ℝ) / (n + 2))).comp (U.R_meas n)
  have int (n) : Integrable (share D n) μ :=
    Integrable.of_bound ((ad n).mono ((past U.meas).le n) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (share_mem n ω).1]; exact (share_mem n ω).2)
  refine martingale_of_setIntegral_eq_succ (fun n => (ad n).stronglyMeasurable) int fun n A hA => ?_
  -- `A` is settled by the first `n` draws
  have le : past U.meas n ≤ MeasurableSpace.comap (past_draws D n) inferInstance := by
    refine iSup₂_le fun i hi => ?_
    rintro _ ⟨V, hV, rfl⟩
    exact ⟨{w | w ⟨i, hi⟩ ∈ V}, (Set.toFinite _).measurableSet, rfl⟩
  obtain ⟨S, _, rfl⟩ := le _ hA
  have mA := (past U.meas).le n _ hA
  classical
  have form (g : Ω → ℝ) : ∫ ω in past_draws D n ⁻¹' S, g ω ∂μ =
      ∫ ω, (if past_draws D n ω ∈ S then 1 else 0) * g ω ∂μ := by
    rw [← integral_indicator mA]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : past_draws D n ω ∈ S <;> simp [Set.indicator, h]
  have bd (g : Ω → ℝ) (hg : Integrable g μ) :
      Integrable (fun ω => (if past_draws D n ω ∈ S then 1 else 0) * g ω) μ := by
    refine (hg.indicator mA).congr (ae_of_all _ fun ω => ?_)
    by_cases h : past_draws D n ω ∈ S <;> simp [Set.indicator, h]
  have ir : Integrable (fun ω => if D n ω = true then (1 : ℝ) else 0) μ :=
    Integrable.of_bound ((measurable_of_finite fun b : Bool => if b = true then (1 : ℝ) else 0).comp
      (U.meas n)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by split_ifs <;> simp)
  have step (ω) : share D (n + 1) ω =
      1 / (n + 3) * ((n + 2) * share D n ω + if D n ω = true then 1 else 0) := by
    rw [share, share, R_succ]
    push_cast
    field_simp
    ring
  have key := U.next n fun w => if w ∈ S then 1 else 0
  rw [form, form]
  have open' (ω) : (if past_draws D n ω ∈ S then 1 else 0) * share D (n + 1) ω =
      1 / (n + 3) * ((n + 2) * ((if past_draws D n ω ∈ S then 1 else 0) * share D n ω) +
        (if past_draws D n ω ∈ S then 1 else 0) * if D n ω = true then 1 else 0) := by
    rw [step]; ring
  simp_rw [open']
  rw [integral_const_mul, integral_add ((bd _ (int n)).const_mul _) (bd _ ir), integral_const_mul,
    key]
  field_simp
  ring

/-! ### The limit -/

/-- The chance that the share after `n` draws is at most `y` tends to `y`. -/
lemma at_most {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Tendsto (fun n => μ.real {ω | share D n ω ≤ y}) atTop (𝓝 y) := by
  have val (n : ℕ) : μ.real {ω | share D n ω ≤ y} =
      (min ⌊y * (n + 2)⌋₊ (n + 1) : ℕ) / ((n : ℝ) + 1) := by
    have e : {ω | share D n ω ≤ y} =
        ⋃ k ∈ Finset.Icc 1 (min ⌊y * (n + 2)⌋₊ (n + 1)), {ω | R D n ω = k} := by
      ext ω
      have r1 : 1 ≤ R D n ω := Nat.le_add_right _ _
      have r2 : R D n ω ≤ n + 1 := red_le _ _
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop, exists_eq_right', share]
      rw [div_le_iff₀ (by positivity), ← Nat.le_floor_iff (by positivity)]
      omega
    rw [e, measureReal_biUnion_finset (fun a _ b _ ab => Set.disjoint_left.mpr
      fun ω (x : _ = _) (y : _ = _) => ab (x.symm.trans y)) fun k _ => U.R_event n k]
    rw [Finset.sum_congr rfl fun k hk => U.equal n k (Finset.mem_Icc.mp hk).1
      ((Finset.mem_Icc.mp hk).2.trans (min_le_right _ _))]
    simp [div_eq_mul_inv]
  have small := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have lo : Tendsto (fun n : ℕ => y + (y - 1) * (1 / ((n : ℝ) + 1))) atTop (𝓝 y) := by
    simpa using (small.const_mul (y - 1)).const_add y
  have hi : Tendsto (fun n : ℕ => y + y * (1 / ((n : ℝ) + 1))) atTop (𝓝 y) := by
    simpa using (small.const_mul y).const_add y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun n => ?_) fun n => ?_
  all_goals
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    change _ ≤ _
    simp only [val]
  · rw [le_div_iff₀ (by positivity)]
    have e : (y + (y - 1) * (1 / ((n : ℝ) + 1))) * (n + 1) = y * (n + 2) - 1 := by
      field_simp
      ring
    rw [e, Nat.cast_min]
    refine le_min ?_ ?_
    · linarith [Nat.lt_floor_add_one (y * ((n : ℝ) + 2))]
    · push_cast; nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have e : (y + y * (1 / ((n : ℝ) + 1))) * (n + 1) = y * (n + 2) := by
      field_simp
      ring
    rw [e]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))

omit U in
/-- If almost surely on `B` finally all events `E n` occur, and their chances tend to `z`, then the
chance of `B` is at most `z`. -/
lemma settled {B : Set Ω} {E : ℕ → Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ B → ∀ᶠ n in atTop, ω ∈ E n) {z : ℝ}
    (hz : Tendsto (fun n => μ.real (E n)) atTop (𝓝 z)) : μ.real B ≤ z := by
  let G (N : ℕ) : Set Ω := {ω | ∀ n ≥ N, ω ∈ E n}
  have mono : Monotone G := fun a b l ω hω n hn => hω n (le_trans l hn)
  have a : μ.real B ≤ μ.real (⋃ N, G N) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h] with ω hω hB
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω hB)
    exact Set.mem_iUnion.mpr ⟨N, hN⟩
  refine a.trans (le_of_tendsto_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop mono)) hz fun N => ?_)
  exact measureReal_mono fun ω hω => hω N le_rfl

lemma limit : ∃ M : Ω → ℝ, Measurable M ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => share D n ω) atTop (𝓝 (M ω))) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → μ.real {ω | M ω ≤ x} = x := by
  obtain ⟨M, hM, _, lim, _⟩ := (NoDebts.no_debts U.fair fun n ω => (share_mem n ω).1).2.1
  refine ⟨M, hM, lim, fun x h0 h1 => ?_⟩
  have above (z : ℝ) (hz : x < z) (z1 : z ≤ 1) : μ.real {ω | M ω ≤ x} ≤ z := by
    refine settled (E := fun n => {ω | share D n ω ≤ z}) (lim.mono fun ω h a => ?_)
      (U.at_most (h0.trans hz.le) z1)
    have a : M ω ≤ x := a
    exact (h.eventually (gt_mem_nhds (a.trans_lt hz))).mono fun n hn => hn.le
  have below (y : ℝ) (y0 : 0 ≤ y) (hy : y < x) : y ≤ μ.real {ω | M ω ≤ x} := by
    have m (n) : MeasurableSet {ω | share D n ω ≤ y} :=
      (past U.meas).le n _ ((U.fair.stronglyMeasurable n).measurable measurableSet_Iic)
    have c : Tendsto (fun n => μ.real {ω | share D n ω ≤ y}ᶜ) atTop (𝓝 (1 - y)) := by
      simp_rw [probReal_compl_eq_one_sub (m _)]
      exact (U.at_most y0 (hy.le.trans h1)).const_sub 1
    have := settled (B := {ω | M ω ≤ x}ᶜ) (lim.mono fun ω h a => ?_) c
    · rw [probReal_compl_eq_one_sub (show MeasurableSet {ω | M ω ≤ x} from hM measurableSet_Iic)] at this
      linarith
    · have a : x < M ω := not_le.mp a
      exact (h.eventually (lt_mem_nhds (hy.trans a))).mono fun n hn => not_le.mpr hn
  refine le_antisymm ?_ ?_
  · rcases h1.lt_or_eq with l | rfl
    · refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
      exact (above _ (lt_min hz l) (min_le_right _ _)).trans (min_le_left _ _)
    · exact measureReal_le_one
  · rcases h0.lt_or_eq with l | rfl
    · refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
      exact (le_max_left _ _).trans (below _ (le_max_right y 0) (max_lt hy l))
    · exact measureReal_nonneg

end Draws

/-! ### There is such an urn -/

/-- The number of red balls, if the ball drawn is red exactly if the number `u n` in `[0,1]` is at
most the share of the red balls. -/
def count (u : ℕ → unitInterval) : ℕ → ℕ
  | 0 => 1
  | n + 1 => count u n + if (u n : ℝ) ≤ count u n / (n + 2) then 1 else 0

/-- Such an urn exists: use independent numbers with the uniform law on `[0,1]`. -/
theorem exists_urn : Draws (fun n (u : ℕ → unitInterval) => decide ((u n : ℝ) ≤ count u n / (n + 2)))
    (Measure.infinitePi fun _ => (volume : Measure unitInterval)) := by
  let ν : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ => volume
  let D (n : ℕ) (u : ℕ → unitInterval) : Bool := decide ((u n : ℝ) ≤ count u n / (n + 2))
  have hm (i : ℕ) : Measurable fun u : ℕ → unitInterval => u i := measurable_pi_apply i
  have hi : iIndepFun (fun (i : ℕ) (u : ℕ → unitInterval) => u i) ν :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have mc (n : ℕ) : Measurable[past hm n] fun u => count u n := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have a := ih.mono ((past hm).mono n.le_succ) le_rfl
      have b := past_measurable hm n.lt_succ_self
      refine a.add (Measurable.ite (measurableSet_le (measurable_subtypeVal.comp b) ?_)
        measurable_const measurable_const)
      exact (measurable_from_top (f := fun k : ℕ => (k : ℝ) / (n + 2))).comp a
  have mD (n : ℕ) : Measurable[past hm (n + 1)] (D n) := by
    have a := (mc n).mono ((past hm).mono n.le_succ) le_rfl
    have b := past_measurable hm n.lt_succ_self
    refine measurable_to_bool ?_
    have e : D n ⁻¹' {true} = {u | (u n : ℝ) ≤ count u n / (n + 2)} := by ext u; simp [D]
    rw [e]
    refine measurableSet_le (measurable_subtypeVal.comp b) ?_
    exact (measurable_from_top (f := fun k : ℕ => (k : ℝ) / (n + 2))).comp a
  have rec' (n : ℕ) (u) : count u n = red (fun i => D i u) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [red_succ, ← ih, count]; simp [D]
  refine ⟨fun n => (mD n).mono ((past hm).le _) le_rfl, fun n w => ?_⟩
  let q : unitInterval := ⟨red w n / (n + 2), by positivity, by
    rw [div_le_one (by positivity)]
    have : (red w n : ℝ) ≤ n + 1 := by exact_mod_cast red_le w n
    linarith⟩
  have e : {u | (∀ i < n, D i u = w i) ∧ D n u = true} =
      {u | ∀ i < n, D i u = w i} ∩ (fun u => u n) ⁻¹' Set.Iic q := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    refine and_congr_right fun h => ?_
    rw [← Subtype.coe_le_coe]
    have d : D n u = true ↔ (u n : ℝ) ≤ count u n / (n + 2) := decide_eq_true_iff
    rw [d, rec', red_congr h]
  have mA : MeasurableSet[past hm n] {u | ∀ i < n, D i u = w i} := by
    have : {u | ∀ i < n, D i u = w i} = ⋂ i ∈ Finset.range n, D i ⁻¹' {w i} := by ext; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun i hi => ?_
    exact ((mD i).mono ((past hm).mono (Finset.mem_range.mp hi)) le_rfl) (measurableSet_singleton _)
  have ind := (Indep_iff _ _ _).mp (indep_draws hm hi (S := Set.Iio n) (T := {n}) (by simp)) _ _ mA
    (draw_measurable (Set.mem_singleton n) (measurableSet_Iic (a := q)))
  have law : ν ((fun u => u n) ⁻¹' Set.Iic q) = ENNReal.ofReal q := by
    rw [← Measure.map_apply (hm n) measurableSet_Iic, Measure.infinitePi_map_eval]
    exact unitInterval.volume_Iic q
  change ν.real {u | (∀ i < n, D i u = w i) ∧ D n u = true} = _ * ν.real {u | ∀ i < n, D i u = w i}
  rw [e, measureReal_def, ind, law, ENNReal.toReal_mul, ENNReal.toReal_ofReal q.2.1, mul_comm]
  rfl

/-- prob.martingales.urn. The three sections, for any draws from the urn: each number of red balls
from `1` to `n + 1` has the chance `1 / (n + 1)`; the share of the red balls is a martingale; and it
almost surely has a limit `M`, with `P(M ≤ x) = x` for `0 ≤ x ≤ 1`. -/
theorem urn [IsProbabilityMeasure μ] (U : Draws D μ) :
    (∀ n k : ℕ, 1 ≤ k → k ≤ n + 1 → μ.real {ω | R D n ω = k} = 1 / (n + 1)) ∧
    Martingale (fun n ω => (R D n ω : ℝ) / (n + 2)) (past U.meas) μ ∧
    ∃ M : Ω → ℝ, Measurable M ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => (R D n ω : ℝ) / (n + 2)) atTop (𝓝 (M ω))) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → μ.real {ω | M ω ≤ x} = x :=
  ⟨U.equal, U.fair, U.limit⟩

end Arche.Lessons.Next.N12Fair.Urn
