import Arche.Lessons.Martingales.SharedDraws
import Arche.Lessons.LimitTheorems.Martingale

open MeasureTheory ProbabilityTheory Filter Finset
open Arche.Lessons.Martingales.SharedDraws
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Martingales.Drift

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℕ → Ω → ℤ} {p : ℝ}

/-- The steps of the walk: independent, `+1` with probability `p > 1/2` and `-1` otherwise. -/
structure Steps (ξ : ℕ → Ω → ℤ) (μ : Measure Ω) (p : ℝ) : Prop where
  meas : ∀ i, Measurable (ξ i)
  indep : iIndepFun ξ μ
  sign : ∀ i ω, ξ i ω = 1 ∨ ξ i ω = -1
  prob : ∀ i, μ.real {ω | ξ i ω = 1} = p
  half : 1 / 2 < p
  lt : p < 1

/-- The position after `n` steps. -/
def S (ξ : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ := ∑ i ∈ range n, ξ i ω

omit mΩ in
lemma S_succ (n : ℕ) (ω : Ω) : S ξ (n + 1) ω = S ξ n ω + ξ n ω := sum_range_succ _ _

namespace Steps
variable (W : Steps ξ μ p)
include W

lemma value (n : ℕ) (g : ℤ → ℝ) :
    Integrable (fun ω => g (ξ n ω)) μ ∧ ∫ ω, g (ξ n ω) ∂μ = p * g 1 + (1 - p) * g (-1) := by
  have m : MeasurableSet {ω | ξ n ω = 1} := W.meas n (measurableSet_singleton 1)
  have e : (fun ω => g (ξ n ω)) =
      fun ω => g (-1) + (g 1 - g (-1)) * {ω | ξ n ω = 1}.indicator 1 ω := by
    funext ω
    rcases W.sign n ω with h | h <;> simp [Set.indicator, h]
  have i : Integrable ({ω | ξ n ω = 1}.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator m
  rw [e]
  refine ⟨(integrable_const _).add (i.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul,
    integral_indicator_one m, W.prob]
  simp
  ring

lemma S_meas (n : ℕ) : Measurable[past W.meas n] (S ξ n) :=
  Finset.measurable_sum _ fun _ hi => past_measurable W.meas (mem_range.mp hi)

lemma S_bound (n : ℕ) (ω : Ω) : |S ξ n ω| ≤ n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ range n, |ξ i ω| = 1 := fun i _ => by rcases W.sign i ω with h | h <;> simp [h]
  rw [sum_congr rfl this]
  simp

lemma pos : 0 < p := by linarith [W.half]
lemma drift : 0 < p - (1 - p) := by linarith [W.half]
lemma ratio : 0 < (1 - p) / p ∧ (1 - p) / p < 1 := by
  have := W.pos
  refine ⟨div_pos (by linarith [W.lt]) this, (div_lt_one this).mpr (by linarith [W.half])⟩

/-- The first martingale: the position without the drift. -/
lemma centred : Martingale (fun n ω => (S ξ n ω : ℝ) - (p - (1 - p)) * n) (past W.meas) μ := by
  refine fair_bets W.meas W.indep ({()} : Finset Unit) (Y := fun _ _ _ => 1)
    (g := fun _ x => (x : ℝ) - (p - (1 - p))) (c := fun _ => 1) (x := 0)
    (fun _ _ => measurable_const) (by simp) (fun _ => measurable_from_top)
    (fun _ n => (W.value n fun x => (x : ℝ) - (p - (1 - p))).1) (fun _ n => ?_) (by simp [S]) ?_
  · rw [(W.value n fun x => (x : ℝ) - (p - (1 - p))).2]
    push_cast
    ring
  · intro n ω
    rw [S_succ]
    push_cast
    simp
    ring

/-- The second martingale: a power of `q/p`. -/
lemma power : Martingale (fun n ω => ((1 - p) / p) ^ S ξ n ω) (past W.meas) μ := by
  obtain ⟨r0, r1⟩ := W.ratio
  have pp := W.pos
  have q0 : 1 - p ≠ 0 := by linarith [W.lt]
  refine fair_bets W.meas W.indep ({()} : Finset Unit) (Y := fun _ n ω => ((1 - p) / p) ^ S ξ n ω)
    (g := fun _ x => ((1 - p) / p) ^ x - 1) (c := fun n => ((1 - p) / p) ^ (-(n : ℤ))) (x := 1)
    (fun _ n => measurable_from_top.comp (W.S_meas n)) (fun _ n ω => ?_)
    (fun _ => measurable_from_top)
    (fun _ n => (W.value n fun x => ((1 - p) / p) ^ x - 1).1) (fun _ n => ?_) (by simp [S]) ?_
  · rw [abs_of_pos (zpow_pos r0 _)]
    exact zpow_le_zpow_right_of_le_one₀ r0 r1.le (abs_le.mp (W.S_bound n ω)).1
  · rw [(W.value n fun x => ((1 - p) / p) ^ x - 1).2]
    simp
    field_simp
    ring
  · intro n ω
    rw [S_succ, zpow_add₀ r0.ne']
    simp
    ring

/-! ### Step 1 -/

omit W in
/-- The first time at which the walk is at `a` or at `-b`. -/
def exit (ξ : ℕ → Ω → ℤ) (a b : ℕ) : Ω → WithTop ℕ := first fun n => {ω | S ξ n ω = a ∨ S ξ n ω = -b}

omit W in
/-- The first time at which the walk is at `a`. -/
def reach (ξ : ℕ → Ω → ℤ) (a : ℕ) : Ω → WithTop ℕ := first fun n => {ω | S ξ n ω = a}

lemma at_meas (n : ℕ) (x : ℤ) : MeasurableSet[past W.meas n] {ω | S ξ n ω = x} :=
  W.S_meas n (measurableSet_singleton x)

lemma exit_stopping (a b : ℕ) : IsStoppingTime (past W.meas) (exit ξ a b) :=
  first_stopping fun n => (W.at_meas n a).union (W.at_meas n (-b))

lemma reach_stopping (a : ℕ) : IsStoppingTime (past W.meas) (reach ξ a) :=
  first_stopping fun n => W.at_meas n a

lemma below {a : ℕ} (ha : 0 < a) {ω : Ω} {n : ℕ} (h : ∀ m ≤ n, S ξ m ω ≠ a) : S ξ n ω < a := by
  induction n with
  | zero => simpa [S] using ha
  | succ n ih =>
    have i := ih fun m hm => h m (hm.trans n.le_succ)
    have := h (n + 1) le_rfl
    rw [S_succ] at *
    rcases W.sign n ω with e | e <;> omega

lemma above {b : ℕ} (hb : 0 < b) {ω : Ω} {n : ℕ} (h : ∀ m ≤ n, S ξ m ω ≠ -b) : -b < S ξ n ω := by
  induction n with
  | zero => simpa [S] using hb
  | succ n ih =>
    have i := ih fun m hm => h m (hm.trans n.le_succ)
    have := h (n + 1) le_rfl
    rw [S_succ] at *
    rcases W.sign n ω with e | e <;> omega

/-- `a + b` steps upwards lead out of the interval, and the mean of the exit time is finite. -/
lemma stepOne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ ω, ENat.toENNReal (exit ξ a b ω) ∂μ < ∞ := by
  refine block_mean W.meas W.indep (W.exit_stopping a b) (L := a + b) (by omega)
    (ρ := p ^ (a + b)) (pow_pos W.pos _) (pow_le_one₀ W.pos.le W.lt.le)
    (fun j => {ω | ∀ i ∈ Finset.Ico (j * (a + b)) ((j + 1) * (a + b)), ξ i ω ∈ ({1} : Set ℤ)})
    (fun j => ?_) (fun j => ?_) ?_
  · have : {ω | ∀ i ∈ Finset.Ico (j * (a + b)) ((j + 1) * (a + b)), ξ i ω ∈ ({1} : Set ℤ)} =
        ⋂ i ∈ Finset.Ico (j * (a + b)) ((j + 1) * (a + b)), ξ i ⁻¹' {1} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun i hi =>
      draw_measurable (S := Set.Ico _ _) (Finset.mem_Ico.mp hi) (measurableSet_singleton 1)
  · rw [all_draws W.indep _ (C := fun _ => {1}) fun _ => measurableSet_singleton 1]
    simp only [Set.mem_singleton_iff, W.prob, prod_const, Nat.card_Ico]
    rw [← Nat.sub_mul, Nat.add_sub_cancel_left, one_mul]
  · intro j ω up late
    have late' := lt_first.mp late
    have lo := W.above hb fun m hm e => late' m hm (Or.inr e)
    have hi := W.below ha fun m hm e => late' m hm (Or.inl e)
    have climb (i : ℕ) (h : i ≤ a + b) : S ξ (j * (a + b) + i) ω = S ξ (j * (a + b)) ω + i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← add_assoc, S_succ, ih (by omega), show ξ (j * (a + b) + i) ω = 1 from
          up _ (Finset.mem_Ico.mpr ⟨by omega, by rw [add_mul, one_mul]; omega⟩)]
        push_cast; ring
    refine first_le.mpr ⟨j * (a + b) + (a - S ξ (j * (a + b)) ω).toNat, ?_, Or.inl ?_⟩
    · rw [add_mul, one_mul]; omega
    · rw [climb _ (by omega)]; omega

/-! ### Step 2 -/

/-- The means of the times cut off at `n` are bounded by `a/(p - q)`. -/
lemma cut_mean {a : ℕ} (ha : 0 < a) (n : ℕ) :
    ∫ ω, (cap n (reach ξ a) ω : ℝ) ∂μ ≤ a / (p - (1 - p)) := by
  have st := LimitTheorems.Martingale.stopped W.centred (N := n) (cap n (reach ξ a))
    (cap_stopping (W.reach_stopping a) n) (cap_le n _)
  have int := cap_integrable (μ := μ) (W.reach_stopping a) n
  have le (ω) : (S ξ (cap n (reach ξ a) ω) ω : ℝ) ≤ a := by
    rcases (cap_le_time n (reach ξ a) ω).lt_or_eq with h | h
    · exact_mod_cast (W.below ha (lt_first.mp h)).le
    · have : S ξ (cap n (reach ξ a) ω) ω = a := (first_mem h.symm).1
      rw [this]; push_cast; rfl
  have z : ∫ ω, ((p - (1 - p)) * (cap n (reach ξ a) ω : ℝ) - a) ∂μ ≤ 0 := by
    rw [← neg_nonneg, ← integral_neg, ← st.2]
    refine integral_mono st.1 ((int.const_mul _).sub (integrable_const _)).neg fun ω => ?_
    have := le ω
    simp [S] at this ⊢
    linarith
  rw [integral_sub (int.const_mul _) (integrable_const _), integral_const_mul] at z
  rw [le_div_iff₀ W.drift]
  simp at z
  linarith

lemma reach_finite {a : ℕ} (ha : 0 < a) :
    ∫⁻ ω, ENat.toENNReal (reach ξ a ω) ∂μ ≤ ENNReal.ofReal (a / (p - (1 - p))) := by
  refine mean_le (W.reach_stopping a) fun n => ?_
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (W.cut_mean ha n))
  rw [ofReal_integral_eq_lintegral_ofReal (cap_integrable (W.reach_stopping a) n)
    (ae_of_all _ fun _ => by positivity)]
  simp

/-- The time: the theorem on stopping, condition (b), for the first martingale. -/
lemma stepTwo {a : ℕ} (ha : 0 < a) :
    ∫⁻ ω, ENat.toENNReal (reach ξ a ω) ∂μ = ENNReal.ofReal (a / (p - (1 - p))) := by
  have fin := (W.reach_finite ha).trans_lt ENNReal.ofReal_lt_top
  have T := W.reach_stopping a
  obtain ⟨int, eq⟩ := mean_toReal T fin
  have ae := time_finite T fin
  obtain ⟨use, _, ui⟩ := Stopping.stopping W.centred T ae
  have fair := (use (ui fin.ne ⟨2, fun n => ae_of_all _ fun ω => ?_⟩)).2
  · have val : ∀ᵐ ω ∂μ, stoppedValue (fun n ω => (S ξ n ω : ℝ) - (p - (1 - p)) * n) (reach ξ a) ω =
        a - (p - (1 - p)) * (((reach ξ a ω).untopD 0 : ℕ) : ℝ) := by
      filter_upwards [ae] with ω h
      obtain ⟨t, e⟩ := WithTop.ne_top_iff_exists.mp h.ne
      have : S ξ t ω = a := (first_mem e.symm).1
      rw [Stopping.value_coe e.symm, ← e, WithTop.untopD_coe, this]
      push_cast; rfl
    rw [integral_congr_ae val, integral_sub (integrable_const _) (int.const_mul _),
      integral_const_mul] at fair
    simp only [integral_const, probReal_univ, one_smul, S, range_zero, sum_empty,
      Nat.cast_zero, Int.cast_zero, mul_zero, sub_zero] at fair
    rw [eq]
    congr 1
    rw [eq_div_iff W.drift.ne']
    linarith
  · rw [S_succ]
    have := W.half; have := W.lt
    push_cast
    rcases W.sign n ω with h | h <;> rw [h, abs_le] <;> constructor <;> push_cast <;> linarith

/-! ### Step 3 -/

omit W in
/-- The walk reaches `-b` before it reaches `a`. -/
def deep (ξ : ℕ → Ω → ℤ) (a b : ℕ) : Set Ω := {ω | ∃ n, S ξ n ω = -b ∧ ∀ m ≤ n, S ξ m ω ≠ a}

omit W in
lemma deep_eq (a b : ℕ) :
    deep ξ a b = ⋃ n, {ω | S ξ n ω = -b} ∩ ⋂ m ∈ Set.Iic n, {ω | S ξ m ω = a}ᶜ := by
  ext ω; simp [deep]

lemma deep_meas (a b : ℕ) : MeasurableSet (deep ξ a b) := by
  rw [deep_eq]
  refine MeasurableSet.iUnion fun n => ((past W.meas).le n _ (W.at_meas n _)).inter ?_
  exact MeasurableSet.biInter (Set.to_countable _) fun m _ =>
    ((past W.meas).le m _ (W.at_meas m _)).compl

/-- The equation `1 = P(S_σ = -b) ρ^{-b} + P(S_σ = a) ρ^a`. -/
lemma equation {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 = μ.real (deep ξ a b) * ((1 - p) / p) ^ (-(b : ℤ)) +
      (1 - μ.real (deep ξ a b)) * ((1 - p) / p) ^ a := by
  obtain ⟨r0, r1⟩ := W.ratio
  have T := W.exit_stopping a b
  have ae := time_finite T (W.stepOne ha hb)
  obtain ⟨use, ui, _⟩ := Stopping.stopping W.power T ae
  -- until the time `σ` the martingale is bounded
  have bdd : ∀ n ω, |stoppedProcess (fun n ω => ((1 - p) / p) ^ S ξ n ω) (exit ξ a b) n ω| ≤
      ((1 - p) / p) ^ (-(b : ℤ)) := by
    intro n ω
    have low (k : ℕ) (hk : WithTop.some k ≤ exit ξ a b ω) : -(b : ℤ) ≤ S ξ k ω := by
      rcases hk.lt_or_eq with h | h
      · exact (W.above hb fun m hm e => lt_first.mp h m hm (Or.inr e)).le
      · rcases (first_mem h.symm).1 with e | e <;> have e : S ξ k ω = _ := e <;> omega
    have e : stoppedProcess (fun n ω => ((1 - p) / p) ^ S ξ n ω) (exit ξ a b) n ω =
        ((1 - p) / p) ^ S ξ (cap n (exit ξ a b) ω) ω := by
      cases c : exit ξ a b ω with
      | top => rw [Stopping.process_top c, cap, c, min_top_right]; rfl
      | coe t => rw [Stopping.process_coe c, cap_eq c]
    rw [e, abs_of_pos (zpow_pos r0 _)]
    exact zpow_le_zpow_right_of_le_one₀ r0 r1.le (low _ (cap_le_time n _ ω))
  have fair := (use (ui ⟨_, fun n => ae_of_all _ (bdd n)⟩)).2
  have val : ∀ᵐ ω ∂μ, stoppedValue (fun n ω => ((1 - p) / p) ^ S ξ n ω) (exit ξ a b) ω =
      ((1 - p) / p) ^ (a : ℤ) + (((1 - p) / p) ^ (-(b : ℤ)) - ((1 - p) / p) ^ (a : ℤ)) *
        (deep ξ a b).indicator 1 ω := by
    filter_upwards [ae] with ω h
    obtain ⟨t, e⟩ := WithTop.ne_top_iff_exists.mp h.ne
    rw [Stopping.value_coe e.symm]
    obtain ⟨now, before⟩ := first_mem e.symm
    have now : S ξ t ω = a ∨ S ξ t ω = -b := now
    by_cases hd : ω ∈ deep ξ a b
    · have : S ξ t ω = -b := by
        refine now.resolve_left fun c => ?_
        obtain ⟨n, h1, h2⟩ := hd
        exact before n (not_le.mp fun d => h2 t d c) (Or.inr h1)
      simp [hd, this]
    · have : S ξ t ω = a := by
        refine now.resolve_right fun c => hd ⟨t, c, fun m hm d => ?_⟩
        rcases hm.lt_or_eq with l | rfl
        · exact before m l (Or.inl d)
        · omega
      simp [hd, this]
  have i : Integrable ((deep ξ a b).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const 1).indicator (W.deep_meas a b)
  rw [integral_congr_ae val, integral_add (integrable_const _) (i.const_mul _),
    integral_const_mul, integral_indicator_one (W.deep_meas a b)] at fair
  simp only [integral_const, probReal_univ, one_smul, S, range_zero, sum_empty, zpow_zero,
    zpow_natCast] at fair
  linarith

/-- The depth: `a` tends to infinity. -/
lemma stepThree {b : ℕ} (hb : 0 < b) :
    μ.real {ω | ∃ n, S ξ n ω = -b} = ((1 - p) / p) ^ b := by
  obtain ⟨r0, r1⟩ := W.ratio
  have mono : Monotone fun a => deep ξ (a + 1) b := by
    rintro a a' h ω ⟨n, h1, h2⟩
    refine ⟨n, h1, fun m hm c => ?_⟩
    -- below `a + 1` up to the time `n`, so also below `a' + 1`
    have := W.below (Nat.succ_pos a) fun j hj => h2 j (hj.trans hm)
    push_cast at this c
    omega
  have union : ⋃ a, deep ξ (a + 1) b = {ω | ∃ n, S ξ n ω = -b} := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨_, n, h, _⟩; exact ⟨n, h⟩
    · rintro ⟨n, h⟩
      refine ⟨n, n, h, fun m hm c => ?_⟩
      have := (abs_le.mp (W.S_bound m ω)).2
      push_cast at c
      omega
  have lim : Tendsto (fun a => μ.real (deep ξ (a + 1) b)) atTop
      (𝓝 (μ.real {ω | ∃ n, S ξ n ω = -b})) := by
    rw [← union]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)
  have small : Tendsto (fun a => ((1 - p) / p) ^ (a + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1)
  have rhs := (lim.mul_const (((1 - p) / p) ^ (-(b : ℤ)))).add ((lim.const_sub 1).mul small)
  have one := tendsto_nhds_unique (tendsto_const_nhds.congr fun a => W.equation (Nat.succ_pos a) hb) rhs
  rw [mul_zero, add_zero, zpow_neg, zpow_natCast] at one
  field_simp at one
  linarith

end Steps

/-- x.prob.martingales.drift.solution. A walk with independent steps, `+1` with probability
`p > 1/2` and `-1` with probability `q = 1 - p > 0`: (a) the mean of the time at which it reaches
`a` is `a/(p - q)`; (b) it ever reaches `-b` with probability `(q/p)^b`. -/
theorem drift (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    (hs : ∀ i ω, ξ i ω = 1 ∨ ξ i ω = -1) (hp : ∀ i, μ.real {ω | ξ i ω = 1} = p)
    (h : 1 / 2 < p) (h1 : p < 1) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫⁻ ω, ENat.toENNReal (first (fun n => {ω | S ξ n ω = a}) ω) ∂μ =
      ENNReal.ofReal (a / (p - (1 - p))) ∧
    μ.real {ω | ∃ n, S ξ n ω = -b} = ((1 - p) / p) ^ b :=
  have W : Steps ξ μ p := ⟨hm, hi, hs, hp, h, h1⟩
  ⟨W.stepTwo ha, W.stepThree hb⟩

end Arche.Lessons.Martingales.Drift
