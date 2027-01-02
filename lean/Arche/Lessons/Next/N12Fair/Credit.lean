import Arche.Lessons.Martingales.SharedDraws
import Arche.Lessons.LimitTheorems.Martingale
import Arche.Lessons.Next.N12Walks.Shared
import Arche.Lessons.FiniteChance.Ruin

/-!
# What a credit can buy

Parts (a) and (b) are about any martingale with `M 0 = 0` and `M n ≥ -c` almost surely. Part (c) is
about a player who bets on heads in independent fair tosses `X 0, X 1, …` of a coin.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.Credit
open MeasureTheory ProbabilityTheory Filter
open Arche.Lessons.Martingales Arche.Lessons.Martingales.SharedDraws
open Arche.Lessons.Next.N12Averages.Lead (FairTosses tail)
open Arche.Lessons.Next.N12Walks.Shared (pos pos_zero pos_succ word)
open Arche.Lessons.FiniteChance.Ruin (Game)
open scoped ENNReal Topology

section fortune
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {c g : ℝ}

/-- The credit is laid on the table: the stopped fortune `c + M_{min(n,τ)}` is never negative and
has the mean `c`. -/
lemma table (h : Martingale M F μ) (zero : ∀ᵐ ω ∂μ, M 0 ω = 0) (debt : ∀ᵐ ω ∂μ, ∀ n, -c ≤ M n ω)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime F τ) (n : ℕ) :
    (∀ᵐ ω ∂μ, 0 ≤ c + stoppedProcess M τ n ω) ∧
      Integrable (fun ω => c + stoppedProcess M τ n ω) μ ∧
      ∫ ω, (c + stoppedProcess M τ n ω) ∂μ = c := by
  have hs := Stopping.stopped h hτ
  refine ⟨debt.mono fun ω hω => ?_, (integrable_const c).add (hs.integrable n), ?_⟩
  · cases e : τ ω with
    | top => rw [Stopping.process_top e]; linarith [hω n]
    | coe t => rw [Stopping.process_coe e]; linarith [hω (min n t)]
  · rw [integral_add (integrable_const c) (hs.integrable n)]
    have := hs.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, Stopping.process_zero, integral_congr_ae zero] at this
    rw [← this]
    simp

/-- Step 1. Part (a). -/
lemma goal (h : Martingale M F μ) (zero : ∀ᵐ ω ∂μ, M 0 ω = 0) (hc : 0 ≤ c) (hg : 0 < g)
    (debt : ∀ᵐ ω ∂μ, ∀ n, -c ≤ M n ω) : μ.real {ω | ∃ n, g ≤ M n ω} ≤ c / (c + g) := by
  let τ : Ω → WithTop ℕ := first fun n => {ω | g ≤ M n ω}
  have hτ : IsStoppingTime F τ :=
    first_stopping fun n => (h.stronglyMeasurable n).measurable measurableSet_Ici
  have by_time (n : ℕ) : μ.real {ω | τ ω ≤ WithTop.some n} ≤ c / (c + g) := by
    obtain ⟨pos, int, mean⟩ := table h zero debt hτ n
    rw [le_div_iff₀ (by linarith), mul_comm]
    refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg pos int (c + g)).trans_eq mean)
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) (by linarith)
    have le : τ ω ≤ WithTop.some n := hω
    obtain ⟨t, e⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top le)
    rw [← e, WithTop.coe_le_coe] at le
    have := (first_mem e.symm).1
    change c + g ≤ c + stoppedProcess M τ n ω
    rw [Stopping.process_coe e.symm, min_eq_right le]
    exact add_le_add_right this c
  have e : {ω | ∃ n, g ≤ M n ω} = ⋃ n, {ω | τ ω ≤ WithTop.some n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, first_le.mpr ⟨n, le_rfl, hn⟩⟩, fun ⟨n, hn⟩ =>
      let ⟨m, _, hm⟩ := first_le.mp hn; ⟨m, hm⟩⟩
  rw [e]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop fun n m l ω hω => le_trans hω (WithTop.coe_le_coe.mpr l))) by_time

/-- Step 2. Part (b). -/
lemma any_time (h : Martingale M F μ) (zero : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (debt : ∀ᵐ ω ∂μ, ∀ n, -c ≤ M n ω) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime F τ)
    (fin : ∀ᵐ ω ∂μ, τ ω < ⊤) :
    Integrable (stoppedValue M τ) μ ∧ ∫ ω, stoppedValue M τ ω ∂μ ≤ 0 := by
  have t (n) := table h zero debt hτ n
  have lim : ∀ᵐ ω ∂μ, Tendsto (fun n => c + stoppedProcess M τ n ω) atTop
      (𝓝 (c + stoppedValue M τ ω)) := by
    filter_upwards [fin] with ω hω
    obtain ⟨k, e⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Stopping.process_coe e.symm, Stopping.value_coe e.symm, min_eq_right hn]
  obtain ⟨int, le⟩ := LimitTheorems.Martingale.fatou (fun n => (t n).2.1) lim (c := c) fun n => by
    rw [integral_congr_ae ((t n).1.mono fun ω hω => abs_of_nonneg hω), (t n).2.2]
  have i : Integrable (stoppedValue M τ) μ :=
    (int.sub (integrable_const c)).congr (ae_of_all _ fun ω => add_sub_cancel_left _ _)
  refine ⟨i, ?_⟩
  have := (integral_mono int int.abs fun ω => le_abs_self _).trans le
  rw [integral_add (integrable_const c) i] at this
  simpa using this

end fortune

section coin
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}

/-! ### Step 3, single coins -/

/-- The time at which the player with single stakes stops: the gain is `g` or the loss is `c`. -/
def stop (X : ℕ → Ω → Bool) (c g : ℕ) : Ω → WithTop ℕ :=
  first fun n => {ω | pos (fun i => X i ω) n = g ∨ pos (fun i => X i ω) n = -c}

/-- The coins of the player who has `x` coins at the beginning and stops at `0` or `N`. -/
def coins (X : ℕ → Ω → Bool) (N x : ℕ) : ℕ → Ω → ℕ
  | 0 => fun _ => x
  | t + 1 => fun ω => if 0 < coins X N x t ω ∧ coins X N x t ω < N then
      (if X t ω then coins X N x t ω + 1 else coins X N x t ω - 1) else coins X N x t ω

omit mΩ in
lemma coins_succ (N x t : ℕ) (ω : Ω) : coins X N x (t + 1) ω =
    if 0 < coins X N x t ω ∧ coins X N x t ω < N then
      (if X t ω then coins X N x t ω + 1 else coins X N x t ω - 1) else coins X N x t ω := rfl

omit mΩ in
lemma coins_le {N x : ℕ} (hx : x ≤ N) (t : ℕ) (ω : Ω) : coins X N x t ω ≤ N := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [coins_succ]; split_ifs <;> omega

omit mΩ in
/-- This player has `c` coins more than the gain, as long as the game goes on and after it. -/
lemma coins_gain (c g t : ℕ) (ω : Ω) :
    ((coins X (c + g) c t ω : ℕ) : ℤ) = c + pos (fun i => X i ω) (cap t (stop X c g) ω) ∧
      ((0 < coins X (c + g) c t ω ∧ coins X (c + g) c t ω < c + g) ↔
        WithTop.some t < stop X c g ω) := by
  have key (t) (e : ((coins X (c + g) c t ω : ℕ) : ℤ) =
      c + pos (fun i => X i ω) (cap t (stop X c g) ω)) :
      (0 < coins X (c + g) c t ω ∧ coins X (c + g) c t ω < c + g) ↔
        WithTop.some t < stop X c g ω := by
    have le := coins_le (X := X) (Nat.le_add_right c g) t ω
    constructor
    · intro inside
      by_contra out
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top (not_lt.mp out))
      have l := not_lt.mp out
      rw [← hk, WithTop.coe_le_coe] at l
      rw [cap_eq hk.symm, min_eq_right l] at e
      rcases (first_mem hk.symm).1 with a | a <;> rw [a] at e <;> omega
    · intro lt
      have cp : cap t (stop X c g) ω = t := by
        have := cap_coe t (stop X c g) ω
        rw [min_eq_left lt.le] at this
        exact WithTop.coe_injective this
      have no := lt_first.mp lt t le_rfl
      simp only [Set.mem_ofPred_eq, not_or] at no
      rw [cp] at e
      omega
  have eq : ((coins X (c + g) c t ω : ℕ) : ℤ) =
      c + pos (fun i => X i ω) (cap t (stop X c g) ω) := by
    induction t with
    | zero =>
      have : cap 0 (stop X c g) ω = 0 := Nat.le_zero.mp (cap_le _ _ _)
      simp [coins, this]
    | succ t ih =>
      have k := key t ih
      rw [coins_succ]
      by_cases lt : WithTop.some t < stop X c g ω
      · rw [ite_eq_left (k.mpr lt)]
        have inside := k.mpr lt
        have c1 : cap t (stop X c g) ω = t := by
          have := cap_coe t (stop X c g) ω
          rw [min_eq_left lt.le] at this
          exact WithTop.coe_injective this
        have c2 : cap (t + 1) (stop X c g) ω = t + 1 := by
          cases h : stop X c g ω with
          | top => exact WithTop.coe_injective (by rw [cap_coe, h, min_top_right])
          | coe s =>
            rw [h, WithTop.coe_lt_coe] at lt
            rw [cap_eq h, min_eq_left lt]
        rw [c1] at ih
        rw [c2, pos_succ]
        cases hX : X t ω <;> simp <;> omega
      · rw [ite_eq_right (mt k.mp lt), ih]
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top WithTop.coe_ne_top (not_lt.mp lt))
        rw [← hs, WithTop.coe_lt_coe, not_lt] at lt
        rw [cap_eq hs.symm, cap_eq hs.symm, min_eq_right lt, min_eq_right (by omega)]
  exact ⟨eq, key t eq⟩

lemma coins_past (h : FairTosses μ X) (N x t : ℕ) :
    Measurable[past h.meas t] (coins X N x t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have a := ih.mono ((past h.meas).mono t.le_succ) le_rfl
    have b := past_measurable h.meas t.lt_succ_self
    exact Measurable.ite (a (Set.to_countable {y | 0 < y ∧ y < N}).measurableSet)
      (Measurable.ite (b (measurableSet_singleton true))
        ((measurable_from_top (f := fun y : ℕ => y + 1)).comp a)
        ((measurable_from_top (f := fun y : ℕ => y - 1)).comp a)) a

variable [IsProbabilityMeasure μ]

/-- The game of `prob.finite.ruin` for a fair coin. -/
def ruin (N : ℕ) (hN : 0 < N) : Game := ⟨N, 1 / 2, hN, by norm_num, by norm_num⟩

/-- The recursion in the certificate of `prob.finite.ruin` gives the means for these tosses. -/
lemma coins_mean (h : FairTosses μ X) {N x : ℕ} (hN : 0 < N) (hx : x ≤ N) (t : ℕ) (f : ℕ → ℝ) :
    ∫ ω, f (coins X N x t ω) ∂μ = (ruin N hN).E f t x := by
  induction t generalizing f with
  | zero => simp [coins, Game.E]
  | succ t ih =>
    have semi := (ruin N hN).semigroup f 1 t x
    rw [add_comm t 1, semi, ← ih, add_comm 1 t]
    let up (y : ℕ) : ℝ := f (if 0 < y ∧ y < N then y + 1 else y)
    let dn (y : ℕ) : ℝ := f (if 0 < y ∧ y < N then y - 1 else y)
    have mc : Measurable (coins X N x t) := (coins_past h N x t).mono ((past h.meas).le t) le_rfl
    have ind : IndepFun (coins X N x t) (X t) μ := by
      refine (IndepFun_iff_Indep _ _ _).mpr ?_
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (indep_draws h.meas h.indep
        (S := Set.Iio t) (T := {t}) (by simp)) ?_) (coins_past h N x t).comap_le
      exact (draw_measurable (Set.mem_singleton t)).comap_le
    have bd (u : ℕ → ℝ) : Integrable (fun ω => u (coins X N x t ω)) μ := by
      obtain ⟨C, hC⟩ := ((Finset.range (N + 1)).image fun y => |u y|).bddAbove
      refine Integrable.of_bound (measurable_from_top.comp mc).aestronglyMeasurable C
        (ae_of_all _ fun ω => hC ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (coins_le hx t ω))))
    have toss (b : Bool) : ∫ ω, (if X t ω = b then (1 : ℝ) else 0) ∂μ = 1 / 2 := by
      have e : (fun ω => if X t ω = b then (1 : ℝ) else 0) = {ω | X t ω = b}.indicator 1 := by
        ext ω; simp [Set.indicator]
      have m : MeasurableSet {ω | X t ω = b} := h.meas t (measurableSet_singleton b)
      rw [e, integral_indicator_one m]
      cases b
      · exact tail t h
      · exact h.heads t
    have one (u : ℕ → ℝ) (b : Bool) :
        Integrable (fun ω => u (coins X N x t ω) * if X t ω = b then (1 : ℝ) else 0) μ ∧
        ∫ ω, u (coins X N x t ω) * (if X t ω = b then (1 : ℝ) else 0) ∂μ =
          1 / 2 * ∫ ω, u (coins X N x t ω) ∂μ := by
      have mb : Measurable fun y : Bool => if y = b then (1 : ℝ) else 0 := measurable_of_finite _
      have ie : Integrable (fun ω => if X t ω = b then (1 : ℝ) else 0) μ :=
        Integrable.of_bound (mb.comp (h.meas t)).aestronglyMeasurable 1
          (ae_of_all _ fun ω => by split_ifs <;> simp)
      have i2 : IndepFun (fun ω => u (coins X N x t ω)) (fun ω => if X t ω = b then (1 : ℝ) else 0) μ :=
        ind.comp (φ := u) (ψ := fun y => if y = b then (1 : ℝ) else 0) measurable_from_top mb
      refine ⟨i2.integrable_mul (bd u) ie, ?_⟩
      have := i2.integral_fun_mul_eq_mul_integral (bd u).aestronglyMeasurable
        ie.aestronglyMeasurable
      rw [this, toss, mul_comm]
    have split (ω) : f (coins X N x (t + 1) ω) =
        up (coins X N x t ω) * (if X t ω = true then 1 else 0) +
          dn (coins X N x t ω) * (if X t ω = false then 1 else 0) := by
      rw [coins_succ]
      cases X t ω <;> simp only [up, dn, ite_true, ite_false, Bool.false_eq_true, mul_one, mul_zero,
        zero_add, add_zero, reduceCtorEq]
    have join (y : ℕ) : (ruin N hN).E f 1 y = 1 / 2 * up y + 1 / 2 * dn y := by
      change (if 0 < y ∧ y < N then 1 / 2 * f (y + 1) + (1 - 1 / 2) * f (y - 1) else f y) = _
      simp only [up, dn]
      split_ifs <;> ring
    simp_rw [split, join]
    rw [integral_add (one up true).1 (one dn false).1, (one up true).2, (one dn false).2,
      integral_add ((bd up).const_mul _) ((bd dn).const_mul _), integral_const_mul,
      integral_const_mul]

/-- The chance of an event about the coins at the time `t`. -/
lemma coins_chance (h : FairTosses μ X) {N x : ℕ} (hN : 0 < N) (hx : x ≤ N) (t : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    μ.real {ω | P (coins X N x t ω)} = (ruin N hN).E (fun y => if P y then 1 else 0) t x := by
  have mc : Measurable (coins X N x t) := (coins_past h N x t).mono ((past h.meas).le t) le_rfl
  have m : MeasurableSet {ω | P (coins X N x t ω)} := mc (Set.to_countable {y | P y}).measurableSet
  rw [← coins_mean h hN hx, ← integral_indicator_one m]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp [Set.indicator])

/-- Step 3 for single coins: `prob.finite.ruin` (b) for a player who has `c` coins and wants
`c + g`. -/
lemma single (h : FairTosses μ X) {c g : ℕ} (hc : 1 ≤ c) :
    μ.real {ω | ∃ n, stop X c g ω = WithTop.some n ∧ pos (fun i => X i ω) n = g} = c / (c + g) ∧
      ∫⁻ ω, ENat.toENNReal (stop X c g ω) ∂μ = c * g := by
  have hN : 0 < c + g := by omega
  have hx : c ≤ c + g := Nat.le_add_right c g
  let G := ruin (c + g) hN
  obtain ⟨_, sum, lim, half, _⟩ := G.fairGame c hx
  obtain ⟨win, mean⟩ := half rfl
  constructor
  · have hit (t) : μ.real {ω | coins X (c + g) c t ω = c + g} = G.hit c t :=
      coins_chance h hN hx t fun y => y = c + g
    have e : {ω | ∃ n, stop X c g ω = WithTop.some n ∧ pos (fun i => X i ω) n = g} =
        ⋃ t, {ω | coins X (c + g) c t ω = c + g} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn, a⟩
        have := (coins_gain (X := X) c g n ω).1
        rw [cap_eq hn, min_self, a] at this
        exact ⟨n, by exact_mod_cast this⟩
      · rintro ⟨t, ht⟩
        obtain ⟨a, b⟩ := coins_gain (X := X) c g t ω
        have no : ¬ WithTop.some t < stop X c g ω := fun l => by have := b.mpr l; omega
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top WithTop.coe_ne_top (not_lt.mp no))
        rw [← hs, WithTop.coe_lt_coe, not_lt] at no
        rw [cap_eq hs.symm, min_eq_right no, ht] at a
        exact ⟨s, hs.symm, by push_cast at a; linarith⟩
    have mono : Monotone fun t => {ω | coins X (c + g) c t ω = c + g} := by
      refine monotone_nat_of_le_succ fun t ω (hω : _ = _) => ?_
      have hω : coins X (c + g) c t ω = c + g := hω
      change coins X (c + g) c (t + 1) ω = c + g
      rw [coins_succ, ite_eq_right (by omega), hω]
    rw [e]
    have a := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop
      (μ := μ) mono)
    have r := tendsto_nhds_unique a (lim.congr fun t => (hit t).symm)
    refine Eq.trans r (win.trans ?_)
    simp [G, ruin]
  · have late (t : ℕ) : {ω | WithTop.some t < stop X c g ω} =
        {ω | 0 < coins X (c + g) c t ω ∧ coins X (c + g) c t ω < c + g} := by
      ext ω; exact (coins_gain (X := X) c g t ω).2.symm
    have last (t : ℕ) : μ.real {ω | WithTop.some t < stop X c g ω} = G.tail c t := by
      rw [late]
      exact coins_chance h hN hx t fun y => 0 < y ∧ y < c + g
    rw [mean_eq_tsum fun t => ?_]
    · have each (t : ℕ) : μ {ω | WithTop.some t < stop X c g ω} = ENNReal.ofReal (G.tail c t) := by
        rw [← last, ofReal_measureReal]
      rw [tsum_congr each]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => (G.bounds c t).1) sum.summable, sum.tsum_eq, mean]
      have : (c : ℝ) * ((G.N : ℕ) - (c : ℝ)) = (c * g : ℕ) := by simp [G, ruin]
      rw [this, ENNReal.ofReal_natCast, Nat.cast_mul]
    · rw [late]
      exact (coins_past h (c + g) c t).mono ((past h.meas).le t) le_rfl
        (Set.to_countable {y | 0 < y ∧ y < c + g}).measurableSet

/-! ### Step 3, doubled stakes -/

/-- The stake in the toss `i`, counted from `0`: `2 ^ i` if `i < k` and there was no head before. -/
def stake (X : ℕ → Ω → Bool) (k i : ℕ) (ω : Ω) : ℤ :=
  if i < k ∧ ∀ j < i, X j ω = false then 2 ^ i else 0

/-- The gain after `n` tosses. -/
def gain (X : ℕ → Ω → Bool) (k n : ℕ) (ω : Ω) : ℤ :=
  ∑ i ∈ Finset.range n, stake X k i ω * if X i ω then 1 else -1

/-- The number of tosses in which something is staked. -/
def tosses (X : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range k).filter fun i => stake X k i ω ≠ 0).card

omit mΩ [IsProbabilityMeasure μ] in
lemma gain_succ (k n : ℕ) (ω : Ω) :
    gain X k (n + 1) ω = gain X k n ω + stake X k n ω * if X n ω then 1 else -1 :=
  Finset.sum_range_succ _ _

omit mΩ in
/-- As long as all tosses are lost, the loss is `1 + 2 + ⋯`. -/
lemma lost {k n : ℕ} {ω : Ω} (hn : n ≤ k) (h : ∀ j < n, X j ω = false) :
    gain X k n ω = 1 - 2 ^ n := by
  induction n with
  | zero => simp [gain]
  | succ n ih =>
    rw [gain_succ, ih (by omega) fun j hj => h j (by omega), stake,
      ite_eq_left ⟨hn, fun j hj => h j (by omega)⟩, h n n.lt_succ_self, pow_succ]
    simp
    ring

omit mΩ in
/-- If the first win comes at the toss `j`, the gain is `1` from then on. -/
lemma won {k j : ℕ} {ω : Ω} (hj : j < k) (h : ∀ i < j, X i ω = false) (hX : X j ω = true) (n : ℕ)
    (hn : j < n) : gain X k n ω = 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.succ_eq_add_one, gain_succ, lost hj.le h, stake, ite_eq_left ⟨hj, h⟩, hX]
    simp
  | succ n hn ih =>
    have : stake X k n ω = 0 := ite_eq_right fun a => by
      have := a.2 j hn
      rw [hX] at this
      exact absurd this (by simp)
    rw [gain_succ, ih, this, zero_mul, add_zero]

omit mΩ in
/-- After `k` lost tosses nothing is staked any more. -/
lemma idle {k n : ℕ} {ω : Ω} (h : ∀ j < k, X j ω = false) (hn : k ≤ n) :
    gain X k n ω = 1 - 2 ^ k := by
  induction n, hn using Nat.le_induction with
  | base => exact lost le_rfl h
  | succ n hn ih =>
    rw [gain_succ, ih, stake, ite_eq_right fun a => by omega, zero_mul, add_zero]

omit mΩ in
/-- The gain is `1` at some time exactly if one of the first `k` tosses is won, and the debts never
exceed `2 ^ k - 1`. -/
lemma double_gain (k : ℕ) (ω : Ω) :
    ((∃ n, gain X k n ω = 1) ↔ ¬ ∀ j < k, X j ω = false) ∧ ∀ n, 1 - 2 ^ k ≤ gain X k n ω := by
  classical
  by_cases h : ∀ j < k, X j ω = false
  · have val (n) : gain X k n ω = 1 - 2 ^ min n k := by
      rcases le_total n k with l | l
      · rw [min_eq_left l, lost l fun j hj => h j (by omega)]
      · rw [min_eq_right l, idle h l]
    refine ⟨iff_of_false ?_ (not_not.mpr h), fun n => ?_⟩
    · rintro ⟨n, hn⟩
      rw [val] at hn
      have : (0 : ℤ) < 2 ^ min n k := by positivity
      omega
    · rw [val]
      have : (2 : ℤ) ^ min n k ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
      omega
  · have ex : ∃ j, j < k ∧ X j ω = true := by push Not at h; simpa using h
    obtain ⟨l, w⟩ := Nat.find_spec ex
    have b (i) (hi : i < Nat.find ex) : X i ω = false := by
      have := Nat.find_min ex hi
      rw [not_and] at this
      simpa using this (hi.trans l)
    refine ⟨iff_of_true ⟨_, won l b w _ (Nat.lt_succ_self _)⟩ h, fun n => ?_⟩
    have p : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rcases lt_or_ge (Nat.find ex) n with a | a
    · rw [won l b w n a]; omega
    · rw [lost (by omega) fun j hj => b j (by omega)]
      have : (2 : ℤ) ^ n ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      omega

/-- The first `m` tosses are all lost with the chance `2 ^ (-m)`. -/
lemma all_lost (h : FairTosses μ X) (m : ℕ) :
    MeasurableSet {ω | ∀ j < m, X j ω = false} ∧
      μ.real {ω | ∀ j < m, X j ω = false} = 1 / 2 ^ m := by
  have e : {ω | ∀ j < m, X j ω = false} = (fun ω (i : Fin m) => X i ω) ⁻¹' {fun _ => false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact ⟨fun a i => a i i.2, fun a j hj => a ⟨j, hj⟩⟩
  rw [e]
  exact ⟨N12Walks.Shared.begin_meas h m (measurableSet_singleton _), word h _⟩

/-- Step 3 for doubled stakes. -/
lemma doubled (h : FairTosses μ X) (k : ℕ) :
    μ.real {ω | ∃ n, gain X k n ω = 1} = (2 ^ k - 1) / (2 ^ k - 1 + 1) ∧
      ∫ ω, (tosses X k ω : ℝ) ∂μ = 2 - 2 / 2 ^ k := by
  constructor
  · obtain ⟨m, p⟩ := all_lost h k
    have e : {ω | ∃ n, gain X k n ω = 1} = {ω | ∀ j < k, X j ω = false}ᶜ := by
      ext ω; exact (double_gain k ω).1
    rw [e, probReal_compl_eq_one_sub m, p]
    field_simp
    ring
  · have int (i) : Integrable ({ω | ∀ j < i, X j ω = false}.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (all_lost h i).1
    have e (ω) : (tosses X k ω : ℝ) =
        ∑ i ∈ Finset.range k, {ω | ∀ j < i, X j ω = false}.indicator (1 : Ω → ℝ) ω := by
      rw [tosses, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      simp [stake, Set.indicator, this]
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => int i]
    simp_rw [integral_indicator_one (all_lost h _).1, (all_lost h _).2]
    clear e
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring

end coin

/-- prob.martingales.credit.proof. (a), (b): a martingale with `M 0 = 0` and `M n ≥ -c` almost
surely. (c): independent fair tosses. With single stakes the player stops when the gain is `g` or
the loss is `c`; with the stakes `1, 2, …, 2 ^ (k - 1)` until the first win the debts never exceed
`2 ^ k - 1`. -/
theorem credit {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {c : ℝ} (h : Martingale M F μ)
    (zero : ∀ᵐ ω ∂μ, M 0 ω = 0) (hc : 0 ≤ c) (debt : ∀ᵐ ω ∂μ, ∀ n, -c ≤ M n ω)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ℕ → Ω' → Bool} (toss : FairTosses ν X) :
    (∀ g : ℝ, 0 < g → μ.real {ω | ∃ n, g ≤ M n ω} ≤ c / (c + g)) ∧
    (∀ τ : Ω → WithTop ℕ, IsStoppingTime F τ → (∀ᵐ ω ∂μ, τ ω < ⊤) →
      Integrable (stoppedValue M τ) μ ∧ ∫ ω, stoppedValue M τ ω ∂μ ≤ 0) ∧
    (∀ c g : ℕ, 1 ≤ c → 1 ≤ g →
      ν.real {ω | ∃ n, stop X c g ω = WithTop.some n ∧ pos (fun i => X i ω) n = g} = c / (c + g) ∧
      ∫⁻ ω, ENat.toENNReal (stop X c g ω) ∂ν = c * g) ∧
    (∀ k : ℕ, 1 ≤ k → (∀ ω n, -(2 ^ k - 1) ≤ gain X k n ω) ∧
      ν.real {ω | ∃ n, gain X k n ω = 1} = (2 ^ k - 1) / (2 ^ k - 1 + 1) ∧
      ∫ ω, (tosses X k ω : ℝ) ∂ν = 2 - (2 : ℝ) ^ (1 - k : ℤ)) := by
  refine ⟨fun g hg => goal h zero hc hg debt, fun τ hτ fin => any_time h zero debt hτ fin,
    fun c g hc _ => single toss hc, fun k _ => ⟨fun ω n => ?_, (doubled toss k).1, ?_⟩⟩
  · rw [neg_sub]; exact (double_gain k ω).2 n
  · rw [(doubled toss k).2, zpow_sub₀ two_ne_zero]
    simp

end Arche.Lessons.Next.N12Fair.Credit
