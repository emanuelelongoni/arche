import Arche.Lessons.Martingales.SharedDraws

/-!
# A fair game without debts settles

The times of the rises are first times: `low k` is the first time after `high (k - 1)` with a value
at most `a`, and `high k` is the first later time with a value at least `b`. They are counted from
`k = 0`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.NoDebts
open MeasureTheory ProbabilityTheory Filter
open Arche.Lessons.Martingales Arche.Lessons.Martingales.SharedDraws
open scoped ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {a b : ℝ}

/-- The sequence `x` goes at least `k` times, one after the other, from a value at most `a` to a
later value at least `b`: at the times `p i < q i`, with `q i < p (i + 1)`. -/
def Rises (a b : ℝ) (k : ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ p q : ℕ → ℕ, (∀ i < k, p i < q i ∧ x (p i) ≤ a ∧ b ≤ x (q i)) ∧
    ∀ i, i + 1 < k → q i < p (i + 1)

/-! ### Step 1 -/

/-- Step 1. If `A` is known at the time `s` and `X s ≤ a` on `A`, then the chance that `A` happens
and a value at least `b` comes from the time `s` on is at most `a / b` times the chance of `A`. -/
lemma one_rise (h : Martingale X F μ) (h0 : ∀ n ω, 0 ≤ X n ω) (hb : 0 < b) (s : ℕ) {A : Set Ω}
    (hA : MeasurableSet[F s] A) (low : ∀ ω ∈ A, X s ω ≤ a) :
    μ.real {ω | ω ∈ A ∧ ∃ n ≥ s, b ≤ X n ω} ≤ a / b * μ.real A := by
  let B (n : ℕ) : Set Ω := {ω | s ≤ n ∧ b ≤ X n ω}
  have hB (n) : MeasurableSet[F n] (B n) := by
    exact (@MeasurableSet.const _ (F n) (s ≤ n)).inter
      ((h.stronglyMeasurable n).measurable measurableSet_Ici)
  let ρ : Ω → WithTop ℕ := first B
  have hs := Stopping.stopped h (first_stopping hB : IsStoppingTime F ρ)
  -- the game stopped at `ρ` starts at the time `s` with `X s`, and it is never negative
  have start (ω) : stoppedProcess X ρ s ω = X s ω := by
    cases e : ρ ω with
    | top => exact Stopping.process_top e s
    | coe t =>
      rw [Stopping.process_coe e, min_eq_left (first_mem e).1.1]
  have pos (N ω) : 0 ≤ stoppedProcess X ρ N ω := by
    cases e : ρ ω with
    | top => rw [Stopping.process_top e]; exact h0 _ _
    | coe t => rw [Stopping.process_coe e]; exact h0 _ _
  have mA := F.le s _ hA
  have cut (N : ℕ) (hN : s ≤ N) :
      μ.real {ω | ω ∈ A ∧ ρ ω ≤ WithTop.some N} ≤ a / b * μ.real A := by
    have mE : MeasurableSet {ω | ω ∈ A ∧ ρ ω ≤ WithTop.some N} :=
      mA.inter (F.le N _ (first_stopping hB N))
    have up : ∫ ω in A, stoppedProcess X ρ N ω ∂μ ≤ a * μ.real A := by
      rw [← hs.setIntegral_eq hN hA]
      rw [show stoppedProcess X ρ s = X s from funext start]
      refine (setIntegral_mono_on (h.integrable s).integrableOn (integrable_const a).integrableOn mA
        low).trans_eq ?_
      simp [mul_comm]
    have down : b * μ.real {ω | ω ∈ A ∧ ρ ω ≤ WithTop.some N} ≤
        ∫ ω in A, stoppedProcess X ρ N ω ∂μ := by
      calc _ = ∫ _ω in {ω | ω ∈ A ∧ ρ ω ≤ WithTop.some N}, b ∂μ := by simp [mul_comm]
        _ ≤ ∫ ω in {ω | ω ∈ A ∧ ρ ω ≤ WithTop.some N}, stoppedProcess X ρ N ω ∂μ := by
            refine setIntegral_mono_on (integrable_const b).integrableOn
              (hs.integrable N).integrableOn mE fun ω hω => ?_
            obtain ⟨t, e⟩ := WithTop.ne_top_iff_exists.mp
              (ne_top_of_le_ne_top WithTop.coe_ne_top hω.2)
            have le := hω.2
            rw [← e, WithTop.coe_le_coe] at le
            rw [Stopping.process_coe e.symm, min_eq_right le]
            exact (first_mem e.symm).1.2
        _ ≤ _ := setIntegral_mono_set (hs.integrable N).integrableOn (ae_of_all _ (pos N))
            (ae_of_all _ fun ω (hω : ω ∈ A ∧ _) => hω.1)
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    linarith
  -- `N` grows
  have e : {ω | ω ∈ A ∧ ∃ n ≥ s, b ≤ X n ω} = ⋃ N, {ω | ω ∈ A ∧ ρ ω ≤ WithTop.some N} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨x, n, hn, hx⟩
      exact ⟨n, x, first_le.mpr ⟨n, le_rfl, hn, hx⟩⟩
    · rintro ⟨N, x, hx⟩
      obtain ⟨m, _, hm⟩ := first_le.mp hx
      exact ⟨x, m, hm⟩
  have mono : Monotone fun N : ℕ => {ω | ω ∈ A ∧ ρ ω ≤ WithTop.some N} :=
    fun N M l ω hω => ⟨hω.1, hω.2.trans (WithTop.coe_le_coe.mpr l)⟩
  rw [e]
  refine le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop mono)) ?_
  filter_upwards [eventually_ge_atTop s] with N hN using cut N hN

/-! ### Step 2 -/

/-- The first time after `T` with a value in `V`. -/
def next (X : ℕ → Ω → ℝ) (V : Set ℝ) (T : Ω → WithTop ℕ) : Ω → WithTop ℕ :=
  first fun n => {ω | T ω < WithTop.some n ∧ X n ω ∈ V}

/-- The times `σ` and `τ`: the start and the end of the rise with the number `k`. -/
def rise (X : ℕ → Ω → ℝ) (a b : ℝ) : ℕ → (Ω → WithTop ℕ) × (Ω → WithTop ℕ)
  | 0 =>
    let σ : Ω → WithTop ℕ := first fun n => {ω | X n ω ≤ a}
    (σ, next X (Set.Ici b) σ)
  | k + 1 =>
    let σ := next X (Set.Iic a) (rise X a b k).2
    (σ, next X (Set.Ici b) σ)

/-- The start of the rise with the number `k`. -/
def low (X : ℕ → Ω → ℝ) (a b : ℝ) (k : ℕ) : Ω → WithTop ℕ := (rise X a b k).1

/-- The end of the rise with the number `k`. -/
def high (X : ℕ → Ω → ℝ) (a b : ℝ) (k : ℕ) : Ω → WithTop ℕ := (rise X a b k).2

omit mΩ in
lemma high_eq (k : ℕ) : high X a b k = next X (Set.Ici b) (low X a b k) := by cases k <;> rfl

omit mΩ in
lemma low_succ (k : ℕ) : low X a b (k + 1) = next X (Set.Iic a) (high X a b k) := rfl

omit [IsProbabilityMeasure μ] in
lemma next_stopping (h : Martingale X F μ) {V : Set ℝ} (hV : MeasurableSet V)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime F T) : IsStoppingTime F (next X V T) := by
  exact first_stopping fun n =>
    (hT.measurableSet_lt n).inter ((h.stronglyMeasurable n).measurable hV)

omit [IsProbabilityMeasure μ] in
lemma low_stopping (h : Martingale X F μ) (k : ℕ) : IsStoppingTime F (low X a b k) := by
  induction k with
  | zero => exact first_stopping fun n => (h.stronglyMeasurable n).measurable measurableSet_Iic
  | succ k ih =>
    rw [low_succ, high_eq]
    exact next_stopping h measurableSet_Iic (next_stopping h measurableSet_Ici ih)

omit mΩ in
lemma low_value {k s : ℕ} {ω : Ω} (h : low X a b k ω = WithTop.some s) : X s ω ≤ a := by
  cases k with
  | zero => exact (first_mem h).1
  | succ k => exact (first_mem h).1.2

omit mΩ in
lemma next_finite {V : Set ℝ} {T : Ω → WithTop ℕ} {ω : Ω} (h : next X V T ω < ⊤) : T ω < ⊤ := by
  obtain ⟨n, e⟩ := WithTop.ne_top_iff_exists.mp h.ne
  exact (first_mem e.symm).1.1.trans (WithTop.coe_lt_top n)

/-- Step 1, added over all values `s` of the time `low k`. -/
lemma rise_step (h : Martingale X F μ) (h0 : ∀ n ω, 0 ≤ X n ω) (ha : 0 < a) (hab : a < b) (k : ℕ) :
    μ.real {ω | high X a b k ω < ⊤} ≤ a / b * μ.real {ω | low X a b k ω < ⊤} := by
  have hb := ha.trans hab
  have hσ := low_stopping (a := a) (b := b) h k
  let A (s : ℕ) : Set Ω := {ω | low X a b k ω = WithTop.some s}
  have hA (s) : MeasurableSet[F s] (A s) := hσ.measurableSet_eq_of_countable s
  have dis : Pairwise (Function.onFun Disjoint A) := fun s t n =>
    Set.disjoint_left.mpr fun ω (x : _ = _) (y : _ = _) => n (WithTop.coe_injective (x.symm.trans y))
  have e : {ω | low X a b k ω < ⊤} = ⋃ s, A s := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, lt_top_iff_ne_top, WithTop.ne_top_iff_exists]
    exact exists_congr fun _ => eq_comm
  have sub : {ω | high X a b k ω < ⊤} ⊆ ⋃ s, {ω | ω ∈ A s ∧ ∃ n ≥ s, b ≤ X n ω} := by
    intro ω hω
    have hω : high X a b k ω < ⊤ := hω
    rw [high_eq] at hω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (next_finite hω).ne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    have m := (first_mem hn.symm).1
    have lt := m.1
    rw [← hs, WithTop.coe_lt_coe] at lt
    exact Set.mem_iUnion.mpr ⟨s, hs.symm, n, lt.le, m.2⟩
  have r0 : 0 ≤ a / b := (div_pos ha hb).le
  have main : μ {ω | high X a b k ω < ⊤} ≤ ENNReal.ofReal (a / b) * μ {ω | low X a b k ω < ⊤} := by
    refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
    rw [e, measure_iUnion dis fun s => F.le s _ (hA s), ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun s => ?_
    rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul r0]
    exact ENNReal.ofReal_le_ofReal (one_rise h h0 hb s (hA s) fun ω hω => low_value hω)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) main
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal r0] at this

/-- The rise with the number `k`, counted from `0`, ends with a chance of at most `(a/b)^(k+1)`. -/
lemma high_bound (h : Martingale X F μ) (h0 : ∀ n ω, 0 ≤ X n ω) (ha : 0 < a) (hab : a < b) (k : ℕ) :
    μ.real {ω | high X a b k ω < ⊤} ≤ (a / b) ^ (k + 1) := by
  have r0 : 0 ≤ a / b := (div_pos ha (ha.trans hab)).le
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact (rise_step h h0 ha hab 0).trans (mul_le_of_le_one_right r0 measureReal_le_one)
  | succ k ih =>
    refine (rise_step h h0 ha hab (k + 1)).trans ?_
    rw [pow_succ']
    refine mul_le_mul_of_nonneg_left ((measureReal_mono fun ω hω => ?_).trans ih) r0
    exact next_finite (T := high X a b k) hω

omit mΩ in
/-- `high k` is finite exactly if there are at least `k + 1` rises. -/
lemma high_iff (k : ℕ) (ω : Ω) :
    high X a b k ω < ⊤ ↔ Rises a b (k + 1) fun n => X n ω := by
  constructor
  · intro fin
    have hf : ∀ j, ∀ i ≤ j, high X a b j ω < ⊤ → high X a b i ω < ⊤ := by
      intro j
      induction j with
      | zero => intro i hi h; rwa [Nat.le_zero.mp hi]
      | succ j ih =>
        intro i hi h
        rcases hi.lt_or_eq with l | l
        · rw [high_eq, low_succ] at h
          exact ih i (Nat.lt_succ_iff.mp l) (next_finite (next_finite h))
        · rwa [l]
    have hh (i) (hi : i ≤ k) : high X a b i ω = WithTop.some ((high X a b i ω).untopD 0) := by
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hf k i hi fin).ne
      rw [← hn, WithTop.untopD_coe]
    have hl (i) (hi : i ≤ k) : low X a b i ω = WithTop.some ((low X a b i ω).untopD 0) := by
      have := hf k i hi fin
      rw [high_eq] at this
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (next_finite this).ne
      rw [← hn, WithTop.untopD_coe]
    refine ⟨fun i => (low X a b i ω).untopD 0, fun i => (high X a b i ω).untopD 0,
      fun i hi => ?_, fun i hi => ?_⟩
    · have i' : i ≤ k := by omega
      have m := hh i i'
      rw [high_eq] at m
      have m := (first_mem m).1
      have lt := m.1
      rw [hl i i', WithTop.coe_lt_coe, ← high_eq] at lt
      refine ⟨lt, low_value (hl i i'), ?_⟩
      have := m.2
      rwa [← high_eq] at this
    · have m := hl (i + 1) (by omega)
      rw [low_succ] at m
      have lt := (first_mem m).1.1
      rwa [hh i (by omega), WithTop.coe_lt_coe, ← low_succ] at lt
  · rintro ⟨p, q, each, order⟩
    have key : ∀ i ≤ k, high X a b i ω ≤ WithTop.some (q i) := by
      have up (i) (hi : i ≤ k) (l : low X a b i ω ≤ WithTop.some (p i)) :
          high X a b i ω ≤ WithTop.some (q i) := by
        obtain ⟨x, _, y⟩ := each i (by omega)
        rw [high_eq]
        exact first_le.mpr ⟨q i, le_rfl, l.trans_lt (WithTop.coe_lt_coe.mpr x), y⟩
      intro i
      induction i with
      | zero => exact fun hi => up 0 hi (first_le.mpr ⟨p 0, le_rfl, (each 0 (by omega)).2.1⟩)
      | succ i ih =>
        refine fun hi => up (i + 1) hi (first_le.mpr ⟨p (i + 1), le_rfl, ?_, (each (i + 1) (by omega)).2.1⟩)
        exact (ih (by omega)).trans_lt (WithTop.coe_lt_coe.mpr (order i (by omega)))
    exact (key k le_rfl).trans_lt (WithTop.coe_lt_top _)

/-- Step 2. Part (a). -/
lemma many_rises (h : Martingale X F μ) (h0 : ∀ n ω, 0 ≤ X n ω) (ha : 0 < a) (hab : a < b) {k : ℕ}
    (hk : 1 ≤ k) : μ.real {ω | Rises a b k fun n => X n ω} ≤ (a / b) ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp_rw [← high_iff]
  exact high_bound h h0 ha hab k

/-! ### Step 3 -/

/-- A sequence that is infinitely often at most `a` and infinitely often at least `b` rises as often
as one likes. -/
lemma swings {x : ℕ → ℝ} (hab : a < b) (lo : ∃ᶠ n in atTop, x n ≤ a) (hi : ∃ᶠ n in atTop, b ≤ x n)
    (k : ℕ) : Rises a b k x := by
  choose P P1 P2 using frequently_atTop.mp lo
  choose Q Q1 Q2 using frequently_atTop.mp hi
  let p : ℕ → ℕ := fun i => Nat.rec (P 0) (fun _ r => P (Q r + 1)) i
  have val (i) : x (p i) ≤ a := by cases i <;> exact P2 _
  refine ⟨p, fun i => Q (p i), fun i _ => ⟨(Q1 _).lt_of_ne fun e => ?_, val i, Q2 _⟩,
    fun i _ => Nat.lt_of_succ_le (P1 (Q (p i) + 1))⟩
  have u := Q2 (p i)
  rw [← e] at u
  linarith [val i]

/-- A sequence in `[0,∞)`, or its positive part, that does not rise infinitely often between any two positive rational
numbers has a limit in `[0,∞]`. -/
lemma has_limit {x : ℕ → ℝ}
    (hx : ∀ a b : ℚ, 0 < a → a < b → ∃ k, ¬ Rises a b k x) :
    Tendsto (fun n => ENNReal.ofReal (x n)) atTop
      (𝓝 (limsup (fun n => ENNReal.ofReal (x n)) atTop)) := by
  refine tendsto_of_liminf_eq_limsup ?_ rfl
  refine le_antisymm liminf_le_limsup (not_lt.mp fun lt => ?_)
  obtain ⟨a, a0, l1, l2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp lt
  obtain ⟨b, b0, m1, m2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp l2
  have apos : (0 : ℝ) < a := by
    have := ENNReal.toReal_pos (bot_le.trans_lt l1).ne' ENNReal.coe_ne_top
    exact Real.toNNReal_pos.mp (by simpa using this)
  have ab : (a : ℝ) < b := by
    have := ENNReal.coe_lt_coe.mp m1
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg apos.le).mp this
  obtain ⟨k, hk⟩ := hx a b (by exact_mod_cast apos) (by exact_mod_cast ab)
  refine hk (swings ab ?_ ?_ k)
  · refine (frequently_lt_of_liminf_lt (by isBoundedDefault) l1).mono fun n hn => ?_
    exact ((ENNReal.ofReal_lt_ofReal_iff apos).mp hn).le
  · refine (frequently_lt_of_lt_limsup (by isBoundedDefault) m2).mono fun n hn => ?_
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by exact_mod_cast b0)).mp hn).le

/-- Step 3. Part (b). -/
lemma settles (h : Martingale X F μ) (h0 : ∀ n ω, 0 ≤ X n ω) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ Integrable Y μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) ∧ ∫ ω, Y ω ∂μ ≤ ∫ ω, X 0 ω ∂μ := by
  -- almost surely only finitely many rises occur, for all rational `a < b` at once
  have few : ∀ᵐ ω ∂μ, ∀ a b : ℚ, 0 < a → a < b → ∃ k, ¬ Rises a b k fun n => X n ω := by
    simp only [ae_all_iff]
    intro a b ha hab
    have a0 : (0 : ℝ) < a := by exact_mod_cast ha
    have ab : (a : ℝ) < b := by exact_mod_cast hab
    have b0 := a0.trans ab
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos a0 b0).le
      ((div_lt_one b0).mpr ab)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine (measureReal_mono fun ω hω => ?_).trans (many_rises h h0 a0 ab hk)
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hω
    exact hω k
  have mX (n) : Measurable fun ω => ENNReal.ofReal (X n ω) :=
    ENNReal.measurable_ofReal.comp ((h.stronglyMeasurable n).mono (F.le n)).measurable
  let L (ω : Ω) : ℝ≥0∞ := limsup (fun n => ENNReal.ofReal (X n ω)) atTop
  have mL : Measurable L := Measurable.limsup mX
  have lim : ∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (X n ω)) atTop (𝓝 (L ω)) :=
    few.mono fun ω hω => has_limit hω
  -- all `X n` have the same mean, and Fatou
  have mean (n) : ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ = ENNReal.ofReal (∫ ω, X 0 ω ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable n) (ae_of_all _ (h0 n))]
    have := h.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at this
    rw [this]
  have fatou : ∫⁻ ω, L ω ∂μ ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂μ) := by
    calc _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (X n ω)) atTop ∂μ :=
          lintegral_congr_ae (lim.mono fun ω hω => hω.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ) atTop := lintegral_liminf_le mX
      _ = _ := by simp_rw [mean]; exact liminf_const _
  have finite : ∫⁻ ω, L ω ∂μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top fatou
  have fin : ∀ᵐ ω ∂μ, L ω < ∞ := ae_lt_top mL finite
  refine ⟨fun ω => (L ω).toReal, mL.ennreal_toReal, integrable_toReal_of_lintegral_ne_top
    mL.aemeasurable finite, ?_, ?_⟩
  · filter_upwards [lim, fin] with ω h1 h2
    refine ((ENNReal.tendsto_toReal h2.ne).comp h1).congr fun n => ?_
    exact ENNReal.toReal_ofReal (h0 n ω)
  · rw [integral_toReal mL.aemeasurable fin]
    exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg (h0 0)) fatou

/-! ### Step 4 -/

/-- prob.martingales.no-debts.proof. A martingale that is never negative.
(a) It goes from a value at most `a` to a later value at least `b` at least `k` times with a chance
of at most `(a/b)^k`. (b) It converges almost surely to a variable `Y` with finite values and
`E(Y) ≤ E(X 0)`. (c) If almost surely it changes by at least `1` whenever it is positive, then
almost surely it is `0` at some time. -/
theorem no_debts (h : Martingale X F μ) (h0 : ∀ n ω, 0 ≤ X n ω) :
    (∀ a b : ℝ, 0 < a → a < b → ∀ k : ℕ, 1 ≤ k →
      μ.real {ω | Rises a b k fun n => X n ω} ≤ (a / b) ^ k) ∧
    (∃ Y : Ω → ℝ, Measurable Y ∧ Integrable Y μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) ∧ ∫ ω, Y ω ∂μ ≤ ∫ ω, X 0 ω ∂μ) ∧
    ((∀ᵐ ω ∂μ, ∀ n, 0 < X n ω → 1 ≤ |X (n + 1) ω - X n ω|) → ∀ᵐ ω ∂μ, ∃ n, X n ω = 0) := by
  refine ⟨fun a b ha hab k hk => many_rises h h0 ha hab hk, settles h h0, fun move => ?_⟩
  obtain ⟨Y, _, _, lim, _⟩ := settles h h0
  filter_upwards [lim, move] with ω hl hm
  -- from some `n` on the steps are smaller than `1`
  have d : Tendsto (fun n => |X (n + 1) ω - X n ω|) atTop (𝓝 0) := by
    simpa using (((tendsto_add_atTop_iff_nat 1).mpr hl).sub hl).abs
  obtain ⟨n, hn⟩ := (d.eventually (gt_mem_nhds one_pos)).exists
  exact ⟨n, le_antisymm (not_lt.mp fun p => absurd (hm n p) (not_le.mpr hn)) (h0 n ω)⟩

end Arche.Lessons.Next.N12Fair.NoDebts
