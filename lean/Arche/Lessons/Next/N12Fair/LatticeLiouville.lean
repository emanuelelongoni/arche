import Arche.Lessons.Next.N12Fair.OwnWay
import Arche.Lessons.Next.N12Walks.TwoWalkers
import Arche.Lessons.Martingales.SharedDraws

/-!
# Heights on squared paper that are means of their neighbours

A walker on the square grid takes independent steps, each to one of the four neighbours with the
chance `1/4`. The steps are `ξ 0, ξ 1, …`, the start is `x`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.LatticeLiouville
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Arche.Lessons.FiniteChance
open N12Walks N12Walks.TwoWalkers Martingales.SharedDraws
open Visits (Steps pos IsReturn)

/-- The four directions. -/
abbrev Dir := {d : ℤ × ℤ // d ∈ around}

/-- The variables `ξ 0, ξ 1, …` are independent, and each of the four directions has the chance
`1/4`. -/
structure Draws {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → Dir) : Prop where
  meas : ∀ n, Measurable (ξ n)
  indep : iIndepFun ξ P
  law : ∀ n d, P.real {ω | ξ n ω = d} = 1 / 4

/-- There are such variables. -/
lemma exists_draws : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : ℕ → Ω → Dir),
    Draws P ξ := by
  let U : Measure Dir := Measure.uniformOfFinset Finset.univ
  have one (d : Dir) : U {d} = 4⁻¹ := by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ d), Finset.card_univ,
      show Fintype.card Dir = 4 by decide]
    rfl
  have : IsProbabilityMeasure U := ⟨by
    have e := sum_measure_singleton (μ := U) (s := Finset.univ)
    rw [Finset.coe_univ] at e
    rw [← e, Finset.sum_congr rfl fun d _ => one d, Finset.sum_const, Finset.card_univ,
      show Fintype.card Dir = 4 by decide, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  obtain ⟨Ω, _, P, ξ, meas, law, indep, _⟩ := exists_iid ℕ U
  refine ⟨Ω, _, P, ξ, meas, indep, fun n d => ?_⟩
  have : P {ω | ξ n ω = d} = U {d} := by
    rw [← (law n).map_eq, Measure.map_apply (meas n) (measurableSet_singleton d)]; rfl
  rw [measureReal_def, this, one]
  norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → Dir}

/-- `X_n`, the place after `n` steps from `x`. -/
def place (x : ℤ × ℤ) (ξ : ℕ → Ω → Dir) (n : ℕ) (ω : Ω) : ℤ × ℤ :=
  x + ∑ k ∈ Finset.range n, (ξ k ω : ℤ × ℤ)

omit [MeasurableSpace Ω] in
lemma place_succ (x : ℤ × ℤ) (ξ : ℕ → Ω → Dir) (n : ℕ) (ω : Ω) :
    place x ξ (n + 1) ω = place x ξ n ω + ξ n ω := by
  rw [place, Finset.sum_range_succ, ← add_assoc]; rfl

/-! ## Step 1: the walker comes everywhere -/

/-- The steps, written with multiplication. -/
def mstep (ξ : ℕ → Ω → Dir) (k : ℕ) (ω : Ω) : Multiplicative (ℤ × ℤ) :=
  Multiplicative.ofAdd (ξ k ω : ℤ × ℤ)

lemma pos_sum (y : ℕ → ℤ × ℤ) (n : ℕ) : pos (fun k => Multiplicative.ofAdd (y k)) n =
    Multiplicative.ofAdd (∑ k ∈ Finset.range n, y k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ofAdd_add, ← ih]; rfl

namespace Draws
variable (h : Draws P ξ)
include h

lemma prob : IsProbabilityMeasure P := h.indep.isProbabilityMeasure

lemma grid : GridSteps P fun (p : ℕ × Unit) ω => (ξ p.1 ω : ℤ × ℤ) where
  meas p := measurable_subtypeVal.comp (h.meas p.1)
  indep := (h.indep.precomp (g := fun p : ℕ × Unit => p.1) fun _ _ e => Prod.ext e rfl).comp
    (fun _ => Subtype.val) fun _ => measurable_subtypeVal
  law p v hv := by
    rw [← h.law p.1 ⟨v, hv⟩]
    congr 1; ext ω; simp [Subtype.ext_iff]

lemma steps : Steps P (mstep ξ) := Walkers.one_walk (gteam h.grid) ()

/-- By `prob.finite.polya` and `prob.walks.visits` the walker almost surely comes back to the start
infinitely often. -/
lemma home : ∀ᵐ ω ∂P, {n | IsReturn (fun i => mstep ξ i ω) n}.Infinite := by
  have := h.prob
  have u (n : ℕ) : Visits.u P (mstep ξ) n = ENNReal.ofReal (Polya.u Polya.plane n 0) :=
    as_polya h.grid () n 0
  obtain ⟨-, ⟨-, -, inf, -⟩, -, geo, sum⟩ := Visits.visits h.steps
  refine inf (le_antisymm prob_le_one ?_)
  have top : ∑' n, Visits.u P (mstep ξ) n = ∞ := by
    simp only [u]
    by_contra fin
    exact (Polya.criterion Polya.plane).1 Polya.recurrentPlane
      ((ENNReal.summable_toReal fin).congr fun n => ENNReal.toReal_ofReal (Polya.prob _ _ _).1)
  rw [geo, sum, ENNReal.inv_eq_top, tsub_eq_zero_iff_le] at top
  exact top

/-- The walker takes the way `d 0, …, d (m-1)` in the first `m` steps with the chance `4^(-m)`. -/
lemma way (d : ℕ → Dir) (m : ℕ) : P {ω | ∀ i ∈ Finset.range m, ξ i ω = d i} = (1 / 4) ^ m := by
  have := h.prob
  have one (i : ℕ) : P (ξ i ⁻¹' {d i}) = 1 / 4 := by
    have e : P.real (ξ i ⁻¹' {d i}) = 1 / 4 := h.law i (d i)
    rw [← ofReal_measureReal (measure_ne_top _ _), e, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have e : {ω | ∀ i ∈ Finset.range m, ξ i ω = d i} = ⋂ i ∈ Finset.range m, ξ i ⁻¹' {d i} := by
    ext; simp
  rw [e, h.indep.measure_inter_preimage_eq_mul _ (sets := fun i => {d i})
    fun _ _ => measurableSet_singleton _, Finset.prod_congr rfl fun i _ => one i]
  simp

end Draws

/-- There is a way from the origin to every place `g`. -/
lemma exists_way (g : ℤ × ℤ) :
    ∃ (m : ℕ) (d : ℕ → Dir), ∑ k ∈ Finset.range m, (d k : ℤ × ℤ) = g := by
  let R (g : ℤ × ℤ) : Prop := ∃ (m : ℕ) (d : ℕ → Dir), ∑ k ∈ Finset.range m, (d k : ℤ × ℤ) = g
  have go {g : ℤ × ℤ} (hg : R g) (e : Dir) : R (g + e) := by
    obtain ⟨m, d, rfl⟩ := hg
    refine ⟨m + 1, Function.update d m e, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self, Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.mem_range.1 hk).ne]]
  have right (a : ℤ) : R (a, 0) := by
    induction a using Int.induction_on with
    | zero => exact ⟨0, fun _ => ⟨(1, 0), by decide⟩, rfl⟩
    | succ i ih => simpa using go ih ⟨(1, 0), by decide⟩
    | pred i ih => simpa [sub_eq_add_neg] using go ih ⟨(-1, 0), by decide⟩
  obtain ⟨a, b⟩ := g
  change R (a, b)
  induction b using Int.induction_on with
  | zero => exact right a
  | succ i ih => simpa using go ih ⟨(0, 1), by decide⟩
  | pred i ih => simpa [sub_eq_add_neg] using go ih ⟨(0, -1), by decide⟩

/-- Step 1. Almost surely the walker who starts at `x` comes to `y`. -/
theorem comes (h : Draws P ξ) (x y : ℤ × ℤ) : ∀ᵐ ω ∂P, ∃ n, place x ξ n ω = y := by
  have := h.prob
  obtain ⟨m, d, hd⟩ := exists_way (y - x)
  let v (i : ℕ) : Multiplicative (ℤ × ℤ) := pos (fun k => Multiplicative.ofAdd (d k : ℤ × ℤ)) i
  have less : P {ω | ¬ OwnWay.Takes v m fun i => pos (fun i => mstep ξ i ω) i} < 1 := by
    have ms : MeasurableSet {ω | ∀ i ∈ Finset.range m, ξ i ω = d i} := by
      simp only [ofPred_forall]
      exact Finset.measurableSet_biInter _ fun i _ => h.meas i (measurableSet_singleton _)
    calc _ ≤ P {ω | ∀ i ∈ Finset.range m, ξ i ω = d i}ᶜ := by
          refine measure_mono fun ω no yes => no fun i hi => ?_
          exact Visits.pos_congr fun k hk => by
            rw [mstep, yes k (Finset.mem_range.2 (hk.trans_le hi.2))]
      _ = 1 - (1 / 4) ^ m := by rw [prob_compl_eq_one_sub ms, h.way d m]
      _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)
  filter_upwards [OwnWay.takes h.steps h.home less] with ω ⟨j, hj, t⟩
  refine ⟨j + m, ?_⟩
  have e : pos (fun i => mstep ξ i ω) (j + m) = Multiplicative.ofAdd (y - x) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [← hd]; exact hj
    · exact (t m ⟨hm, le_rfl⟩).trans (by rw [← hd]; exact pos_sum _ m)
  rw [show (fun i => mstep ξ i ω) = fun i => Multiplicative.ofAdd (ξ i ω : ℤ × ℤ) from rfl,
    pos_sum] at e
  rw [place, Multiplicative.ofAdd.injective e, add_sub_cancel]

/-! ## Step 2: the value under the walker is a fair game -/

/-- `f` is at each place the mean of its values at the four neighbours. -/
def Mean (f : ℤ × ℤ → ℝ) : Prop :=
  ∀ a b, f (a, b) = 1 / 4 * (f (a + 1, b) + f (a - 1, b) + f (a, b + 1) + f (a, b - 1))

lemma Mean.around {f : ℤ × ℤ → ℝ} (hf : Mean f) (v : ℤ × ℤ) :
    f v = ∑ d ∈ around, f (v + d) * (1 / 4) := by
  obtain ⟨a, b⟩ := v
  rw [hf a b]
  simp [TwoWalkers.around, sub_eq_add_neg]
  ring

omit [MeasurableSpace Ω] in
/-- After `n` steps only finitely many places are possible. -/
lemma finite_places (x : ℤ × ℤ) (n : ℕ) : ∃ T : Finset (ℤ × ℤ), ∀ (ξ : ℕ → Ω → Dir) (ω : Ω),
    place x ξ n ω ∈ T := by
  classical
  induction n with
  | zero => exact ⟨{x}, fun ξ ω => by simp [place]⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨(T ×ˢ TwoWalkers.around).image fun p => p.1 + p.2, fun ξ ω => ?_⟩
    rw [place_succ]
    exact Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨hT ξ ω, (ξ n ω).2⟩, rfl⟩

lemma place_past (h : Draws P ξ) (x : ℤ × ℤ) (n : ℕ) :
    Measurable[past h.meas n] (place x ξ n) := by
  refine measurable_const.add (Finset.measurable_fun_sum _ fun k hk => ?_)
  exact measurable_subtypeVal.comp (past_measurable h.meas (Finset.mem_range.1 hk))

theorem game {f : ℤ × ℤ → ℝ} (hf : Mean f) (h : Draws P ξ) (x : ℤ × ℤ) :
    Martingale (fun n ω => f (place x ξ n ω)) (past h.meas) P := by
  classical
  have := h.prob
  have bound (n : ℕ) : ∃ c : ℝ, ∀ d ∈ around, ∀ ω, |f (place x ξ n ω + d)| ≤ c := by
    obtain ⟨T, hT⟩ := finite_places (Ω := Ω) x n
    refine ⟨∑ d ∈ around, ∑ v ∈ T, |f (v + d)|, fun d hd ω => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun d => ∑ v ∈ T, |f (v + d)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hd)
    exact Finset.single_le_sum (f := fun v => |f (v + d)|) (fun _ _ => abs_nonneg _) (hT ξ ω)
  choose c hc using bound
  -- the stake on the direction `d` is the value of `f` there
  refine fair_bets (Y := fun (d : Dir) n ω => f (place x ξ n ω + d))
    (g := fun d e => (if e = d then 1 else 0) - 1 / 4) (c := c) (x := f x) h.meas h.indep
    Finset.univ (fun d n => ?_) (fun d n ω => hc n d d.2 ω) (fun d => measurable_of_countable _)
    (fun d n => ?_) (fun d n => ?_) (fun ω => by simp [place]) fun n ω => ?_
  · exact (measurable_of_countable fun v => f (v + d)).comp (place_past h x n)
  · exact Integrable.of_bound
      ((measurable_of_countable fun e : Dir => (if e = d then (1 : ℝ) else 0) - 1 / 4).comp
        (h.meas n)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        change ‖(if ξ n ω = d then (1 : ℝ) else 0) - 1 / 4‖ ≤ 1
        split <;> norm_num [Real.norm_eq_abs, abs_le])
  · have ms : MeasurableSet {ω | ξ n ω = d} := h.meas n (measurableSet_singleton d)
    have e : (fun ω => (if ξ n ω = d then (1 : ℝ) else 0)) =
        {ω | ξ n ω = d}.indicator fun _ => 1 := by
      ext ω; by_cases c : ξ n ω = d <;> simp [c]
    rw [integral_sub (by rw [e]; exact (integrable_const _).indicator ms) (integrable_const _), e,
      integral_indicator_const _ ms, h.law n d]
    simp
  · -- the change of the value is the sum of the four gains
    have own := hf.around (place x ξ n ω)
    rw [← Finset.sum_coe_sort] at own
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, place_succ]
    linarith

/-! ## Step 3: compare two places -/

/-- `T`, the first time at which the walker is at `y`, or `∞`. -/
def arrival (x y : ℤ × ℤ) (ξ : ℕ → Ω → Dir) : Ω → WithTop ℕ := first fun n => {ω | place x ξ n ω = y}

lemma compare {f : ℤ × ℤ → ℝ} (nonneg : ∀ v, 0 ≤ f v) (hf : Mean f) (h : Draws P ξ)
    (x y : ℤ × ℤ) : f y ≤ f x := by
  have := h.prob
  have stop : IsStoppingTime (past h.meas) (arrival x y ξ) :=
    first_stopping fun n => place_past h x n (measurableSet_singleton y)
  have fair := Martingales.Stopping.stopped (game hf h x) stop
  -- the mean of the stopped game is `f x`
  have mean (n : ℕ) : ∫ ω,
      stoppedProcess (fun n ω => f (place x ξ n ω)) (arrival x y ξ) n ω ∂P = f x := by
    have := fair.setIntegral_eq (Nat.zero_le n) (MeasurableSet.univ)
    rw [setIntegral_univ, setIntegral_univ] at this
    rw [← this, Martingales.Stopping.process_zero]
    simp [place]
  have ms (n : ℕ) : MeasurableSet {ω | arrival x y ξ ω ≤ n} := (past h.meas).le n _ (stop n)
  -- it is not negative, and it is `f y` if `T ≤ n`
  have low (n : ℕ) : f y * P.real {ω | arrival x y ξ ω ≤ n} ≤ f x := by
    rw [← mean n, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ (ms n)]
    refine integral_mono ((integrable_const _).indicator (ms n)) (fair.integrable n) fun ω => ?_
    cases e : arrival x y ξ ω with
    | top =>
      rw [indicator_of_notMem (by simp [e]), Martingales.Stopping.process_top e]
      exact nonneg _
    | coe t =>
      rw [Martingales.Stopping.process_coe e]
      by_cases tn : t ≤ n
      · rw [min_eq_right tn, show place x ξ t ω = y from (first_mem e).1]
        exact indicator_le_self' (fun _ _ => nonneg y) ω
      · rw [indicator_of_notMem (by simpa [e] using tn)]
        exact nonneg _
  -- by Step 1 the chance of `T ≤ n` tends to `1`
  have all : P (⋃ n : ℕ, {ω | arrival x y ξ ω ≤ n}) = 1 := by
    have sure : ∀ᵐ ω ∂P, ω ∈ ⋃ n : ℕ, {ω | arrival x y ξ ω ≤ n} := by
      filter_upwards [comes h x y] with ω ⟨n, hn⟩
      exact mem_iUnion.2 ⟨n, first_le.2 ⟨n, le_rfl, hn⟩⟩
    exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion ms)).1 sure
  have mono : Monotone fun n : ℕ => {ω | arrival x y ξ ω ≤ n} := fun a b ab ω ha =>
    le_trans ha (WithTop.coe_le_coe.2 ab)
  have lim : Tendsto (fun n : ℕ => P.real {ω | arrival x y ξ ω ≤ n}) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := P) mono
    rw [all] at this
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp this
  simpa using le_of_tendsto' (lim.const_mul (f y)) low

/-- `prob.martingales.lattice-liouville.proof`. -/
theorem lattice_liouville (f : ℤ × ℤ → ℝ) (nonneg : ∀ v, 0 ≤ f v)
    (mean : ∀ a b, f (a, b) = 1 / 4 * (f (a + 1, b) + f (a - 1, b) + f (a, b + 1) + f (a, b - 1))) :
    ∃ c, ∀ v, f v = c := by
  obtain ⟨Ω, _, P, ξ, h⟩ := exists_draws
  exact ⟨f 0, fun v => le_antisymm (compare nonneg mean h 0 v) (compare nonneg mean h v 0)⟩

end Arche.Lessons.Next.N12Fair.LatticeLiouville
