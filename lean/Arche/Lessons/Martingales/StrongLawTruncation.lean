import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Martingales.StrongLawTruncation

/-! ### Two elementary sums and the sparse sequence -/

/-- The cut-off value: `x` if `x ≤ i + 1`, and `0` otherwise. -/
def cut (i : ℕ) (x : ℝ) : ℝ := if x ≤ i + 1 then x else 0

lemma count {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ i ∈ range N, (if (i : ℝ) + 1 < x then (1 : ℝ) else 0) ≤ min (N : ℝ) x := by
  induction N with
  | zero => simpa using hx
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    split_ifs with h
    · exact le_min (by linarith [ih.trans (min_le_left _ _)])
        (by linarith [ih.trans (min_le_left _ _)])
    · rw [add_zero]
      exact ih.trans (min_le_min (by linarith) le_rfl)

/-- `∑_{i ≥ y} 1/i² ≤ 2/y` for `y ≥ 1`. -/
lemma squares {y : ℝ} (hy : 1 ≤ y) (N : ℕ) :
    ∑ i ∈ range N, (if y ≤ (i : ℝ) + 1 then 1 / ((i : ℝ) + 1) ^ 2 else 0) ≤
      if y ≤ N then 2 / y - 1 / N else 0 := by
  induction N with
  | zero =>
    have : ¬ y ≤ ((0 : ℕ) : ℝ) := by push_cast; linarith
    rw [ite_eq_right this]
    simp
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    by_cases h : y ≤ (N : ℝ) + 1
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases h' : y ≤ N
      · rw [ite_eq_left h'] at ih
        have p : (0 : ℝ) < N := by linarith
        have : 1 / ((N : ℝ) + 1) ^ 2 ≤ 1 / N - 1 / (N + 1) := by
          rw [div_sub_div _ _ p.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      · rw [ite_eq_right h'] at ih
        have a : 1 / ((N : ℝ) + 1) ^ 2 ≤ 1 / (N + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        have b : 2 / ((N : ℝ) + 1) ≤ 2 / y :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) h
        have c : 2 / ((N : ℝ) + 1) = 1 / (N + 1) + 1 / (N + 1) := by ring
        linarith
    · rw [ite_eq_right h, ite_eq_right h, add_zero]
      rwa [ite_eq_right (by linarith)] at ih

lemma cutSquares {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ i ∈ range N, cut i x ^ 2 / ((i : ℝ) + 1) ^ 2 ≤ 2 * x := by
  have e : ∀ i ∈ range N, cut i x ^ 2 / ((i : ℝ) + 1) ^ 2 =
      x ^ 2 * (if max x 1 ≤ (i : ℝ) + 1 then 1 / ((i : ℝ) + 1) ^ 2 else 0) := by
    intro i _
    have : (max x 1 ≤ (i : ℝ) + 1) ↔ x ≤ (i : ℝ) + 1 := by
      rw [max_le_iff]
      exact and_iff_left (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
    simp only [this, cut]
    split_ifs <;> ring
  rw [sum_congr rfl e, ← mul_sum]
  have m : (1 : ℝ) ≤ max x 1 := le_max_right _ _
  have s := squares m N
  have b : (if max x 1 ≤ (N : ℝ) then 2 / max x 1 - 1 / (N : ℝ) else 0) ≤ 2 / max x 1 := by
    split_ifs
    · linarith [show (0 : ℝ) ≤ 1 / N by positivity]
    · positivity
  calc _ ≤ x ^ 2 * (2 / max x 1) := by gcongr; exact s.trans b
    _ ≤ 2 * x := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith [le_max_left x 1]

/-- The greatest integer that is at most `αⁿ`. -/
def k (α : ℝ) (n : ℕ) : ℕ := ⌊α ^ n⌋₊

variable {α : ℝ}

lemma kLe (h : 1 < α) (n : ℕ) : (k α n : ℝ) ≤ α ^ n := Nat.floor_le (by positivity)

lemma kPos (h : 1 < α) (n : ℕ) : 1 ≤ k α n :=
  Nat.le_floor (by simpa using one_le_pow₀ h.le)

lemma kHalf (h : 1 < α) (n : ℕ) : α ^ n / 2 ≤ k α n := by
  have a := Nat.lt_floor_add_one (α ^ n)
  have b : (1 : ℝ) ≤ k α n := by exact_mod_cast kPos h n
  unfold k at *
  linarith

lemma kMono (h : 1 < α) : Monotone (k α) := fun _ _ e =>
  Nat.floor_mono (pow_le_pow_right₀ h.le e)

lemma kTop (h : 1 < α) : Tendsto (k α) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt h)

lemma kRatio (h : 1 < α) :
    Tendsto (fun n => (k α (n + 1) : ℝ) / k α n) atTop (𝓝 α) := by
  have t : Tendsto (fun n => (k α n : ℝ) / α ^ n) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_pow_atTop_atTop_of_one_lt h)
  have q := (((tendsto_add_atTop_iff_nat 1).mpr t).div t one_ne_zero).mul_const α
  simp only [div_one, one_mul] at q
  refine q.congr fun n => ?_
  have a : α ^ n ≠ 0 := by positivity
  have b : (k α n : ℝ) ≠ 0 := by have := kPos h n; positivity
  simp only [Pi.div_apply]
  rw [pow_succ]
  field_simp

/-- The geometric tail: `∑_{n : αⁿ ≥ j} α^{-2n} ≤ 1/((1-α^{-2}) j²)`. -/
lemma geometric (h : 1 < α) {j : ℝ} (hj : 1 ≤ j) (N : ℕ) :
    (∑ n ∈ range N, if j ≤ α ^ n then ((α ^ 2)⁻¹) ^ n else 0) * (1 - (α ^ 2)⁻¹) ≤
      max 0 (1 / j ^ 2 - ((α ^ 2)⁻¹) ^ N) := by
  have hb : (α ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.le)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    split_ifs with e
    · have p : ((α ^ 2)⁻¹) ^ N ≤ 1 / j ^ 2 := by
        rw [inv_pow, ← pow_mul, mul_comm, pow_mul, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) e 2)
      rw [max_eq_right (by linarith)] at ih
      apply le_max_of_le_right
      have := pow_succ ((α ^ 2)⁻¹) N
      linarith
    · rw [add_zero]
      refine ih.trans (max_le_max le_rfl ?_)
      have := pow_le_pow_of_le_one (by positivity) hb N.le_succ
      rw [Nat.succ_eq_add_one] at this
      linarith

lemma sparse (h : 1 < α) (i N : ℕ) :
    ∑ n ∈ range N, (if i < k α n then 1 / (k α n : ℝ) ^ 2 else 0) ≤
      4 / (1 - (α ^ 2)⁻¹) / ((i : ℝ) + 1) ^ 2 := by
  have hb : (α ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ h two_ne_zero)
  have g := geometric h (j := (i : ℝ) + 1) (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]) N
  have g' := g.trans (max_le (by positivity) (sub_le_self (1 / ((i : ℝ) + 1) ^ 2)
    (by positivity : (0 : ℝ) ≤ ((α ^ 2)⁻¹) ^ N)))
  have t : ∑ n ∈ range N, (if i < k α n then 1 / (k α n : ℝ) ^ 2 else 0) ≤
      4 * ∑ n ∈ range N, (if (i : ℝ) + 1 ≤ α ^ n then ((α ^ 2)⁻¹) ^ n else 0) := by
    rw [mul_sum]
    apply sum_le_sum
    intro n _
    by_cases c : i < k α n
    · have c' : (i : ℝ) + 1 ≤ α ^ n := le_trans (by exact_mod_cast c) (kLe h n)
      rw [ite_eq_left c, ite_eq_left c', inv_pow, ← pow_mul, mul_comm 2 n, pow_mul]
      have a := kHalf h n
      have p : 0 < α ^ n := by positivity
      calc 1 / (k α n : ℝ) ^ 2 ≤ 1 / (α ^ n / 2) ^ 2 := by gcongr
        _ = _ := by field_simp; norm_num
    · rw [ite_eq_right c]
      split_ifs <;> positivity
  refine t.trans ?_
  rw [div_div, mul_comm (1 - (α ^ 2)⁻¹), ← div_div, le_div_iff₀ (by linarith)]
  calc _ = 4 * ((∑ n ∈ range N, if (i : ℝ) + 1 ≤ α ^ n then ((α ^ 2)⁻¹) ^ n else 0) *
        (1 - (α ^ 2)⁻¹)) := by ring
    _ ≤ 4 * (1 / ((i : ℝ) + 1) ^ 2) := by gcongr
    _ = _ := by ring

/-- Step 3 for one path: increasing sums are controlled by their values at the sparse times. -/
lemma allTimes {S : ℕ → ℝ} (hs : Monotone S) (h0 : 0 ≤ S 0) {m : ℝ}
    (h : ∀ j : ℕ, Tendsto (fun n => S (k (1 + 1 / ((j : ℝ) + 1)) n) /
      k (1 + 1 / ((j : ℝ) + 1)) n) atTop (𝓝 m)) :
    Tendsto (fun n => S n / n) atTop (𝓝 m) := by
  have near : Tendsto (fun j : ℕ => 1 + 1 / ((j : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have pos (n) : 0 ≤ S n := h0.trans (hs (Nat.zero_le n))
  -- the limit points lie between `m/α` and `αm`
  have squeeze (j : ℕ) (l u : ℝ) (hl : l < m / (1 + 1 / ((j : ℝ) + 1)))
      (hu : m * (1 + 1 / ((j : ℝ) + 1)) < u) : ∀ᶠ n : ℕ in atTop, l < S n / n ∧ S n / n < u := by
    have ha : 1 < 1 + 1 / ((j : ℝ) + 1) := by
      have : 0 < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    have hj := h j
    generalize 1 + 1 / ((j : ℝ) + 1) = α at *
    have kp (n) : (0 : ℝ) < k α n := by exact_mod_cast kPos ha n
    have up : Tendsto (fun n => S (k α (n + 1)) / k α n) atTop (𝓝 (m * α)) := by
      refine (((tendsto_add_atTop_iff_nat 1).mpr hj).mul (kRatio ha)).congr fun n => ?_
      have := (kp n).ne'; have := (kp (n + 1)).ne'
      field_simp
    have low : Tendsto (fun n => S (k α n) / k α (n + 1)) atTop (𝓝 (m / α)) := by
      refine (hj.div (kRatio ha) (by linarith)).congr fun n => ?_
      have := (kp n).ne'; have := (kp (n + 1)).ne'
      simp only [Pi.div_apply]
      field_simp
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((low.eventually (lt_mem_nhds hl)).and (up.eventually (gt_mem_nhds hu)))
    filter_upwards [eventually_ge_atTop (k α N)] with q hq
    have ex : ∃ p, q < k α p := ((kTop ha).eventually (eventually_gt_atTop q)).exists
    classical
    have lt := Nat.find_spec ex
    have Np : N < Nat.find ex := by
      by_contra c
      exact absurd (lt.trans_le ((kMono ha (not_lt.mp c)).trans hq)) (lt_irrefl _)
    obtain ⟨n, hn⟩ : ∃ n, Nat.find ex = n + 1 := ⟨Nat.find ex - 1, by omega⟩
    have ge : k α n ≤ q := not_lt.mp (Nat.find_min ex (by omega))
    rw [hn] at lt Np
    have ge' : (k α n : ℝ) ≤ q := by exact_mod_cast ge
    have lt' : (q : ℝ) ≤ k α (n + 1) := by exact_mod_cast lt.le
    have qp : (0 : ℝ) < q := (kp n).trans_le ge'
    constructor
    · refine (hN n (by omega)).1.trans_le ?_
      exact div_le_div₀ (pos _) (hs ge) qp lt'
    · refine lt_of_le_of_lt ?_ (hN n (by omega)).2
      exact div_le_div₀ (pos _) (hs lt.le) (kp n) ge'
  rw [tendsto_order]
  constructor
  · intro l hl
    have t : Tendsto (fun j : ℕ => m / (1 + 1 / ((j : ℝ) + 1))) atTop (𝓝 m) := by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := m)).div near one_ne_zero
    obtain ⟨j, hj⟩ := (t.eventually (lt_mem_nhds hl)).exists
    exact (squeeze j l _ hj (lt_add_one _)).mono fun _ e => e.1
  · intro u hu
    have t : Tendsto (fun j : ℕ => m * (1 + 1 / ((j : ℝ) + 1))) atTop (𝓝 m) := by
      simpa using near.const_mul m
    obtain ⟨j, hj⟩ := (t.eventually (gt_mem_nhds hu)).exists
    exact (squeeze j _ u (sub_one_lt _) hj).mono fun _ e => e.2

/-! ### Step 1: the cut-off, on the common distribution `ν` -/

section law
variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma cutMeas (i : ℕ) : Measurable (cut i) :=
  Measurable.ite measurableSet_Iic measurable_id measurable_const

lemma cutBound (i : ℕ) {x : ℝ} (hx : 0 ≤ x) : |cut i x| ≤ i + 1 := by
  unfold cut
  split_ifs with h
  · rwa [abs_of_nonneg hx]
  · rw [abs_zero]; positivity

lemma cutLe (i : ℕ) (x : ℝ) : |cut i x| ≤ |x| := by
  unfold cut
  split_ifs <;> simp

lemma tails (h0 : ∀ᵐ x ∂ν, 0 ≤ x) (hi : Integrable id ν) :
    ∑' i : ℕ, ν (Set.Ioi ((i : ℝ) + 1)) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∫ x, x ∂ν))
    (ENNReal.tsum_le_of_sum_range_le fun N => ?_)
  have e (i : ℕ) : ν (Set.Ioi ((i : ℝ) + 1)) =
      ENNReal.ofReal (∫ x, (if (i : ℝ) + 1 < x then (1 : ℝ) else 0) ∂ν) := by
    have := integral_indicator_one (μ := ν) (measurableSet_Ioi (a := (i : ℝ) + 1))
    rw [← ofReal_measureReal (μ := ν), ← this]
    rfl
  have int (i : ℕ) : Integrable (fun x : ℝ => if (i : ℝ) + 1 < x then (1 : ℝ) else 0) ν :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_Ioi (a := (i : ℝ) + 1))
  simp_rw [e]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun i _ => integral_nonneg fun x => by dsimp only; split_ifs <;> norm_num),
    ← integral_finsetSum _ fun i _ => int i]
  apply ENNReal.ofReal_le_ofReal
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => int i) hi
  filter_upwards [h0] with x hx
  exact (count hx N).trans (min_le_right _ _)

omit [IsProbabilityMeasure ν] in
lemma means (hi : Integrable id ν) :
    Tendsto (fun i => ∫ x, cut i x ∂ν) atTop (𝓝 (∫ x, x ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |x|)
    (fun i => (cutMeas i).aestronglyMeasurable) hi.abs
    (fun i => ae_of_all _ fun x => cutLe i x)
  refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with i h
  have : x ≤ i := (Nat.le_ceil x).trans (by exact_mod_cast h)
  rw [cut, ite_eq_left (by linarith)]

lemma secondInt (h0 : ∀ᵐ x ∂ν, 0 ≤ x) (i : ℕ) : Integrable (fun x => cut i x ^ 2) ν :=
  (integrable_const (((i : ℝ) + 1) ^ 2)).mono' ((cutMeas i).pow_const 2).aestronglyMeasurable
    (h0.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (cutBound i hx) 2)

lemma seconds (h0 : ∀ᵐ x ∂ν, 0 ≤ x) (hi : Integrable id ν) (N : ℕ) :
    ∑ i ∈ range N, (∫ x, cut i x ^ 2 ∂ν) / ((i : ℝ) + 1) ^ 2 ≤ 2 * ∫ x, x ∂ν := by
  simp_rw [← integral_div]
  rw [← integral_finsetSum _ fun i _ => (secondInt h0 i).div_const _, ← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum _ fun i _ => (secondInt h0 i).div_const _)
    (hi.const_mul 2) (h0.mono fun x hx => cutSquares hx N)

end law

/-! ### Steps 1 to 3 for the variables -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

/-- The sum of the cut-off variables. -/
def T (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range n, cut i (X i ω)

omit [IsProbabilityMeasure μ] in
lemma transfer (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (i : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (X i ω) ∂μ = ∫ x, f x ∂(μ.map (X 0)) := by
  rw [← (hd i).map_eq, integral_map (hd i).aemeasurable_fst hf.aestronglyMeasurable]

lemma cutLp (h0 : ∀ i ω, 0 ≤ X i ω) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (i : ℕ) :
    MemLp (fun ω => cut i (X i ω)) 2 μ :=
  MemLp.of_bound ((cutMeas i).comp_aemeasurable (hd i).aemeasurable_fst).aestronglyMeasurable
    ((i : ℝ) + 1) (ae_of_all _ fun ω => cutBound i (h0 i ω))

/-- Step 1. The cut-off changes only finitely many variables, and the means of the cut-off sums
tend to the mean. -/
lemma stepOne (h0 : ∀ i ω, 0 ≤ X i ω) (hi : Integrable (X 0) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ((∑ i ∈ range n, X i ω) - T X n ω) / n) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => (∫ ω, T X n ω ∂μ) / n) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  have m0 := (hd 0).aemeasurable_fst
  have : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff m0).mpr inferInstance
  have p0 : ∀ᵐ x ∂(μ.map (X 0)), 0 ≤ x := (ae_map_iff m0 measurableSet_Ici).mpr (ae_of_all _ (h0 0))
  have i0 : Integrable id (μ.map (X 0)) :=
    (integrable_map_measure aestronglyMeasurable_id m0).mpr hi
  constructor
  · have bc : ∑' i : ℕ, μ {ω | (i : ℝ) + 1 < X i ω} ≠ ∞ := by
      convert tails p0 i0 using 3 with i
      rw [← (hd i).map_eq, Measure.map_apply_of_aemeasurable (hd i).aemeasurable_fst
        measurableSet_Ioi]
      rfl
    filter_upwards [ae_eventually_notMem bc] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    have c : ∀ n ≥ N, (∑ i ∈ range n, X i ω) - T X n ω = (∑ i ∈ range N, X i ω) - T X N ω := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        have := hN n hn
        rw [not_lt] at this
        rw [T, sum_range_succ, sum_range_succ, cut, ite_eq_left this, add_sub_add_right_eq_sub]
        exact ih
    refine (tendsto_const_div_atTop_nhds_zero_nat ((∑ i ∈ range N, X i ω) - T X N ω)).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [c n hn]
  · have e := (means i0).cesaro
    rw [show ∫ x, x ∂(μ.map (X 0)) = ∫ ω, X 0 ω ∂μ from
      (transfer hd 0 measurable_id).symm] at e
    refine e.congr fun n => ?_
    unfold T
    rw [integral_finsetSum _ fun i _ => (cutLp h0 hd i).integrable one_le_two, div_eq_inv_mul]
    simp_rw [fun i => transfer hd i (cutMeas i)]

/-- Step 2, Chebyshev's inequality and the lemma of Borel and Cantelli on the sparse sequence. -/
lemma deviations (h0 : ∀ i ω, 0 ≤ X i ω) (hi : Integrable (X 0) μ)
    (hp : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h : 1 < α) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |T X (k α n) ω - ∫ ω, T X (k α n) ω ∂μ| < r * k α n := by
  have m0 := (hd 0).aemeasurable_fst
  have : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff m0).mpr inferInstance
  have p0 : ∀ᵐ x ∂(μ.map (X 0)), 0 ≤ x := (ae_map_iff m0 measurableSet_Ici).mpr (ae_of_all _ (h0 0))
  have i0 : Integrable id (μ.map (X 0)) :=
    (integrable_map_measure aestronglyMeasurable_id m0).mpr hi
  set e : ℕ → ℝ := fun i => ∫ x, cut i x ^ 2 ∂(μ.map (X 0)) with he
  have e0 (i) : 0 ≤ e i := integral_nonneg fun x => sq_nonneg _
  have kp (n) : (0 : ℝ) < k α n := by exact_mod_cast kPos h n
  have hb : 0 < 1 - (α ^ 2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ h two_ne_zero))
  have lp (n) : MemLp (T X n) 2 μ := memLp_finsetSum _ fun i _ => cutLp h0 hd i
  have var (n) : variance (T X n) μ ≤ ∑ i ∈ range n, e i := by
    have : T X n = ∑ i ∈ range n, fun ω => cut i (X i ω) := by
      funext ω; simp [T]
    rw [this, IndepFun.variance_sum (fun i _ => cutLp h0 hd i)
      (fun i _ j _ hij => (hp hij).comp (cutMeas i) (cutMeas j))]
    apply sum_le_sum
    intro i _
    refine (variance_le_expectation_sq (cutLp h0 hd i).aestronglyMeasurable).trans (le_of_eq ?_)
    exact transfer hd i ((cutMeas i).pow_const 2)
  have total (N : ℕ) : ∑ n ∈ range N, variance (T X (k α n)) μ / (r * k α n) ^ 2 ≤
      (r ^ 2)⁻¹ * (4 / (1 - (α ^ 2)⁻¹) * (2 * ∫ x, x ∂(μ.map (X 0)))) := by
    calc _ ≤ ∑ n ∈ range N, (r ^ 2)⁻¹ * ∑ i ∈ range (k α N),
          e i * (if i < k α n then 1 / (k α n : ℝ) ^ 2 else 0) := by
          apply sum_le_sum
          intro n hn
          have kk : k α n ≤ k α N := kMono h (mem_range.mp hn).le
          have : ∑ i ∈ range (k α N), e i * (if i < k α n then 1 / (k α n : ℝ) ^ 2 else 0) =
              (∑ i ∈ range (k α n), e i) / (k α n : ℝ) ^ 2 := by
            simp_rw [mul_ite, mul_zero]
            rw [← sum_filter, show (range (k α N)).filter (· < k α n) = range (k α n) by
              ext; simp; omega, sum_div]
            simp_rw [mul_one_div]
          rw [this, mul_pow, ← div_div, ← div_eq_inv_mul, div_div, div_div, mul_comm (r ^ 2)]
          gcongr
          exact var _
      _ = (r ^ 2)⁻¹ * ∑ i ∈ range (k α N), e i *
          ∑ n ∈ range N, (if i < k α n then 1 / (k α n : ℝ) ^ 2 else 0) := by
          rw [← mul_sum, sum_comm]
          simp_rw [mul_sum]
      _ ≤ (r ^ 2)⁻¹ * ∑ i ∈ range (k α N), e i *
          (4 / (1 - (α ^ 2)⁻¹) / ((i : ℝ) + 1) ^ 2) := by
          gcongr with i _
          · exact sparse h i N
      _ = (r ^ 2)⁻¹ * (4 / (1 - (α ^ 2)⁻¹) *
          ∑ i ∈ range (k α N), e i / ((i : ℝ) + 1) ^ 2) := by
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := by gcongr; exact seconds p0 i0 _
  have bc : ∑' n, μ {ω | r * k α n ≤ |T X (k α n) ω - ∫ ω, T X (k α n) ω ∂μ|} ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
      (r := (r ^ 2)⁻¹ * (4 / (1 - (α ^ 2)⁻¹) * (2 * ∫ x, x ∂(μ.map (X 0))))))
      (ENNReal.tsum_le_of_sum_range_le fun N => ?_)
    refine le_trans (sum_le_sum fun n _ =>
      meas_ge_le_variance_div_sq (lp (k α n)) (mul_pos hr (kp n))) ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => div_nonneg (variance_nonneg _ _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (total N)
  filter_upwards [ae_eventually_notMem bc] with ω hω
  exact hω.mono fun n hn => not_le.mp hn

/-- Step 2. Convergence along the sparse sequence. -/
lemma stepTwo (h0 : ∀ i ω, 0 ≤ X i ω) (hi : Integrable (X 0) μ)
    (hp : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h : 1 < α) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (∑ i ∈ range (k α n), X i ω) / k α n) atTop
      (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  have dev : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ᶠ n in atTop,
      |T X (k α n) ω - ∫ ω, T X (k α n) ω ∂μ| < 1 / ((j : ℝ) + 1) * k α n :=
    ae_all_iff.mpr fun j => deviations h0 hi hp hd h (by positivity)
  obtain ⟨one, mean⟩ := stepOne h0 hi hd
  filter_upwards [one, dev] with ω a b
  have c : Tendsto (fun n => (T X (k α n) ω - ∫ ω, T X (k α n) ω ∂μ) / k α n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    filter_upwards [b j] with n hn
    have kp : (0 : ℝ) < k α n := by exact_mod_cast kPos h n
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos kp]
    exact ((div_lt_iff₀ kp).mpr hn).trans hj
  have s := ((a.comp (kTop h)).add c).add (mean.comp (kTop h))
  rw [zero_add, zero_add] at s
  refine s.congr fun n => ?_
  simp only [Function.comp_apply]
  ring

/-- Step 3 for variables that are not negative. -/
lemma nonneg (h0 : ∀ i ω, 0 ≤ X i ω) (hi : Integrable (X 0) μ)
    (hp : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, X i ω) / n) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  have all := ae_all_iff.mpr fun j : ℕ => stepTwo h0 hi hp hd (α := 1 + 1 / ((j : ℝ) + 1))
    (by have : 0 < 1 / ((j : ℝ) + 1) := by positivity
        linarith)
  filter_upwards [all] with ω hω
  refine allTimes (S := fun n => ∑ i ∈ range n, X i ω) (monotone_nat_of_le_succ fun n => ?_)
    (by simp) hω
  rw [sum_range_succ]
  linarith [h0 n ω]

/-- The strong law, for variables that are independent in pairs. -/
theorem pairwise (hi : Integrable (X 0) μ)
    (hp : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, X i ω) / n) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  have mp : Measurable fun x : ℝ => max x 0 := by fun_prop
  have mn : Measurable fun x : ℝ => max (-x) 0 := by fun_prop
  have a := nonneg (X := fun i ω => max (X i ω) 0) (fun _ _ => le_max_right _ _) hi.pos_part
    (fun i j h => (hp h).comp mp mp) (fun i => (hd i).comp mp)
  have b := nonneg (X := fun i ω => max (-X i ω) 0) (fun _ _ => le_max_right _ _) hi.neg_part
    (fun i j h => (hp h).comp mn mn) (fun i => (hd i).comp mn)
  have split (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total x 0 with h | h <;> simp [h]
  filter_upwards [a, b] with ω ha hb
  have c := ha.sub hb
  rw [← integral_sub hi.pos_part hi.neg_part] at c
  simp_rw [split, ← sub_div, ← sum_sub_distrib, split] at c
  exact c

/-- prob.martingales.strong-law.proof-by-truncation. Kolmogorov's strong law. -/
theorem strongLaw (hi : Integrable (X 0) μ) (hind : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, X i ω) / n) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) :=
  pairwise hi (fun _ _ h => hind.indepFun h) hd

end Arche.Lessons.Martingales.StrongLawTruncation
