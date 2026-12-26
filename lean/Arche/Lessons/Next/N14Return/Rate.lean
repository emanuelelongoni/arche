import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! How near and how soon: the rate of return in the cube (`ana.recurrence.rate.proof`).

Steps 1 to 4 are proved for a map `T` of a space `X` whose points are placed in the cube by a
measurable map `φ`. For the theorem `X` is the cube itself and `φ` the inclusion. -/

namespace Arche.Lessons.Next.N14Return.Rate

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {d : ℕ}

/-- The cube `[0,1]^d` with the usual distance. -/
def cube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, y i ∈ Icc (0 : ℝ) 1}

/-! ### Step 1 -/

/-- Step 1. The points of `C` that are not back in `C` within `N` steps have at most the measure
`1/(N+1)`: their preimages at the times `0, …, N` are disjoint. -/
theorem wait [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {C : Set X}
    (hC : MeasurableSet C) (N : ℕ) :
    μ {x | x ∈ C ∧ ∀ n, 1 ≤ n → n ≤ N → T^[n] x ∉ C} ≤ ((N : ℝ≥0∞) + 1)⁻¹ := by
  set E := {x | x ∈ C ∧ ∀ n, 1 ≤ n → n ≤ N → T^[n] x ∉ C} with hE
  have hEm : MeasurableSet E := by
    have : E = C ∩ ⋂ n, ⋂ (_ : 1 ≤ n), ⋂ (_ : n ≤ N), (T^[n] ⁻¹' C)ᶜ := by
      ext x; simp [hE]
    rw [this]
    exact hC.inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => ((hT.measurable.iterate n) hC).compl)
  -- a point cannot visit `E` at two times `i < j ≤ N`
  have key : ∀ i j, i < j → j ≤ N → Disjoint (T^[i] ⁻¹' E) (T^[j] ⁻¹' E) := by
    intro i j hij hj
    rw [Set.disjoint_left]
    intro x hi hx
    refine hi.2 (j - i) (by omega) (by omega) ?_
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact hx.1
  have hdis : Set.PairwiseDisjoint (↑(Finset.range (N + 1))) fun i => T^[i] ⁻¹' E := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h (by omega)
    · exact (key j i h (by omega)).symm
  have hsum : ((N : ℝ≥0∞) + 1) * μ E ≤ 1 := by
    calc ((N : ℝ≥0∞) + 1) * μ E = ∑ i ∈ Finset.range (N + 1), μ (T^[i] ⁻¹' E) := by
          rw [Finset.sum_congr rfl fun i _ =>
            (hT.iterate i).measure_preimage hEm.nullMeasurableSet]
          simp
      _ = μ (⋃ i ∈ Finset.range (N + 1), T^[i] ⁻¹' E) :=
          (measure_biUnion_finset hdis fun i _ => (hT.measurable.iterate i) hEm).symm
      _ ≤ 1 := prob_le_one
  rw [mul_comm] at hsum
  exact ENNReal.le_inv_iff_mul_le.2 hsum

/-! ### The cells -/

/-- The number of the interval `[k/m,(k+1)/m)` that contains the coordinate; the last one is
closed. -/
noncomputable def cell (m : ℕ) (y : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i => min ⌊(m : ℝ) * y i⌋ (m - 1)

theorem measurable_cell (m : ℕ) : Measurable (cell m : EuclideanSpace ℝ (Fin d) → _) := by
  refine Measurable.of_eval fun i => Measurable.min ?_ measurable_const
  exact Int.measurable_floor.comp (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) => (m : ℝ) * y i)

theorem cell_mem {m : ℕ} (hm : 1 ≤ m) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ cube d) :
    cell m y ∈ Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) m := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨?_, ?_⟩
  · exact le_min (Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (hy i).1)) (by omega)
  · exact lt_of_le_of_lt (min_le_right _ _) (by omega)

/-- Each coordinate of a point lies in the closed interval of its cell. -/
theorem cell_bounds {m : ℕ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ cube d)
    (i : Fin d) : (cell m y i : ℝ) ≤ m * y i ∧ m * y i ≤ cell m y i + 1 := by
  have h1 : (cell m y i : ℝ) ≤ ⌊(m : ℝ) * y i⌋ := by exact_mod_cast min_le_left _ _
  refine ⟨h1.trans (Int.floor_le _), ?_⟩
  rcases min_choice ⌊(m : ℝ) * y i⌋ ((m : ℤ) - 1) with h | h
  · simp only [cell, h]; exact (Int.lt_floor_add_one _).le
  · simp only [cell, h]; push_cast
    nlinarith [(hy i).2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Two points of one cell have at most the distance `√d/m`. -/
theorem dist_of_cell {m : ℕ} (hm : 1 ≤ m) {y z : EuclideanSpace ℝ (Fin d)} (hy : y ∈ cube d)
    (hz : z ∈ cube d) (h : cell m y = cell m z) : dist y z ≤ √d / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : ∀ i, dist (y i) (z i) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
    intro i
    have h1 := cell_bounds (m := m) hy i
    have h2 := cell_bounds (m := m) hz i
    rw [← h] at h2
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    rw [Real.dist_eq, abs_le, ← neg_div, div_le_iff₀ hm0, le_div_iff₀ hm0]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  rw [EuclideanSpace.dist_eq]
  calc √(∑ i, dist (y i) (z i) ^ 2) ≤ √(∑ _i : Fin d, (1 / (m : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hc i)
    _ = √d / m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
        ring

/-! ### Step 2 -/

/-- The set `G_m`: the points that are in their own cell again within `K m^d` steps. -/
def Good (T : X → X) (φ : X → EuclideanSpace ℝ (Fin d)) (K m : ℕ) : Set X :=
  {x | ∃ n, 1 ≤ n ∧ n ≤ K * m ^ d ∧ cell m (φ (T^[n] x)) = cell m (φ x)}

theorem measurable_good {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ)
    (hT : Measurable T) (K m : ℕ) : MeasurableSet (Good T φ K m) := by
  have : Good T φ K m = ⋃ n, ⋃ (_ : 1 ≤ n), ⋃ (_ : n ≤ K * m ^ d),
      {x | cell m (φ (T^[n] x)) = cell m (φ x)} := by
    ext x; simp only [Good, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [this]
  have hc := (measurable_cell (d := d) m).comp hφ
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_eq_fun (hc.comp (hT.iterate n)) hc

/-- Step 2. At most the share `1/K` of the points is not in `G_m`. -/
theorem bad_le [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ) (hq : ∀ x, φ x ∈ cube d)
    {K m : ℕ} (hm : 1 ≤ m) : μ (Good T φ K m)ᶜ ≤ (K : ℝ≥0∞)⁻¹ := by
  classical
  set P := Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) m
  have hcard : P.card = m ^ d := by simp [P]
  let C (c : Fin d → ℤ) : Set X := {x | cell m (φ x) = c}
  have hC (c) : MeasurableSet (C c) :=
    ((measurable_cell m).comp hφ) (measurableSet_singleton c)
  -- the points outside `G_m`, cell by cell
  have hsub : (Good T φ K m)ᶜ ⊆
      ⋃ c ∈ P, {x | x ∈ C c ∧ ∀ n, 1 ≤ n → n ≤ K * m ^ d → T^[n] x ∉ C c} := by
    intro x hx
    refine mem_biUnion (cell_mem hm (hq x)) ⟨rfl, fun n h1 h2 h3 => hx ⟨n, h1, h2, h3⟩⟩
  have hM0 : ((m : ℝ≥0∞) ^ d) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : m ≠ 0))
  have hMt : ((m : ℝ≥0∞) ^ d) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
  calc μ (Good T φ K m)ᶜ
      ≤ ∑ c ∈ P, μ {x | x ∈ C c ∧ ∀ n, 1 ≤ n → n ≤ K * m ^ d → T^[n] x ∉ C c} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _c ∈ P, (((K * m ^ d : ℕ) : ℝ≥0∞) + 1)⁻¹ :=
        Finset.sum_le_sum fun c _ => wait hT (hC c) _
    _ ≤ ∑ _c ∈ P, ((K : ℝ≥0∞) * (m : ℝ≥0∞) ^ d)⁻¹ :=
        Finset.sum_le_sum fun c _ => ENNReal.inv_le_inv.2 (by push_cast; exact le_self_add)
    _ = (K : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow,
          ENNReal.mul_inv (Or.inr hMt) (Or.inr hM0), mul_comm, mul_assoc,
          ENNReal.inv_mul_cancel hM0 hMt, mul_one]

/-! ### Step 3 -/

/-- The set `G`: the points that belong to `G_m` for infinitely many `m`. -/
def Often (T : X → X) (φ : X → EuclideanSpace ℝ (Fin d)) (K : ℕ) : Set X :=
  ⋂ j : ℕ, ⋃ m, ⋃ (_ : j + 1 ≤ m), Good T φ K m

theorem measurable_often {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ)
    (hT : Measurable T) (K : ℕ) : MeasurableSet (Often T φ K) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
    measurable_good hφ hT K m

/-- Step 3. The unions decrease and each has at least the measure `1 - 1/K`; so has `G`. -/
theorem often_ge [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ) (hq : ∀ x, φ x ∈ cube d)
    (K : ℕ) : 1 - (K : ℝ≥0∞)⁻¹ ≤ μ (Often T φ K) := by
  have hanti : Antitone fun j : ℕ => ⋃ m, ⋃ (_ : j + 1 ≤ m), Good T φ K m := by
    intro j j' hj x hx
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨m, hm, h⟩ := hx
    exact ⟨m, by omega, h⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun j => (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
      measurable_good hφ hT.measurable K m).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  refine ge_of_tendsto' hlim fun j => ?_
  have h1 : 1 - (K : ℝ≥0∞)⁻¹ ≤ μ (Good T φ K (j + 1)) := by
    have h := prob_compl_eq_one_sub (μ := μ) (measurable_good hφ hT.measurable K (j + 1)).compl
    rw [compl_compl] at h
    rw [h]
    exact tsub_le_tsub_left (bad_le hT hφ hq (by omega)) 1
  exact h1.trans (measure_mono fun x hx => mem_iUnion₂.2 ⟨j + 1, le_rfl, hx⟩)

/-! ### Step 4 -/

/-- The bound of a cell in terms of the time: `1/m ≤ (K/n)^{1/d}` if `n ≤ K m^d`. -/
theorem side_le (hd : 1 ≤ d) {K m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : n ≤ K * m ^ d) :
    1 / (m : ℝ) ≤ ((K : ℝ) / n) ^ (1 / (d : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (n : ℝ) ≤ K * (m : ℝ) ^ d := by exact_mod_cast h
  have h1 : (1 / (m : ℝ)) ^ d ≤ (K : ℝ) / n := by
    rw [one_div, inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hn0]
    linarith
  calc 1 / (m : ℝ) = ((1 / (m : ℝ)) ^ d) ^ ((d : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
    _ ≤ ((K : ℝ) / n) ^ ((d : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = _ := by rw [one_div]

omit [MeasurableSpace X] in
/-- Step 4. Every point of `G` comes back at the rate of (a) infinitely often. -/
theorem often_near (hd : 1 ≤ d) {φ : X → EuclideanSpace ℝ (Fin d)} (hq : ∀ x, φ x ∈ cube d)
    (hi : Function.Injective φ) {K : ℕ} {x : X} (hx : x ∈ Often T φ K) :
    {n : ℕ | 1 ≤ n ∧
      dist (φ (T^[n] x)) (φ x) ≤ √d * ((K : ℝ) / n) ^ (1 / (d : ℝ))}.Infinite := by
  set S := {n : ℕ | 1 ≤ n ∧
      dist (φ (T^[n] x)) (φ x) ≤ √d * ((K : ℝ) / n) ^ (1 / (d : ℝ))}
  -- for each `j` a size `m j > j` of the cells and a time `t j`
  have hex : ∀ j : ℕ, ∃ m n : ℕ, j + 1 ≤ m ∧ 1 ≤ n ∧ n ≤ K * m ^ d ∧
      cell m (φ (T^[n] x)) = cell m (φ x) := by
    intro j
    obtain ⟨m, hm, n, h⟩ := mem_iUnion₂.1 (mem_iInter.1 hx j)
    exact ⟨m, n, hm, h⟩
  choose m t hm ht hle hcell using hex
  have hdist (j) : dist (φ (T^[t j] x)) (φ x) ≤ √d / m j :=
    dist_of_cell (by have := hm j; omega) (hq _) (hq _) (hcell j)
  have hS (j) : t j ∈ S := by
    refine ⟨ht j, (hdist j).trans ?_⟩
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (side_le hd (by have := hm j; omega) (ht j) (hle j)) (Real.sqrt_nonneg _)
  by_cases hb : (range t).Infinite
  · -- the times are not bounded
    exact hb.mono (range_subset_iff.2 hS)
  · -- one time `n` occurs for infinitely many sizes
    obtain ⟨n, -, hn⟩ : ∃ n ∈ range t, (t ⁻¹' {n}).Infinite := by
      by_contra hcon
      push Not at hcon
      have : (t ⁻¹' range t).Finite :=
        (Set.not_infinite.1 hb).preimage' fun n hn => hcon n hn
      rw [preimage_range] at this
      exact infinite_univ this
    have hn1 : 1 ≤ n := by
      obtain ⟨j, hj⟩ := hn.nonempty
      exact (show t j = n from hj) ▸ ht j
    have hzero : dist (φ (T^[n] x)) (φ x) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
      obtain ⟨j0, hj0⟩ := exists_nat_gt (√d / ε)
      obtain ⟨j, hj, hjj⟩ := hn.exists_gt j0
      have h1 := hdist j
      rw [show t j = n from hj] at h1
      have h2 : (j0 : ℝ) < m j := by exact_mod_cast (by have := hm j; omega : j0 < m j)
      have h3 : (0 : ℝ) < m j := (Nat.cast_nonneg j0).trans_lt h2
      rw [zero_add]
      refine h1.trans ((div_le_iff₀ h3).2 ?_)
      have := (div_lt_iff₀ hε).1 (hj0.trans h2)
      linarith
    -- so `x` is periodic, and all multiples of `n` belong to the set
    have hper : T^[n] x = x := hi (dist_eq_zero.1 hzero)
    refine infinite_of_injective_forall_mem (f := fun k : ℕ => (k + 1) * n) ?_ fun k => ?_
    · intro a b hab
      have := Nat.eq_of_mul_eq_mul_right hn1 hab
      omega
    · refine ⟨Nat.mul_pos k.succ_pos hn1, ?_⟩
      rw [mul_comm, Function.iterate_mul, Function.iterate_fixed hper, dist_self]
      positivity

/-! ### The theorem -/

/-- Step 5, for a space that is placed in the cube: almost every point has a constant `C`. -/
theorem step5 [IsProbabilityMeasure μ] (hd : 1 ≤ d) (hT : MeasurePreserving T μ μ)
    {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ) (hq : ∀ x, φ x ∈ cube d)
    (hi : Function.Injective φ) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, {n : ℕ | 1 ≤ n ∧
      dist (φ (T^[n] x)) (φ x) ≤ C * (n : ℝ) ^ (-(1 / (d : ℝ)))}.Infinite := by
  rw [ae_iff]
  set B := {x | ¬ ∃ C : ℝ, {n : ℕ | 1 ≤ n ∧
      dist (φ (T^[n] x)) (φ x) ≤ C * (n : ℝ) ^ (-(1 / (d : ℝ)))}.Infinite}
  -- the exceptions lie outside the set `G` of every `K`
  have hsub (K : ℕ) : B ⊆ (Often T φ K)ᶜ := by
    intro x hx hG
    refine hx ⟨√d * (K : ℝ) ^ (1 / (d : ℝ)), (often_near hd hq hi hG).mono ?_⟩
    rintro n ⟨h1, h2⟩
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
    ring
  have hle (K : ℕ) (hK : 1 ≤ K) : μ B ≤ (K : ℝ≥0∞)⁻¹ := by
    refine (measure_mono (hsub K)).trans ?_
    rw [prob_compl_eq_one_sub (measurable_often hφ hT.measurable K)]
    have hK1 : (K : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast hK)
    exact (tsub_le_tsub_left (often_ge hT hφ hq K) 1).trans
      (ENNReal.sub_sub_cancel ENNReal.one_ne_top hK1).le
  refine le_antisymm (ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero ?_) bot_le
  exact Filter.eventually_atTop.2 ⟨1, hle⟩

/-- `ana.recurrence.rate.proof`. Let `μ` be a measure on the Borel sets of `X = [0,1]^d` with
`μ X = 1` and let `T` preserve `μ`.
(a) For an integer `K ≥ 1` the points with `|T^n x - x| ≤ √d (K/n)^{1/d}` for infinitely many `n`
contain a measurable set of measure at least `1 - 1/K`.
(b) Almost every `x` has a number `C` with `|T^n x - x| ≤ C n^{-1/d}` for infinitely many `n`. -/
theorem rate (hd : 1 ≤ d) (μ : Measure (cube d)) (hμ : μ univ = 1) {T : cube d → cube d}
    (hT : MeasurePreserving T μ μ) :
    (∀ K : ℕ, 1 ≤ K → ∃ G : Set (cube d), MeasurableSet G ∧ 1 - 1 / (K : ℝ) ≤ μ.real G ∧
      ∀ x ∈ G, {n : ℕ | 1 ≤ n ∧
        dist (T^[n] x : EuclideanSpace ℝ (Fin d)) x
          ≤ √d * ((K : ℝ) / n) ^ (1 / (d : ℝ))}.Infinite) ∧
    ∀ᵐ x ∂μ, ∃ C : ℝ, {n : ℕ | 1 ≤ n ∧
      dist (T^[n] x : EuclideanSpace ℝ (Fin d)) x ≤ C * (n : ℝ) ^ (-(1 / (d : ℝ)))}.Infinite := by
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  have hφ : Measurable (Subtype.val : cube d → EuclideanSpace ℝ (Fin d)) := measurable_subtypeVal
  have hq : ∀ x : cube d, (x : EuclideanSpace ℝ (Fin d)) ∈ cube d := fun x => x.2
  refine ⟨fun K hK => ⟨Often T Subtype.val K, measurable_often hφ hT.measurable K, ?_,
    fun x hx => often_near hd hq Subtype.val_injective hx⟩,
    step5 hd hT hφ hq Subtype.val_injective⟩
  have h := ENNReal.toReal_mono (measure_ne_top μ _) (often_ge hT hφ hq K)
  rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.2 (by exact_mod_cast hK)) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  rw [one_div]
  exact h

end Arche.Lessons.Next.N14Return.Rate
