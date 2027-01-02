import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
import Arche.Lessons.Next.N14Orbits.WatchedQuantity

/-! Numbers round a table, replaced by means of neighbours. The places are `ZMod n` with `n ≥ 1`. -/

namespace Arche.Lessons.Next.N14Orbits.RoundTable

open Filter Topology

variable {n : ℕ} [NeZero n]

/-- The rule of (a): the mean of the own number and that of the right neighbour. -/
noncomputable def A (y : ZMod n → ℝ) : ZMod n → ℝ := fun i => (y i + y (i + 1)) / 2

/-- The rule of (b): the mean of the numbers of both neighbours. -/
noncomputable def B (y : ZMod n → ℝ) : ZMod n → ℝ := fun i => (y (i - 1) + y (i + 1)) / 2

/-- The sum of the squares. -/
noncomputable def V (y : ZMod n → ℝ) : ℝ := ∑ i, y i ^ 2

/-- A sum round the table does not change if one begins `k` places later. -/
lemma sum_shift (f : ZMod n → ℝ) (k : ZMod n) : ∑ i, f (i + k) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight k) f

/-- Step 1: the sum does not change. -/
lemma A_sum (y : ZMod n → ℝ) : ∑ i, A y i = ∑ i, y i := by
  simp only [A]
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_shift y 1]; ring

/-- The identity for two numbers in Step 2. -/
lemma mean_sq (u v : ℝ) : ((u + v) / 2) ^ 2 = (u ^ 2 + v ^ 2) / 2 - (u - v) ^ 2 / 4 := by ring

/-- Step 2: the change of the sum of the squares. -/
lemma A_squares (y : ZMod n → ℝ) : V (A y) = V y - 1 / 4 * ∑ i, (y i - y (i + 1)) ^ 2 := by
  simp only [V, A, mean_sq]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_shift (fun i => y i ^ 2) 1]
  ring

/-- If all neighbours are equal, all numbers are equal. -/
lemma all_equal (y : ZMod n → ℝ) (h : ∀ i, y i = y (i + 1)) (i : ZMod n) : y i = y 0 := by
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective i
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← h, ih]

/-- Step 3: the vectors in `[-c, c]^n` with the sum `s`. -/
def box (n : ℕ) [NeZero n] (c s : ℝ) : Set (ZMod n → ℝ) :=
  {y | y ∈ Set.pi Set.univ (fun _ => Set.Icc (-c) c) ∧ ∑ i, y i = s}

lemma box_compact (c s : ℝ) : IsCompact (box n c s) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

lemma A_mem {c s : ℝ} {y : ZMod n → ℝ} (hy : y ∈ box n c s) : A y ∈ box n c s := by
  refine ⟨fun i _ => ?_, (A_sum y).trans hy.2⟩
  have h1 := hy.1 i trivial
  have h2 := hy.1 (i + 1) trivial
  simp only [Set.mem_Icc] at h1 h2
  simp only [A, Set.mem_Icc]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [NeZero n] in
lemma A_continuous : Continuous (A : (ZMod n → ℝ) → ZMod n → ℝ) :=
  continuous_pi fun i => ((continuous_apply i).add (continuous_apply (i + 1))).div_const 2

lemma V_continuous : Continuous (V : (ZMod n → ℝ) → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

/-- By Step 2 the sum of the squares falls unless all numbers are equal. -/
lemma falls (y : ZMod n → ℝ) (h : ¬ ∀ i, y i = y 0) : V (A y) < V y := by
  have : ∃ i, y i ≠ y (i + 1) := by
    by_contra h'
    push Not at h'
    exact h (all_equal y h')
  obtain ⟨i, hi⟩ := this
  have hpos : 0 < ∑ i, (y i - y (i + 1)) ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, by have := sub_ne_zero.mpr hi; positivity⟩
  rw [A_squares]; linarith

/-- Equal numbers are equal to the mean. -/
lemma eq_mean {y : ZMod n → ℝ} {s : ℝ} (hs : ∑ i, y i = s) (h : ∀ i, y i = y 0) :
    y = fun _ => s / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 : (n : ℝ) * y 0 = s := by
    rw [← hs, Finset.sum_congr rfl fun i _ => h i]; simp [ZMod.card]
  funext i
  rw [h i, ← h1]; field_simp

/-- Step 3: under the rule (a) the numbers converge to their mean. -/
lemma A_tendsto (x : ZMod n → ℝ) :
    Tendsto (fun k => A^[k] x) atTop (𝓝 fun _ => (∑ i, x i) / n) := by
  -- `c` is the greatest `|x i|`
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    ⟨(0 : ZMod n), Finset.mem_univ _⟩
  let K := box n |x j| (∑ i, x i)
  have hx : x ∈ K := ⟨fun i _ => abs_le.mp (hj i (Finset.mem_univ i)), rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp (box_compact _ _)
  let S : K → K := fun y => ⟨A y, A_mem y.2⟩
  have hS : Continuous S := (A_continuous.comp continuous_subtypeVal).subtype_mk _
  have hlt : ∀ y : K, S y ≠ y → V (S y : ZMod n → ℝ) < V (y : ZMod n → ℝ) := fun y hy =>
    falls _ fun h => hy (Subtype.ext (funext fun i => by
      change ((y : ZMod n → ℝ) i + (y : ZMod n → ℝ) (i + 1)) / 2 = _
      rw [h (i + 1), h i]; ring))
  have hle : ∀ y : K, V (S y : ZMod n → ℝ) ≤ V (y : ZMod n → ℝ) := fun y => by
    by_cases h : S y = y
    · rw [h]
    · exact (hlt y h).le
  have only : ∀ y : K, S y = y → (y : ZMod n → ℝ) = fun _ => (∑ i, x i) / n := fun y hy => by
    refine eq_mean y.2.2 ?_
    by_contra h
    have h1 : V (S y : ZMod n → ℝ) < V (y : ZMod n → ℝ) := falls _ h
    rw [hy] at h1
    exact lt_irrefl _ h1
  have hfin : ∀ c : ℝ, {y : K | S y = y ∧ V (y : ZMod n → ℝ) = c}.Finite := fun c =>
    Set.Subsingleton.finite fun y hy z hz =>
      Subtype.ext ((only y hy.1).trans (only z hz.1).symm)
  obtain ⟨p, hp, hlim⟩ := (WatchedQuantity.watched_quantity (V := fun y : K => V (y : ZMod n → ℝ)) hS
    (V_continuous.comp continuous_subtypeVal) hle ⟨x, hx⟩).2 inferInstance hlt hfin
  have orb : ∀ k, ((S^[k] ⟨x, hx⟩ : K) : ZMod n → ℝ) = A^[k] x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have := (continuous_subtypeVal.tendsto p).comp hlim
  rw [only p hp] at this
  exact this.congr orb

/-- In (b) the sum of the numbers is kept. -/
lemma B_sum (y : ZMod n → ℝ) : ∑ i, B y i = ∑ i, y i := by
  simp only [B, sub_eq_add_neg]
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_shift y (-1), sum_shift y 1]; ring

/-- In (b) the squares never grow. -/
lemma B_squares (y : ZMod n → ℝ) : V (B y) ≤ V y := by
  have h : V (B y) = V y - 1 / 4 * ∑ i, (y (i - 1) - y (i + 1)) ^ 2 := by
    simp only [V, B, mean_sq]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
      sum_shift (fun i => y i ^ 2) 1]
    simp only [sub_eq_add_neg]
    rw [sum_shift (fun i => y i ^ 2) (-1)]
    ring
  have h0 : 0 ≤ ∑ i, (y (i - 1) - y (i + 1)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h]; linarith

/-- The numbers `1, 0, 1, 0`. -/
def start : ZMod 4 → ℝ := (![1, 0, 1, 0] : Fin 4 → ℝ)

/-- The numbers `0, 1, 0, 1`. -/
def other : ZMod 4 → ℝ := (![0, 1, 0, 1] : Fin 4 → ℝ)

/-- Step 4: `1, 0, 1, 0` becomes `0, 1, 0, 1`. -/
lemma B_start : B start = other := by
  funext i
  change (start (i - 1) + start (i + 1)) / 2 = other i
  fin_cases i
  · change ((0 : ℝ) + 0) / 2 = 0; norm_num
  · change ((1 : ℝ) + 1) / 2 = 1; norm_num
  · change ((0 : ℝ) + 0) / 2 = 0; norm_num
  · change ((1 : ℝ) + 1) / 2 = 1; norm_num

/-- Step 4: `0, 1, 0, 1` becomes `1, 0, 1, 0`. -/
lemma B_other : B other = start := by
  funext i
  change (other (i - 1) + other (i + 1)) / 2 = start i
  fin_cases i
  · change ((1 : ℝ) + 1) / 2 = 1; norm_num
  · change ((0 : ℝ) + 0) / 2 = 0; norm_num
  · change ((1 : ℝ) + 1) / 2 = 1; norm_num
  · change ((0 : ℝ) + 0) / 2 = 0; norm_num

lemma V_start : V start = 2 := by
  change ∑ i : Fin 4, (![1, 0, 1, 0] : Fin 4 → ℝ) i ^ 2 = 2
  simp [Fin.sum_univ_four]; norm_num

lemma V_other : V other = 2 := by
  change ∑ i : Fin 4, (![0, 1, 0, 1] : Fin 4 → ℝ) i ^ 2 = 2
  simp [Fin.sum_univ_four]; norm_num

/-- After an even number of steps all is as before. -/
lemma B_even (k : ℕ) : B^[2 * k] start = start := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, B_start, B_other]

/-- The number of the first person does not converge. -/
lemma B_not_convergent (i : ZMod 4) : ¬ ∃ l, Tendsto (fun k => B^[k] start i) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have e : Tendsto (fun _ : ℕ => start i) atTop (𝓝 l) :=
    (hl.comp h2).congr fun k => by simp [B_even]
  have o : Tendsto (fun _ : ℕ => other i) atTop (𝓝 l) :=
    (hl.comp ((tendsto_add_atTop_nat 1).comp h2)).congr fun k => by
      simp [Function.iterate_succ_apply', B_even, B_start]
  have h : start i = other i :=
    (tendsto_nhds_unique tendsto_const_nhds e).trans (tendsto_nhds_unique tendsto_const_nhds o).symm
  fin_cases i
  · exact one_ne_zero (α := ℝ) h
  · exact zero_ne_one (α := ℝ) h
  · exact one_ne_zero (α := ℝ) h
  · exact zero_ne_one (α := ℝ) h

/-- `x.top.orbits.round-table.solution`. (a) with Steps 1 and 2, and (b) with the step that fails. -/
theorem round_table :
    (∀ (n : ℕ) [NeZero n] (x : ZMod n → ℝ),
      ∑ i, A x i = ∑ i, x i ∧
      V (A x) = V x - 1 / 4 * ∑ i, (x i - x (i + 1)) ^ 2 ∧
      ∀ i, Tendsto (fun k => A^[k] x i) atTop (𝓝 ((∑ j, x j) / n))) ∧
    (B start = other ∧ B other = start ∧ start ≠ other ∧ V (B start) = V start ∧
      ∀ i, ¬ ∃ l, Tendsto (fun k => B^[k] start i) atTop (𝓝 l)) ∧
    ∀ (n : ℕ) [NeZero n] (y : ZMod n → ℝ), ∑ i, B y i = ∑ i, y i ∧ V (B y) ≤ V y := by
  refine ⟨fun n _ x => ⟨A_sum x, A_squares x, fun i => ?_⟩,
    ⟨B_start, B_other, fun h => one_ne_zero (α := ℝ) (congrFun h 0), ?_, B_not_convergent⟩,
    fun n _ y => ⟨B_sum y, B_squares y⟩⟩
  · exact (tendsto_pi_nhds.mp (A_tendsto x)) i
  · rw [B_start, V_other, V_start]

end Arche.Lessons.Next.N14Orbits.RoundTable
