import Arche.Drills.Items.OverTheEdge
import Arche.Lessons.SecondProofs.Rearrangement
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.ana.exchange.double-sum.coins-and-debts`. A table is a
map `a : ℕ → ℕ → ℝ`; `a j k` is the entry in row `j` and column `k`, for `j, k = 1, 2, 3, …`, and
the numbers `a 0 k` and `a j 0` play no part. The partial sum `S a n = a 1 + … + a n`, `ValueIs`,
`HasValue` and `PassesEveryBound` are those of the drills `OverTheEdge`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.CoinsAndDebts

open Filter Topology Finset
open Arche.Drills.Items.OverTheEdge (S ValueIs HasValue PassesEveryBound S_succ S_eq hasValue_iff
  harmonic_passes passes_iff passes_of_le)

/-- Rows first gives `s`: every row has a value, and the values of the rows have the sum `s`. -/
def RowsFirst (a : ℕ → ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ j ≥ 1, ValueIs (a j) (r j)) ∧ ValueIs r s

/-- Columns first gives `s`: rows first gives `s` for the table with rows and columns exchanged. -/
def ColumnsFirst (a : ℕ → ℕ → ℝ) (s : ℝ) : Prop := RowsFirst (fun k j => a j k) s

/-- The places of a table: the pairs `(j, k)` with `j, k ≥ 1`. -/
abbrev Place : Type := {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2}

/-- The entries, visited in the order `σ`, have the sum `s`. An order of all places is a bijection
`σ` from `0, 1, 2, …` to the places. -/
def ValueAlong (a : ℕ → ℕ → ℝ) (σ : ℕ ≃ Place) (s : ℝ) : Prop :=
  Tendsto (fun n => ∑ i ∈ range n, a (σ i).1.1 (σ i).1.2) atTop (𝓝 s)

/-- Every order of adding all the entries gives one and the same value. -/
def OneTotal (a : ℕ → ℕ → ℝ) : Prop := ∃ s, ∀ σ, ValueAlong a σ s

/-! ### Tools -/

theorem value_unique {a : ℕ → ℝ} {s t : ℝ} (h : ValueIs a s) (h' : ValueIs a t) : s = t :=
  tendsto_nhds_unique h h'

theorem value_congr {a b : ℕ → ℝ} {s : ℝ} (h : ∀ n ≥ 1, a n = b n) (ha : ValueIs a s) :
    ValueIs b s :=
  ha.congr fun _ => sum_congr rfl fun i hi => h i (mem_Icc.1 hi).1

theorem rowsFirst_unique {a : ℕ → ℕ → ℝ} {s t : ℝ} (h : RowsFirst a s) (h' : RowsFirst a t) :
    s = t := by
  obtain ⟨r, hr, hs⟩ := h
  obtain ⟨r', hr', ht⟩ := h'
  exact value_unique (value_congr (fun j hj => value_unique (hr j hj) (hr' j hj)) hs) ht

/-- A sum whose partial sums are `s` from some place on. -/
theorem value_of_eventually {a : ℕ → ℝ} {s : ℝ} (N : ℕ) (h : ∀ n ≥ N, S a n = s) : ValueIs a s :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => (h n hn).symm)

theorem value_of_hasSum {a : ℕ → ℝ} {s : ℝ} (h : HasSum (fun i => a (i + 1)) s) : ValueIs a s :=
  h.tendsto_sum_nat.congr fun n => (S_eq a n).symm

theorem value_of_hasSum₀ {a : ℕ → ℝ} {s : ℝ} (h : HasSum a s) (h0 : a 0 = 0) : ValueIs a s := by
  refine value_of_hasSum ?_
  have := (hasSum_nat_add_iff' 1).2 h
  simpa [h0] using this

theorem hasSum_of_value {a : ℕ → ℝ} {s : ℝ} (h0 : ∀ n ≥ 1, 0 ≤ a n) (h : ValueIs a s) :
    HasSum (fun i => a (i + 1)) s :=
  (hasSum_iff_tendsto_nat_of_nonneg (fun i => h0 _ (by omega)) s).2
    (h.congr fun n => S_eq a n)

theorem value_mul {a : ℕ → ℝ} {s : ℝ} (c : ℝ) (h : ValueIs a s) :
    ValueIs (fun n => c * a n) (c * s) :=
  (h.const_mul c).congr fun n => by rw [S, S, mul_sum]

/-- The places, numbered by all pairs of natural numbers. -/
def places : ℕ × ℕ ≃ Place where
  toFun p := ⟨(p.1 + 1, p.2 + 1), by omega, by omega⟩
  invFun p := (p.1.1 - 1, p.1.2 - 1)
  left_inv p := by simp
  right_inv p := by
    obtain ⟨⟨j, k⟩, hj, hk⟩ := p
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at hj hk ⊢
    omega

/-- If the entries have the sum `s` in the sense of finite sets of places, every order gives `s`,
and rows first and columns first give `s` too. -/
theorem all_orders {a : ℕ → ℕ → ℝ} {s : ℝ}
    (h : HasSum (fun p : ℕ × ℕ => a (p.1 + 1) (p.2 + 1)) s) :
    (∀ σ, ValueAlong a σ s) ∧ RowsFirst a s ∧ ColumnsFirst a s := by
  have rows : ∀ {b : ℕ → ℕ → ℝ}, HasSum (fun p : ℕ × ℕ => b (p.1 + 1) (p.2 + 1)) s →
      RowsFirst b s := fun {b} hb => by
    refine ⟨fun j => ∑' k, b j (k + 1), fun j hj => ?_, value_of_hasSum
      (hb.prod_fiberwise fun j => (hb.summable.prod_factor j).hasSum)⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact value_of_hasSum (hb.summable.prod_factor i).hasSum
  refine ⟨fun σ => ?_, rows h, rows ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 h)⟩
  have h1 : HasSum (fun p : Place => a p.1.1 p.1.2) s := places.hasSum_iff.1 h
  exact (σ.hasSum_iff.2 h1).tendsto_sum_nat

/-- If the finite sums of the sizes are not bounded, some order has no value: either a first order
has none, or, by Riemann's theorem, it can be changed into one that passes every bound. -/
theorem some_order_fails {a : ℕ → ℕ → ℝ} (h : ¬ Summable fun p : Place => |a p.1.1 p.1.2|) :
    ∃ σ : ℕ ≃ Place, ¬ ∃ s, ValueAlong a σ s := by
  let e : ℕ ≃ Place := Nat.pairEquiv.symm.trans places
  by_cases hc : ∃ s, ValueAlong a e s
  · have hd : ¬ Summable fun n => |a (e n).1.1 (e n).1.2| := fun hs =>
      h ((e.summable_iff (f := fun p : Place => |a p.1.1 p.1.2|)).1 hs)
    obtain ⟨-, ⟨π, hπ⟩, -⟩ := Arche.Lessons.SecondProofs.Rearrangement.rearrangement
      (fun n => a (e n).1.1 (e n).1.2) hc hd
    exact ⟨π.trans e, fun ⟨s, hs⟩ => not_tendsto_nhds_of_tendsto_atTop hπ s hs⟩
  · exact ⟨e, hc⟩

/-! ### One total -/

/-- The table with `1` in every place `(j, j)`, `-1` in every place `(j, j + 2)`, and `0`
elsewhere. -/
def two (j k : ℕ) : ℝ := if k = j then 1 else if k = j + 2 then -1 else 0

theorem two_eq (j k : ℕ) : two j k = (if k = j then 1 else 0) - (if k = j + 2 then 1 else 0) := by
  rw [two]
  split_ifs with h h'
  · omega
  all_goals norm_num

theorem two_row {j : ℕ} (hj : 1 ≤ j) : ValueIs (two j) 0 :=
  value_of_eventually (j + 2) fun n hn => by
    simp only [S, two_eq, sum_sub_distrib, sum_ite_eq', mem_Icc]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), sub_self]

theorem two_column {k : ℕ} (hk : 1 ≤ k) :
    ValueIs (fun j => two j k) (if k ≤ 2 then 1 else 0) :=
  value_of_eventually k fun n hn => by
    have e : ∀ j ∈ Icc 1 n, two j k =
        (if j = k then 1 else 0) - (if j = k - 2 then if 3 ≤ k then 1 else 0 else 0) := by
      intro j hj
      have := (mem_Icc.1 hj).1
      rw [two_eq]
      congr 1
      · simp only [eq_comm]
      · split_ifs <;> first | rfl | omega
    rw [S, sum_congr rfl e]
    simp only [sum_sub_distrib, sum_ite_eq', mem_Icc]
    split_ifs <;> first | omega | norm_num

/-- `two-totals`: rows first gives 0 and nothing else, columns first gives 2 and nothing else.
The row sums and the column sums of the explanation follow. -/
theorem two_totals :
    (∀ s, RowsFirst two s ↔ s = 0) ∧ (∀ s, ColumnsFirst two s ↔ s = 2) ∧
    -- the table is the one of the question
    ((∀ j, two j j = 1) ∧ (∀ j, two j (j + 2) = -1) ∧
      ∀ j k, k ≠ j → k ≠ j + 2 → two j k = 0) ∧
    -- all row sums are 0
    (∀ j ≥ 1, ValueIs (two j) 0) ∧
    -- in the columns 1 and 2 stands only a 1
    (∀ k, k = 1 ∨ k = 2 → ∀ j ≥ 1, two j k = if j = k then 1 else 0) ∧
    -- the column sums are 1, 1, 0, 0, …
    (ValueIs (fun j => two j 1) 1 ∧ ValueIs (fun j => two j 2) 1 ∧
      ∀ k ≥ 3, ValueIs (fun j => two j k) 0) := by
  have rows : RowsFirst two 0 :=
    ⟨fun _ => 0, fun j hj => two_row hj, value_of_eventually 0 fun n _ => sum_const_zero⟩
  have cols : ColumnsFirst two 2 := by
    refine ⟨_, fun k hk => two_column hk, value_of_eventually 2 fun n hn => ?_⟩
    have : (Icc 1 n).filter (· ≤ 2) = {1, 2} := by
      ext k; simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]; omega
    rw [S, ← sum_filter, this]
    norm_num
  refine ⟨fun s => ⟨fun h => rowsFirst_unique h rows, fun h => h ▸ rows⟩,
    fun s => ⟨fun h => rowsFirst_unique h cols, fun h => h ▸ cols⟩,
    ⟨fun j => by simp [two], fun j => by simp [two], fun j k h h' => by simp [two, h, h']⟩,
    fun j => two_row, ?_, ?_, ?_, ?_⟩
  · intro k hk j hj
    rw [two]
    split_ifs <;> first | rfl | omega
  · simpa using two_column le_rfl
  · simpa using two_column one_le_two
  · intro k hk
    simpa [show ¬ k ≤ 2 by omega] using two_column (show 1 ≤ k by omega)

theorem hasSum_half : HasSum (fun i : ℕ => 1 / (2 : ℝ) ^ (i + 1)) 1 := by
  have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 2)
  norm_num at this
  refine this.congr_fun fun i => ?_
  rw [one_div_pow, pow_succ']; field_simp

theorem hasSum_squares : HasSum (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) ^ 2)
    (∑' i : ℕ, 1 / ((i + 1 : ℕ) : ℝ) ^ 2) :=
  ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
    (Real.summable_one_div_nat_pow.2 (by norm_num))).hasSum

theorem abs_sign (n : ℕ) : |(-1 : ℝ) ^ n| = 1 := by simp

/-- The first table of `one-total-or-not`: `1/2^(j + k)`. -/
noncomputable def halves (j k : ℕ) : ℝ := 1 / 2 ^ (j + k)

/-- The second table: `(-1)^(j + k)`. -/
def signs (j k : ℕ) : ℝ := (-1) ^ (j + k)

/-- The third table: `(-1)^(j + k)/(j²k²)`. -/
noncomputable def squares (j k : ℕ) : ℝ := (-1) ^ (j + k) / ((j : ℝ) ^ 2 * (k : ℝ) ^ 2)

/-- The fourth table: `(-1)^(j + k)/(j + k)`. -/
noncomputable def sums (j k : ℕ) : ℝ := (-1) ^ (j + k) / ((j : ℝ) + k)

theorem halves_hasSum : HasSum (fun p : ℕ × ℕ => halves (p.1 + 1) (p.2 + 1)) 1 := by
  have h0 : ∀ i : ℕ, 0 ≤ 1 / (2 : ℝ) ^ (i + 1) := fun i => by positivity
  have hs := Summable.mul_of_nonneg (f := fun i : ℕ => 1 / (2 : ℝ) ^ (i + 1))
    (g := fun i : ℕ => 1 / (2 : ℝ) ^ (i + 1)) hasSum_half.summable hasSum_half.summable h0 h0
  have h := hs.hasSum
  have hr := h.prod_fiberwise fun j => hasSum_half.mul_left (1 / (2 : ℝ) ^ (j + 1))
  simp only [mul_one] at hr
  rw [hr.unique hasSum_half] at h
  refine h.congr_fun fun p => ?_
  rw [halves, pow_add _ (p.1 + 1), one_div_mul_one_div]

theorem abs_squares (j k : ℕ) : |squares j k| = 1 / (j : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) := by
  rw [squares, abs_div, abs_sign, abs_of_nonneg (by positivity), one_div_mul_one_div]

theorem squares_summable : Summable fun p : ℕ × ℕ => squares (p.1 + 1) (p.2 + 1) :=
  Summable.of_abs <| (hasSum_squares.summable.mul_of_nonneg hasSum_squares.summable
    (fun _ => by positivity) fun _ => by positivity).congr fun p => (abs_squares _ _).symm

theorem signs_fail (σ : ℕ ≃ Place) : ¬ ∃ s, ValueAlong signs σ s := by
  rintro ⟨s, hs⟩
  have h1 := ((tendsto_add_atTop_iff_nat 1).2 hs).sub hs
  simp only [sum_range_succ, add_sub_cancel_left, sub_self] at h1
  have h2 := h1.abs
  simp only [signs, abs_sign, abs_zero] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

theorem sums_size (k : ℕ) : |sums 1 k| = 1 / ((k : ℝ) + 1) := by
  rw [sums, abs_div, abs_sign, abs_of_nonneg (by positivity), Nat.cast_one, add_comm]

theorem sums_pass : PassesEveryBound (fun k => |sums 1 k|) := by
  refine passes_of_le (c := 1 / 2) (by norm_num) (fun n hn => ?_) harmonic_passes
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sums_size, one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem sums_fail : ∃ σ, ¬ ∃ s, ValueAlong sums σ s := by
  refine some_order_fails fun h => ?_
  have h1 := (places.summable_iff.2 h).prod_factor 0
  exact (passes_iff fun n _ => abs_nonneg _).1 sums_pass
    ((hasValue_iff fun n _ => abs_nonneg _).2 h1)

/-- `one-total-or-not`: for the first and the third table every order gives one and the same value,
for the second and the fourth this is false. The reasons of the explanation and the notes follow, but for
one: the order that the explanation builds for the last table is not used. That there is an order without
a value follows here from the sizes in the first row, by a theorem on rearrangements. -/
theorem one_total_or_not :
    OneTotal halves ∧ ¬ OneTotal signs ∧ OneTotal squares ∧ ¬ OneTotal sums ∧
    -- first table: the row j is worth 1/2^j, and all rows, all columns and every order give 1
    ((∀ j, ValueIs (halves j) (1 / 2 ^ j)) ∧ ValueIs (fun j => 1 / 2 ^ j) 1 ∧
      RowsFirst halves 1 ∧ ColumnsFirst halves 1 ∧ ∀ σ, ValueAlong halves σ 1) ∧
    -- third table: the sizes have the row sums C/j², with C = 1 + 1/4 + 1/9 + …, and together C²
    (∃ C, ValueIs (fun n => 1 / (n : ℝ) ^ 2) C ∧
      (∀ j : ℕ, ValueIs (fun k => |squares j k|) (C / (j : ℝ) ^ 2)) ∧
      ValueIs (fun j => C / (j : ℝ) ^ 2) (C ^ 2)) ∧
    -- rows first and columns first give the value of every order
    (∃ s, (∀ σ, ValueAlong squares σ s) ∧ RowsFirst squares s ∧ ColumnsFirst squares s) ∧
    -- second table: the entry is 1 in infinitely many places, and no order at all has a value
    (Set.Infinite {p : Place | signs p.1.1 p.1.2 = 1} ∧ ∀ σ, ¬ ∃ s, ValueAlong signs σ s) ∧
    -- fourth table: the sizes in the first row are 1/2, 1/3, 1/4, …, their sum passes every bound,
    -- and some order has no value
    ((∀ k : ℕ, |sums 1 k| = 1 / ((k : ℝ) + 1)) ∧ PassesEveryBound (fun k => |sums 1 k|) ∧
      ∃ σ, ¬ ∃ s, ValueAlong sums σ s) := by
  have first := all_orders halves_hasSum
  have third := all_orders squares_summable.hasSum
  have half : ValueIs (fun n => 1 / (2 : ℝ) ^ n) 1 := value_of_hasSum hasSum_half
  have sq : ValueIs (fun n => 1 / (n : ℝ) ^ 2) (∑' i : ℕ, 1 / ((i + 1 : ℕ) : ℝ) ^ 2) :=
    value_of_hasSum hasSum_squares
  refine ⟨⟨1, first.1⟩,
    fun ⟨s, h⟩ => signs_fail (Nat.pairEquiv.symm.trans places) ⟨s, h _⟩,
    ⟨_, third.1⟩, fun ⟨s, h⟩ => let ⟨σ, hσ⟩ := sums_fail; hσ ⟨s, h σ⟩,
    ⟨fun j => ?_, half, first.2.1, first.2.2, first.1⟩,
    ⟨_, sq, fun j => ?_, ?_⟩, ⟨_, third⟩, ⟨?_, signs_fail⟩, sums_size, sums_pass, sums_fail⟩
  · have h := value_mul (1 / 2 ^ j) half
    rw [mul_one] at h
    exact value_congr (fun k _ => by rw [halves, pow_add, one_div_mul_one_div]) h
  · have h := value_mul (1 / (j : ℝ) ^ 2) sq
    rw [one_div_mul_eq_div] at h
    exact value_congr (fun k _ => (abs_squares j k).symm) h
  · have h := value_mul (∑' i : ℕ, 1 / ((i + 1 : ℕ) : ℝ) ^ 2) sq
    rw [← _root_.sq] at h
    exact value_congr (fun k _ => mul_one_div _ _) h
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (⟨(n + 1, n + 1), by omega, by omega⟩ : Place)) (fun m n h => ?_)
      fun n => ?_
    · simpa using h
    · exact Even.neg_one_pow ⟨n + 1, rfl⟩

/-! ### The other way round -/

/-- The part of a geometric sum from the place `k` on. -/
theorem hasSum_from {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (k : ℕ) :
    HasSum (fun n => if k ≤ n then q ^ n else 0) (q ^ k * (1 - q)⁻¹) := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (q ^ k)
  refine ((add_left_injective k).hasSum_iff fun n hn => ?_).1 (h.congr_fun fun n => ?_)
  · refine ite_eq_right fun hk => hn ⟨n - k, ?_⟩
    exact Nat.sub_add_cancel hk
  · simp [pow_add, mul_comm]

/-- `turn-it`: the first sum has the value 6 and the second the value 4, and no other. The
staircases of the explanation follow. -/
theorem turn_it :
    (∀ s, ValueIs (fun n => n * (2 / 3 : ℝ) ^ n) s ↔ s = 6) ∧
    (∀ s, ValueIs (fun n => n / (2 : ℝ) ^ (n - 1)) s ↔ s = 4) ∧
    -- first sum: (2/3)^n in the places k ≤ n of the row n
    ((∀ n : ℕ, ValueIs (fun k => if k ≤ n then (2 / 3 : ℝ) ^ n else 0) (n * (2 / 3) ^ n)) ∧
      (∀ k ≥ 1, ValueIs (fun n => if k ≤ n then (2 / 3 : ℝ) ^ n else 0) (3 * (2 / 3) ^ k)) ∧
      ValueIs (fun k => (2 / 3 : ℝ) ^ k) 2 ∧ ValueIs (fun k => 3 * (2 / 3 : ℝ) ^ k) 6) ∧
    -- second sum, rows and columns numbered from 0: 1/2^n in the places k ≤ n of the row n;
    -- the columns give 2, 1, 1/2, …, together 4
    ((∀ n : ℕ, HasSum (fun k => if k ≤ n then 1 / (2 : ℝ) ^ n else 0) ((n + 1) / 2 ^ n)) ∧
      (∀ k : ℕ, HasSum (fun n => if k ≤ n then 1 / (2 : ℝ) ^ n else 0) (2 / 2 ^ k)) ∧
      HasSum (fun k : ℕ => 2 / (2 : ℝ) ^ k) 4 ∧ HasSum (fun n : ℕ => ((n : ℝ) + 1) / 2 ^ n) 4) := by
  have a : ValueIs (fun n => n * (2 / 3 : ℝ) ^ n) 6 := by
    refine value_of_hasSum₀ ?_ (by simp)
    have := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
    norm_num at this ⊢
    exact this
  have half : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2) ^ n) 2 := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    norm_num at this ⊢
    exact this
  have b : HasSum (fun n : ℕ => ((n : ℝ) + 1) / 2 ^ n) 4 := by
    have := half.add hasSum_geometric_two
    norm_num at this
    refine this.congr_fun fun n => ?_
    rw [one_div_pow, add_div, mul_one_div]
  have b' : ValueIs (fun n => n / (2 : ℝ) ^ (n - 1)) 4 :=
    value_of_hasSum (by simpa using b)
  have two : ValueIs (fun k => (2 / 3 : ℝ) ^ k) 2 := by
    refine value_of_hasSum ?_
    have := (hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (2 / 3)
    norm_num at this
    exact this.congr_fun fun n => by rw [pow_succ, mul_comm]
  refine ⟨fun s => ⟨fun h => value_unique h a, fun h => h ▸ a⟩,
    fun s => ⟨fun h => value_unique h b', fun h => h ▸ b'⟩,
    ⟨fun n => value_of_eventually n fun N hN => ?_, fun k hk => value_of_hasSum₀ ?_ ?_, two, ?_⟩,
    fun n => ?_, fun k => ?_, ?_, b⟩
  · have : (Icc 1 N).filter (· ≤ n) = Icc 1 n := by
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [S, ← sum_filter, this]
    simp
  · have := hasSum_from (q := 2 / 3) (by norm_num) (by norm_num) k
    norm_num at this ⊢
    rwa [mul_comm]
  · exact ite_eq_right (by omega)
  · have := value_mul 3 two
    norm_num at this ⊢
    exact this
  · have : HasSum (fun k => if k ≤ n then 1 / (2 : ℝ) ^ n else 0)
        (∑ k ∈ range (n + 1), if k ≤ n then 1 / (2 : ℝ) ^ n else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right fun h => hk (mem_range.2 (by omega))
    have e : (∑ k ∈ range (n + 1), if k ≤ n then 1 / (2 : ℝ) ^ n else 0) = (n + 1) / 2 ^ n := by
      rw [sum_congr rfl fun k hk => ite_eq_left (show k ≤ n by have := mem_range.1 hk; omega)]
      simp [div_eq_mul_inv]
    rwa [e] at this
  · have := hasSum_from (q := 1 / 2) (by norm_num) (by norm_num) k
    rw [show (1 / 2 : ℝ) ^ k * (1 - 1 / 2)⁻¹ = 2 / 2 ^ k by
      rw [one_div_pow]; norm_num; ring] at this
    simpa only [one_div_pow] using this
  · have := hasSum_geometric_two.mul_left 2
    norm_num at this
    exact this.congr_fun fun n => by rw [one_div_pow, mul_one_div]

/-- A table without negative entries that has the total `R` rows first has it in the sense of finite
sets of places. -/
theorem hasSum_of_rows {a : ℕ → ℕ → ℝ} {R : ℝ} (h0 : ∀ j ≥ 1, ∀ k ≥ 1, 0 ≤ a j k)
    (h : RowsFirst a R) : HasSum (fun p : ℕ × ℕ => a (p.1 + 1) (p.2 + 1)) R := by
  obtain ⟨r, hr, hR⟩ := h
  have hrow : ∀ j, HasSum (fun k => a (j + 1) (k + 1)) (r (j + 1)) := fun j =>
    hasSum_of_value (h0 _ (by omega)) (hr _ (by omega))
  have hpos : ∀ j ≥ 1, 0 ≤ r j := fun j hj => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (hrow i).nonneg fun k => h0 _ (by omega) _ (by omega)
  have hall := hasSum_of_value hpos hR
  have hs : Summable fun p : ℕ × ℕ => a (p.1 + 1) (p.2 + 1) :=
    (summable_prod_of_nonneg fun p => h0 _ (by omega) _ (by omega)).2
      ⟨fun j => (hrow j).summable, hall.summable.congr fun j => ((hrow j).tsum_eq).symm⟩
  have := hs.hasSum
  rwa [(this.prod_fiberwise hrow).unique hall] at this

/-- `no-entry-negative`: yes. If no entry is negative, every row has a finite sum and the row sums
add up to 5, then every column has a finite sum, and the column sums add up to 5. The same holds for
every total `R`, with the bound of the explanation: finitely many entries are together at most `R`.
There are such tables. -/
theorem no_entry_negative :
    (∀ a : ℕ → ℕ → ℝ, (∀ j ≥ 1, ∀ k ≥ 1, 0 ≤ a j k) → RowsFirst a 5 →
      (∀ k ≥ 1, HasValue fun j => a j k) ∧ ColumnsFirst a 5) ∧
    (∀ (a : ℕ → ℕ → ℝ) (R : ℝ), (∀ j ≥ 1, ∀ k ≥ 1, 0 ≤ a j k) → RowsFirst a R →
      (∀ F : Finset Place, ∑ p ∈ F, a p.1.1 p.1.2 ≤ R) ∧
      (∀ k ≥ 1, HasValue fun j => a j k) ∧ ColumnsFirst a R ∧ ∀ σ, ValueAlong a σ R) ∧
    ∃ a : ℕ → ℕ → ℝ, (∀ j k, 0 < a j k) ∧ RowsFirst a 5 := by
  have main : ∀ (a : ℕ → ℕ → ℝ) (R : ℝ), (∀ j ≥ 1, ∀ k ≥ 1, 0 ≤ a j k) → RowsFirst a R →
      (∀ F : Finset Place, ∑ p ∈ F, a p.1.1 p.1.2 ≤ R) ∧
      (∀ k ≥ 1, HasValue fun j => a j k) ∧ ColumnsFirst a R ∧ ∀ σ, ValueAlong a σ R := by
    intro a R h0 h
    have hs := hasSum_of_rows h0 h
    obtain ⟨h1, -, h2⟩ := all_orders hs
    have hp : HasSum (fun p : Place => a p.1.1 p.1.2) R := places.hasSum_iff.1 hs
    exact ⟨fun F => sum_le_hasSum F (fun p _ => h0 _ p.2.1 _ p.2.2) hp,
      fun k hk => let ⟨c, hc, _⟩ := h2; ⟨c k, hc k hk⟩, h2, h1⟩
  refine ⟨fun a h0 h => ⟨(main a 5 h0 h).2.1, (main a 5 h0 h).2.2.1⟩, main,
    fun j k => 5 / 2 ^ j * (1 / 2 ^ k), fun j k => by positivity, fun j => 5 / 2 ^ j, ?_, ?_⟩
  · intro j _
    simpa using value_mul (5 / 2 ^ j) (value_of_hasSum (a := fun n => 1 / 2 ^ n) hasSum_half)
  · have := value_mul 5 (value_of_hasSum (a := fun n => 1 / 2 ^ n) hasSum_half)
    rw [mul_one] at this
    exact value_congr (fun n _ => by rw [mul_one_div]) this

/-! ### One ceiling -/

/-- For `n → ∞` the sum over all `k` of `a n k` goes to the sum of the limits of the single terms:
the row `n` has the value `r n`, the term `a n k` goes to `l k`, the sum of all `l k` has the value
`t`, and `r n` goes to `t`. -/
def LimitInside (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ (r l : ℕ → ℝ) (t : ℝ), (∀ n ≥ 1, ValueIs (a n) (r n)) ∧
    (∀ k ≥ 1, Tendsto (fun n => a n k) atTop (𝓝 (l k))) ∧ ValueIs l t ∧ Tendsto r atTop (𝓝 t)

/-- A ceiling for all rows: the numbers `M k` have a finite sum over `k`, and bound the
absolute values of the entries of every row. -/
def CeilingOver (a : ℕ → ℕ → ℝ) (M : ℕ → ℝ) : Prop :=
  HasValue M ∧ ∀ n ≥ 1, ∀ k ≥ 1, |a n k| ≤ M k

/-- Rows with the value 1 and terms that go to 0: the limit may not be taken inside. -/
theorem not_inside {a : ℕ → ℕ → ℝ} (h1 : ∀ n ≥ 1, ValueIs (a n) 1)
    (h0 : ∀ k ≥ 1, Tendsto (fun n => a n k) atTop (𝓝 0)) : ¬ LimitInside a := by
  rintro ⟨r, l, t, hr, hl, ht, hrt⟩
  have e1 : t = 1 := tendsto_nhds_unique hrt (tendsto_const_nhds.congr'
    ((eventually_ge_atTop 1).mono fun n hn => value_unique (h1 n hn) (hr n hn)))
  have e0 : t = 0 := value_unique ht (value_congr
    (fun k hk => tendsto_nhds_unique (h0 k hk) (hl k hk))
    (value_of_eventually (a := fun _ => 0) 0 fun n _ => sum_const_zero))
  exact one_ne_zero (e1.symm.trans e0)

/-- `n/(n + k)` goes to 1 for `n → ∞`. -/
theorem share_tendsto (k : ℕ) : Tendsto (fun n : ℕ => (n : ℝ) / (n + k)) atTop (𝓝 1) := by
  exact tendsto_natCast_div_add_atTop (k : ℝ)

theorem hasSum_third : HasSum (fun i : ℕ => 1 / (3 : ℝ) ^ (i + 1)) (1 / 2) := by
  have := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 3)
  norm_num at this ⊢
  exact this.congr_fun fun i => by rw [one_div_pow, pow_succ']; field_simp

/-- `limit-inside`: for the second and the fourth table the limit may be taken in the terms, for the
first and the third it may not. The reasons of the explanation follow. -/
theorem limit_inside :
    ¬ LimitInside (fun n k => if k = n then 1 else 0) ∧
    LimitInside (fun n k => (1 + 1 / (n : ℝ)) * (1 / 2 ^ k)) ∧
    ¬ LimitInside (fun n k => if k ≤ n then 1 / (n : ℝ) else 0) ∧
    LimitInside (fun n k => (n : ℝ) / (n + k) * (1 / 3 ^ k)) ∧
    -- in the first and in the third every term goes to 0, but each sum over k is 1
    ((∀ k : ℕ, Tendsto (fun n => if k = n then (1 : ℝ) else 0) atTop (𝓝 0)) ∧
      (∀ n ≥ 1, ValueIs (fun k => if k = n then 1 else 0) 1)) ∧
    ((∀ k : ℕ, Tendsto (fun n : ℕ => if k ≤ n then 1 / (n : ℝ) else 0) atTop (𝓝 0)) ∧
      (∀ n : ℕ, n ≥ 1 → ValueIs (fun k => if k ≤ n then 1 / (n : ℝ) else 0) 1)) ∧
    -- the ceilings 2/2^k and 1/3^k
    CeilingOver (fun n k => (1 + 1 / (n : ℝ)) * (1 / 2 ^ k)) (fun k => 2 / 2 ^ k) ∧
    CeilingOver (fun n k => (n : ℝ) / (n + k) * (1 / 3 ^ k)) (fun k => 1 / 3 ^ k) ∧
    -- such a ceiling is enough if every term has a limit
    (∀ (a : ℕ → ℕ → ℝ) (M l : ℕ → ℝ), CeilingOver a M →
      (∀ k ≥ 1, Tendsto (fun n => a n k) atTop (𝓝 (l k))) → LimitInside a) := by
  have enough : ∀ (a : ℕ → ℕ → ℝ) (M l : ℕ → ℝ), CeilingOver a M →
      (∀ k ≥ 1, Tendsto (fun n => a n k) atTop (𝓝 (l k))) → LimitInside a := by
    intro a M l ⟨hM, h⟩ hl
    have hs : Summable fun i => M (i + 1) :=
      (hasValue_iff fun k hk => (abs_nonneg _).trans (h 1 le_rfl k hk)).1 hM
    have hrow : ∀ n ≥ 1, Summable fun i => a n (i + 1) := fun n hn =>
      Summable.of_norm_bounded hs fun i => h n hn _ (by omega)
    have hlM : ∀ i, ‖l (i + 1)‖ ≤ M (i + 1) := fun i =>
      le_of_tendsto (hl (i + 1) (by omega)).norm
        ((eventually_ge_atTop 1).mono fun n hn => h n hn _ (by omega))
    refine ⟨fun n => ∑' i, a n (i + 1), l, ∑' i, l (i + 1),
      fun n hn => value_of_hasSum (hrow n hn).hasSum, hl,
      value_of_hasSum (Summable.of_norm_bounded hs hlM).hasSum, ?_⟩
    exact tendsto_tsum_of_dominated_convergence hs (fun i => hl (i + 1) (by omega))
      ((eventually_ge_atTop 1).mono fun n hn i => h n hn _ (by omega))
  have a0 : ∀ k : ℕ, Tendsto (fun n => if k = n then (1 : ℝ) else 0) atTop (𝓝 0) := fun k =>
    tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono fun n hn =>
      (ite_eq_right (by omega)).symm)
  have a1 : ∀ n ≥ 1, ValueIs (fun k => if k = n then 1 else 0) 1 := fun n hn =>
    value_of_eventually n fun N hN => by
      rw [S, sum_ite_eq', ite_eq_left (mem_Icc.2 ⟨hn, hN⟩)]
  have c0 : ∀ k : ℕ, Tendsto (fun n : ℕ => if k ≤ n then 1 / (n : ℝ) else 0) atTop (𝓝 0) :=
    fun k => tendsto_one_div_atTop_nhds_zero_nat.congr' ((eventually_ge_atTop k).mono fun n hn =>
      (ite_eq_left hn).symm)
  have c1 : ∀ n : ℕ, n ≥ 1 → ValueIs (fun k => if k ≤ n then 1 / (n : ℝ) else 0) 1 :=
    fun n hn => value_of_eventually n fun N hN => by
      have e : (Icc 1 N).filter (· ≤ n) = Icc 1 n := by
        ext k; simp only [mem_filter, mem_Icc]; omega
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [S, ← sum_filter, e]
      simp [this]
  have b : CeilingOver (fun n k => (1 + 1 / (n : ℝ)) * (1 / 2 ^ k)) (fun k => 2 / 2 ^ k) := by
    refine ⟨⟨2 * 1, value_congr (fun k _ => by rw [mul_one_div])
      (value_mul 2 (value_of_hasSum (a := fun n => 1 / 2 ^ n) hasSum_half))⟩, fun n hn k _ => ?_⟩
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
    rw [abs_of_nonneg (by positivity)]
    change _ ≤ 2 / (2 : ℝ) ^ k
    rw [← mul_one_div (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have d : CeilingOver (fun n k => (n : ℝ) / (n + k) * (1 / 3 ^ k)) (fun k => 1 / 3 ^ k) := by
    refine ⟨⟨_, value_of_hasSum hasSum_third⟩, fun n _ k _ => ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity)
      (div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity))
  refine ⟨not_inside a1 fun k _ => a0 k,
    enough _ _ (fun k => (1 + 0) * (1 / 2 ^ k)) b fun k _ => ?_,
    not_inside c1 fun k _ => c0 k, enough _ _ (fun k => 1 * (1 / 3 ^ k)) d fun k _ => ?_,
    ⟨a0, a1⟩, ⟨c0, c1⟩, b, d, enough⟩
  · exact (tendsto_one_div_atTop_nhds_zero_nat.const_add 1).mul_const _
  · exact (share_tendsto k).mul_const _

/-- There are numbers `M 1, M 2, …` with a finite sum such that `|f k x| ≤ M k` for all `k ≥ 1` and
all real `x`. -/
def HasCeiling (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ M : ℕ → ℝ, HasValue M ∧ ∀ k ≥ 1, ∀ x, |f k x| ≤ M k

/-- `ceiling-for-functions`: the first and the last have such numbers, the second and the third have
none. The reasons of the explanation and the notes follow. -/
theorem ceiling_for_functions :
    HasCeiling (fun k x => Real.sin (k * x) / (k : ℝ) ^ 2) ∧
    ¬ HasCeiling (fun k x => Real.cos (k * x) / k) ∧
    ¬ HasCeiling (fun k x => x ^ k / 2 ^ k) ∧
    HasCeiling (fun k x => 1 / ((k : ℝ) ^ 2 + x ^ 2)) ∧
    -- in the first and in the last M_k = 1/k² will do
    (HasValue (fun k => 1 / (k : ℝ) ^ 2) ∧
      ∀ k : ℕ, k ≥ 1 → ∀ x : ℝ, |Real.sin (k * x) / (k : ℝ) ^ 2| ≤ 1 / (k : ℝ) ^ 2 ∧
        |1 / ((k : ℝ) ^ 2 + x ^ 2)| ≤ 1 / (k : ℝ) ^ 2) ∧
    -- in the second f_k(0) = 1/k, and numbers M_k ≥ 1/k have no finite sum
    ((∀ k : ℕ, Real.cos (k * 0) / k = 1 / k) ∧
      ∀ M : ℕ → ℝ, (∀ k : ℕ, k ≥ 1 → 1 / (k : ℝ) ≤ M k) → PassesEveryBound M ∧ ¬ HasValue M) ∧
    -- in the third f_k passes every bound as x grows, so for no k is there an M_k
    (∀ k : ℕ, k ≥ 1 → Tendsto (fun x : ℝ => x ^ k / 2 ^ k) atTop atTop ∧
      ¬ ∃ m : ℝ, ∀ x : ℝ, |x ^ k / 2 ^ k| ≤ m) ∧
    -- for 0 ≤ x ≤ 1 the numbers 1/2^k will do
    (HasValue (fun k => 1 / (2 : ℝ) ^ k) ∧
      ∀ k : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |x ^ k / 2 ^ k| ≤ 1 / 2 ^ k) := by
  have sq : HasValue (fun k => 1 / (k : ℝ) ^ 2) := ⟨_, value_of_hasSum hasSum_squares⟩
  have both : ∀ k : ℕ, k ≥ 1 → ∀ x : ℝ, |Real.sin (k * x) / (k : ℝ) ^ 2| ≤ 1 / (k : ℝ) ^ 2 ∧
      |1 / ((k : ℝ) ^ 2 + x ^ 2)| ≤ 1 / (k : ℝ) ^ 2 := by
    intro k hk x
    have : (0 : ℝ) < k := by exact_mod_cast hk
    constructor
    · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    · rw [abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x])
  have large : ∀ M : ℕ → ℝ, (∀ k : ℕ, k ≥ 1 → 1 / (k : ℝ) ≤ M k) →
      PassesEveryBound M ∧ ¬ HasValue M := by
    intro M h
    have : PassesEveryBound M :=
      passes_of_le one_pos (fun k hk => by rw [one_mul]; exact h k hk) harmonic_passes
    exact ⟨this, (passes_iff fun k hk => le_trans (by positivity) (h k hk)).1 this⟩
  have grow : ∀ k : ℕ, k ≥ 1 → Tendsto (fun x : ℝ => x ^ k / 2 ^ k) atTop atTop ∧
      ¬ ∃ m : ℝ, ∀ x : ℝ, |x ^ k / 2 ^ k| ≤ m := by
    intro k hk
    have h : Tendsto (fun x : ℝ => x ^ k / 2 ^ k) atTop atTop :=
      (tendsto_pow_atTop (by omega)).atTop_div_const (by positivity)
    refine ⟨h, fun ⟨m, hm⟩ => ?_⟩
    obtain ⟨x, hx⟩ := (h.eventually_gt_atTop m).exists
    exact absurd ((le_abs_self _).trans (hm x)) (not_le.2 hx)
  refine ⟨⟨_, sq, fun k hk x => (both k hk x).1⟩, ?_, ?_, ⟨_, sq, fun k hk x => (both k hk x).2⟩,
    ⟨sq, both⟩, ⟨fun k => by simp, large⟩, grow, ⟨_, value_of_hasSum hasSum_half⟩, ?_⟩
  · rintro ⟨M, hM, h⟩
    refine (large M fun k hk => ?_).2 hM
    have := (le_abs_self _).trans (h k hk 0)
    simpa using this
  · rintro ⟨M, _, h⟩
    exact (grow 1 le_rfl).2 ⟨M 1, h 1 le_rfl⟩
  · rintro k x ⟨h0, h1⟩
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ h0 h1) (by positivity)

end Arche.Drills.Items.CoinsAndDebts
