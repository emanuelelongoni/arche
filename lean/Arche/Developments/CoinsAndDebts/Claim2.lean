import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.CoinsAndDebts.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.exchange.double-sum.coins-and-debts`, stated in the
exercise 'Any two answers'. Rows and columns are numbered from 1: `a j k` is the entry in
row `j` and column `k`, and the numbers `a 0 k` and `a j 0` play no part.
-/

open Filter Topology Finset

/-- The sum `a 1 + a 2 + a 3 + …` has the value `s`: its partial sums converge to `s`. -/
def SumsTo (a : ℕ → ℝ) (s : ℝ) : Prop := Tendsto (fun n => ∑ i ∈ Icc 1 n, a i) atTop (𝓝 s)

/-- Rows first gives `s`: every row has a sum, and the row sums have the sum `s`. -/
def RowsFirst (a : ℕ → ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ j ≥ 1, SumsTo (a j) (r j)) ∧ SumsTo r s

/-- Columns first gives `s`: every column has a sum, and the column sums have the sum `s`. -/
def ColumnsFirst (a : ℕ → ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ k ≥ 1, SumsTo (fun j => a j k) (c k)) ∧ SumsTo c s

/-- The table of coins and debts: `1` in the places `(j, j)`, `-1` in the places `(j, j + 1)`, and
`0` elsewhere. -/
def table (j k : ℕ) : ℝ := if k = j then 1 else if k = j + 1 then -1 else 0

theorem table_eq (j k : ℕ) :
    table j k = (if k = j then 1 else 0) - (if k = j + 1 then 1 else 0) := by
  rw [table]
  split_ifs with h h'
  · omega
  all_goals norm_num

theorem sumsTo_of_eventually {a : ℕ → ℝ} {s : ℝ} (N : ℕ) (h : ∀ n ≥ N, ∑ i ∈ Icc 1 n, a i = s) :
    SumsTo a s :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => (h n hn).symm)

/-- The first `n` entries of a row: the coin and the debt, as far as they are reached. -/
theorem row_partial {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    ∑ k ∈ Icc 1 n, table j k = (if j ≤ n then 1 else 0) - (if j + 1 ≤ n then 1 else 0) := by
  simp only [table_eq, sum_sub_distrib, sum_ite_eq', mem_Icc, hj, true_and,
    show 1 ≤ j + 1 by omega]

theorem row_sum {j : ℕ} (hj : 1 ≤ j) : SumsTo (table j) 0 :=
  sumsTo_of_eventually (j + 1) fun n hn => by
    rw [row_partial hj, ite_eq_left (by omega), ite_eq_left hn, sub_self]

/-- The first `m` entries of a column: the coin, and the debt of the row before if there is one. -/
theorem column_partial {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : ∑ j ∈ Icc 1 m, table j k =
    (if k ≤ m then 1 else 0) - (if 2 ≤ k ∧ k ≤ m + 1 then 1 else 0) := by
  have e : ∀ j ∈ Icc 1 m, table j k =
      (if j = k then 1 else 0) - (if j = k - 1 then 1 else 0) := by
    intro j hj
    have := (mem_Icc.1 hj).1
    rw [table_eq]
    congr 1 <;> split_ifs <;> first | rfl | omega
  rw [sum_congr rfl e]
  simp only [sum_sub_distrib, sum_ite_eq', mem_Icc]
  congr 1 <;> split_ifs <;> first | rfl | omega

theorem column_sum {k : ℕ} (hk : 1 ≤ k) :
    SumsTo (fun j => table j k) (if k = 1 then 1 else 0) :=
  sumsTo_of_eventually k fun m hm => by
    rw [column_partial hk, ite_eq_left hm]
    split_ifs <;> first | omega | norm_num

theorem sumsTo_first (x : ℝ) : SumsTo (fun k => if k = 1 then x else 0) x :=
  sumsTo_of_eventually 1 fun n hn => by rw [sum_ite_eq', ite_eq_left (mem_Icc.2 ⟨le_rfl, hn⟩)]

theorem sumsTo_add {a b : ℕ → ℝ} {s t : ℝ} (ha : SumsTo a s) (hb : SumsTo b t) :
    SumsTo (fun n => a n + b n) (s + t) :=
  (Tendsto.add ha hb).congr fun _ => sum_add_distrib.symm

theorem sumsTo_mul {a : ℕ → ℝ} {s : ℝ} (c : ℝ) (ha : SumsTo a s) :
    SumsTo (fun n => c * a n) (c * s) :=
  (Tendsto.const_mul c ha).congr fun _ => mul_sum _ _ _

/-- The table of the solution: `C - R` times the table of coins and debts, and `R` more in the place
`(1, 1)`. -/
def mix (R C : ℝ) (j k : ℕ) : ℝ := (C - R) * table j k + if j = 1 ∧ k = 1 then R else 0

/-- One number in the place `(1, 1)`: the row `j`. -/
theorem corner (R : ℝ) (j : ℕ) :
    SumsTo (fun k => if j = 1 ∧ k = 1 then R else 0) (if j = 1 then R else 0) := by
  by_cases h : j = 1
  · simpa [h] using sumsTo_first R
  · simpa [h] using sumsTo_of_eventually (a := fun _ => 0) 0 fun _ _ => sum_const_zero

theorem mix_rows (R C : ℝ) : RowsFirst (mix R C) R :=
  ⟨fun j => (C - R) * 0 + if j = 1 then R else 0,
    fun j hj => sumsTo_add (sumsTo_mul _ (row_sum hj)) (corner R j), by
      simpa using sumsTo_first R⟩

theorem mix_columns (R C : ℝ) : ColumnsFirst (mix R C) C := by
  refine ⟨fun k => (C - R) * (if k = 1 then 1 else 0) + if k = 1 then R else 0, fun k hk => ?_, ?_⟩
  · refine sumsTo_add (sumsTo_mul _ (column_sum hk)) ?_
    simpa only [and_comm] using corner R k
  · have h := sumsTo_add (sumsTo_mul (C - R) (sumsTo_first 1)) (sumsTo_first R)
    rwa [mul_one, sub_add_cancel] at h

/-- The table of coins and debts plus its mirror image. -/
def both (j k : ℕ) : ℝ := table j k + table k j

theorem both_symm (j k : ℕ) : both j k = both k j := add_comm _ _

theorem both_row {j : ℕ} (hj : 1 ≤ j) : SumsTo (both j) (if j = 1 then 1 else 0) := by
  have h := sumsTo_add (row_sum hj) (column_sum hj)
  rwa [zero_add] at h

/-- The places of the table: the pairs `(j, k)` with `j, k ≥ 1`. -/
abbrev Place : Type := {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2}

/-- The entry of the table `both` in a place. -/
def entry (p : Place) : ℝ := both p.1.1 p.1.2

theorem both_diagonal (j : ℕ) : both j j = 2 := by simp [both, table]; norm_num

theorem both_next (j : ℕ) : both j (j + 1) = -1 := by
  simp [both, table, show ¬ j = j + 1 + 1 by omega]

theorem both_empty {j k : ℕ} (h : k ≠ j) (h1 : k ≠ j + 1) (h2 : j ≠ k + 1) : both j k = 0 := by
  simp [both, table, h, h1, h2, h.symm]

/-- Every entry is `2`, `-1` or `0`. -/
theorem entry_cases (p : Place) : entry p = 2 ∨ entry p = -1 ∨ entry p = 0 := by
  obtain ⟨⟨j, k⟩, -⟩ := p
  change both j k = 2 ∨ both j k = -1 ∨ both j k = 0
  by_cases h : k = j
  · exact .inl (h ▸ both_diagonal j)
  by_cases h1 : k = j + 1
  · exact .inr (.inl (h1 ▸ both_next j))
  by_cases h2 : j = k + 1
  · exact .inr (.inl (by rw [h2, both_symm, both_next]))
  · exact .inr (.inr (both_empty h h1 h2))

/-- If infinitely many places hold the entry `x`, these places can be numbered `0, 1, 2, …` -/
theorem numbering (x : ℝ) (f : ℕ → Place) (hf : Function.Injective f) (h : ∀ i, entry (f i) = x) :
    Nonempty (ℕ ≃ {p : Place // entry p = x}) := by
  have : Infinite {p : Place // entry p = x} :=
    Infinite.of_injective (fun i => ⟨f i, h i⟩) fun i j hij => hf (congrArg Subtype.val hij)
  exact nonempty_equiv_of_countable

/-- An order with the pattern of values of the solution: two entries `2`, one entry `-1`, one empty place,
again and again. Every place has its turn exactly once. The solution also says in which order the places
of one value come; here it is only used that they can be numbered. -/
theorem order : ∃ σ : ℕ ≃ Place, ∀ i, entry (σ (4 * i)) = 2 ∧ entry (σ (4 * i + 1)) = 2 ∧
    entry (σ (4 * i + 2)) = -1 ∧ entry (σ (4 * i + 3)) = 0 := by
  obtain ⟨d⟩ := numbering 2 (fun i => ⟨(i + 1, i + 1), by omega, by omega⟩)
    (fun i j h => by simpa using h) fun i => both_diagonal _
  obtain ⟨m⟩ := numbering (-1) (fun i => ⟨(i + 1, i + 2), by omega, by omega⟩)
    (fun i j h => by simpa using h) fun i => both_next _
  obtain ⟨e⟩ := numbering 0 (fun i => ⟨(1, i + 3), by omega, by omega⟩)
    (fun i j h => by simpa using h) fun i =>
      both_empty (j := 1) (k := i + 3) (by omega) (by omega) (by omega)
  let f : ℕ → Place := fun n =>
    if n % 4 = 0 then d (2 * (n / 4)) else if n % 4 = 1 then d (2 * (n / 4) + 1)
    else if n % 4 = 2 then m (n / 4) else e (n / 4)
  have f0 : ∀ i, f (4 * i) = d (2 * i) := fun i => by
    simp only [f, show 4 * i % 4 = 0 by omega, show 4 * i / 4 = i by omega, ite_true]
  have f1 : ∀ i, f (4 * i + 1) = d (2 * i + 1) := fun i => by
    simp [f, show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 1) / 4 = i by omega]
  have f2 : ∀ i, f (4 * i + 2) = m i := fun i => by
    simp [f, show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 2) / 4 = i by omega]
  have f3 : ∀ i, f (4 * i + 3) = e i := fun i => by
    simp [f, show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 3) / 4 = i by omega]
  have split : ∀ n, ∃ i, n = 4 * i ∨ n = 4 * i + 1 ∨ n = 4 * i + 2 ∨ n = 4 * i + 3 :=
    fun n => ⟨n / 4, by omega⟩
  have inj : Function.Injective f := by
    intro a b h
    have hv := congrArg entry h
    obtain ⟨i, rfl | rfl | rfl | rfl⟩ := split a <;> obtain ⟨j, rfl | rfl | rfl | rfl⟩ := split b <;>
      simp only [f0, f1, f2, f3, (d _).2, (m _).2, (e _).2] at h hv <;>
      first
      | (exfalso; norm_num at hv; done)
      | (have := d.injective (Subtype.ext h); omega)
      | (have := m.injective (Subtype.ext h); omega)
      | (have := e.injective (Subtype.ext h); omega)
  have surj : Function.Surjective f := by
    intro p
    rcases entry_cases p with h | h | h
    · obtain ⟨i, hi | hi⟩ : ∃ i, d.symm ⟨p, h⟩ = 2 * i ∨ d.symm ⟨p, h⟩ = 2 * i + 1 :=
        ⟨d.symm ⟨p, h⟩ / 2, by omega⟩
      · exact ⟨4 * i, by rw [f0, ← hi, Equiv.apply_symm_apply]⟩
      · exact ⟨4 * i + 1, by rw [f1, ← hi, Equiv.apply_symm_apply]⟩
    · exact ⟨4 * m.symm ⟨p, h⟩ + 2, by rw [f2, Equiv.apply_symm_apply]⟩
    · exact ⟨4 * e.symm ⟨p, h⟩ + 3, by rw [f3, Equiv.apply_symm_apply]⟩
  refine ⟨Equiv.ofBijective f ⟨inj, surj⟩, fun i => ?_⟩
  change entry (f _) = 2 ∧ entry (f _) = 2 ∧ entry (f _) = -1 ∧ entry (f _) = 0
  rw [f0, f1, f2, f3]
  exact ⟨(d _).2, (d _).2, (m _).2, (e _).2⟩

/-- Along such an order four steps bring `3`, and the sums pass every bound. -/
theorem order_sums {σ : ℕ ≃ Place} (h : ∀ i, entry (σ (4 * i)) = 2 ∧ entry (σ (4 * i + 1)) = 2 ∧
    entry (σ (4 * i + 2)) = -1 ∧ entry (σ (4 * i + 3)) = 0) :
    (∀ i : ℕ, ∑ n ∈ range (4 * i), entry (σ n) = 3 * i) ∧
      Tendsto (fun N => ∑ n ∈ range N, entry (σ n)) atTop atTop := by
  have four : ∀ i : ℕ, ∑ n ∈ range (4 * i), entry (σ n) = 3 * i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨h0, h1, h2, h3⟩ := h i
      rw [show 4 * (i + 1) = 4 * i + 3 + 1 by ring, sum_range_succ, sum_range_succ,
        sum_range_succ, sum_range_succ, ih, h0, h1, h2, h3]
      push_cast
      ring
  refine ⟨four, tendsto_atTop_mono (f := fun N : ℕ => 3 * ((N / 4 : ℕ) : ℝ)) (fun N => ?_) ?_⟩
  · obtain ⟨h0, h1, h2, -⟩ := h (N / 4)
    have h4 := four (N / 4)
    obtain e | e | e | e : N = 4 * (N / 4) ∨ N = 4 * (N / 4) + 1 ∨ N = 4 * (N / 4) + 2 ∨
      N = 4 * (N / 4) + 3 := by omega
    all_goals
      generalize N / 4 = i at *
      subst e
      simp only [sum_range_succ, h4, h0, h1, h2]
      linarith
  · exact (tendsto_natCast_atTop_atTop.comp
      (Nat.tendsto_div_const_atTop (by norm_num))).const_mul_atTop three_pos

/-- The claim `m2`. -/
theorem certificate :
    -- the entries of the table of claim `m1`
    ((∀ j, table j j = 1) ∧ (∀ j, table j (j + 1) = -1) ∧
      ∀ j k, k ≠ j → k ≠ j + 1 → table j k = 0) ∧
    -- for all real `R` and `C` this table has rows first `R` and columns first `C`
    (∀ R C : ℝ, RowsFirst (fun j k => (C - R) * table j k + if j = 1 ∧ k = 1 then R else 0) R ∧
      ColumnsFirst (fun j k => (C - R) * table j k + if j = 1 ∧ k = 1 then R else 0) C) ∧
    -- the table plus its mirror image: 2 on the diagonal, -1 on both sides of it, 0 elsewhere
    ((∀ j, both j j = 2) ∧ (∀ j, both j (j + 1) = -1 ∧ both (j + 1) j = -1) ∧
      ∀ j k, k ≠ j → k ≠ j + 1 → j ≠ k + 1 → both j k = 0) ∧
    -- its row sums are 1, 0, 0, …, and its column sums too
    (SumsTo (both 1) 1 ∧ ∀ j ≥ 2, SumsTo (both j) 0) ∧
    (SumsTo (fun j => both j 1) 1 ∧ ∀ k ≥ 2, SumsTo (fun j => both j k) 0) ∧
    -- so rows first and columns first give 1
    RowsFirst both 1 ∧ ColumnsFirst both 1 ∧
    -- an order in which every place `(j, k)`, `j, k ≥ 1`, has its turn exactly once: two entries 2,
    -- one entry -1, one empty place, again and again; its first 4i entries have the sum 3i, and its
    -- partial sums pass every bound
    ∃ σ : ℕ ≃ {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2},
      (∀ i, both (σ (4 * i)).1.1 (σ (4 * i)).1.2 = 2 ∧
        both (σ (4 * i + 1)).1.1 (σ (4 * i + 1)).1.2 = 2 ∧
        both (σ (4 * i + 2)).1.1 (σ (4 * i + 2)).1.2 = -1 ∧
        both (σ (4 * i + 3)).1.1 (σ (4 * i + 3)).1.2 = 0) ∧
      (∀ i : ℕ, ∑ n ∈ range (4 * i), both (σ n).1.1 (σ n).1.2 = 3 * i) ∧
      Tendsto (fun N => ∑ n ∈ range N, both (σ n).1.1 (σ n).1.2) atTop atTop := by
  have e : (∀ j, table j j = 1) ∧ (∀ j, table j (j + 1) = -1) ∧
      ∀ j k, k ≠ j → k ≠ j + 1 → table j k = 0 :=
    ⟨fun j => by simp [table], fun j => by simp [table], fun j k h h' => by simp [table, h, h']⟩
  have r1 : SumsTo (both 1) 1 := by simpa using both_row le_rfl
  have r2 : ∀ j ≥ 2, SumsTo (both j) 0 := fun j hj => by
    simpa [show j ≠ 1 by omega] using both_row (show 1 ≤ j by omega)
  have flip : ∀ k, (fun j => both j k) = both k := fun k => funext fun j => both_symm j k
  obtain ⟨σ, hσ⟩ := order
  refine ⟨e, fun R C => ⟨mix_rows R C, mix_columns R C⟩,
    ⟨both_diagonal, fun j => ⟨both_next j, by rw [both_symm, both_next]⟩,
      fun j k => both_empty⟩,
    ⟨r1, r2⟩, ⟨by rwa [flip], fun k hk => by rw [flip]; exact r2 k hk⟩,
    ⟨_, fun j => both_row, sumsTo_first 1⟩,
    ⟨_, fun k hk => by rw [flip]; exact both_row hk, sumsTo_first 1⟩, σ, hσ, order_sums hσ⟩

end Arche.Developments.CoinsAndDebts.Claim2
