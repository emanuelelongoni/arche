import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# A table with one limit in both orders

The table `mn / (m² + n²)` for `m, n ≥ 1`: both iterated limits are `0`, but on the diagonal all
entries are `1/2`. Uniform convergence is written out with `ε` and `N`.
-/

open Filter Topology

namespace Arche.Lessons.First.W5Exchange.Table

/-- `a_{mn} → b_m` for `n → ∞`, uniformly in `m ≥ 1`. -/
def UniformRows (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m, 1 ≤ m → |a m n - b m| < ε

/-- The entry `mn / (m² + n²)`. -/
noncomputable def entry (m n : ℕ) : ℝ := (m * n : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)

/-- The table is symmetric. -/
theorem symmetric (m n : ℕ) : entry m n = entry n m := by
  rw [entry, entry, mul_comm, add_comm]

/-- `0 ≤ a_{mn} ≤ mn/m² = n/m`. -/
theorem entry_bounds {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : 0 ≤ entry m n ∧ entry m n ≤ n / m := by
  have p : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by rw [entry]; positivity, ?_⟩
  calc entry m n ≤ (m * n : ℝ) / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_add_of_nonneg_right (by positivity))
    _ = n / m := by rw [sq, mul_div_mul_left _ _ p.ne']

/-- Step (a) for `m → ∞`. -/
theorem limit_m (n : ℕ) : Tendsto (fun m => entry m n) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ))
    ((eventually_ge_atTop 1).mono fun _ hm => (entry_bounds hm n).1)
    ((eventually_ge_atTop 1).mono fun _ hm => (entry_bounds hm n).2)

/-- Step (a) for `n → ∞`, by symmetry. -/
theorem limit_n (m : ℕ) : Tendsto (fun n => entry m n) atTop (𝓝 0) :=
  (limit_m m).congr fun n => symmetric n m

/-- On the diagonal the entries do not move. -/
theorem diagonal {n : ℕ} (hn : 1 ≤ n) : entry n n = 1 / 2 := by
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  rw [entry]
  field_simp
  norm_num

/-- Step (b): for `ε = 1/2` no `N` has the property. -/
theorem no_common_index : ¬ ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 1 ≤ m → 1 ≤ n → |entry m n| < 1 / 2 := by
  rintro ⟨N, h⟩
  have h1 := h (N + 1) (by omega) (N + 1) (by omega) (by omega) (by omega)
  rw [diagonal (by omega)] at h1
  norm_num at h1

/-- The half of `ana.exchange.along-sequences` that is used: if the limit is uniform, the error
tends to `0` along every choice of rows `m_n`. -/
theorem along_rows {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} (h : UniformRows a b) (s : ℕ → ℕ)
    (hs : ∀ n, 1 ≤ n → 1 ≤ s n) : Tendsto (fun n => a (s n) n - b (s n)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε he => ?_
  obtain ⟨N, hN⟩ := h ε he
  refine ⟨max N 1, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact hN n (le_of_max_le_left hn) _ (hs n (le_of_max_le_right hn))

/-- Step (c): the limit `n → ∞` is not uniform in `m`. -/
theorem not_uniform : ¬ UniformRows entry fun _ => 0 := by
  intro h
  have h1 := along_rows h id fun _ hn => hn
  have h2 : Tendsto (fun n => entry (id n) n - 0) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => by
      change 1 / 2 = entry n n - 0
      rw [diagonal hn, sub_zero])
  have := tendsto_nhds_unique h1 h2
  norm_num at this

/-- Step (d): both errors are less than `ε/2` from one `N` on. -/
theorem joint_limit {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {c : ℝ} (h : UniformRows a b)
    (hb : Tendsto b atTop (𝓝 c)) {ε : ℝ} (he : 0 < ε) :
    ∃ N, 1 ≤ N ∧ ∀ m ≥ N, ∀ n ≥ N, |a m n - c| < ε := by
  obtain ⟨N₁, h₁⟩ := h (ε / 2) (half_pos he)
  obtain ⟨N₂, h₂⟩ := Metric.tendsto_atTop.mp hb (ε / 2) (half_pos he)
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun m hm n hn => ?_⟩
  have e₁ := h₁ n (by omega) m (by omega)
  have e₂ := h₂ m (by omega)
  rw [Real.dist_eq] at e₂
  calc |a m n - c| ≤ |a m n - b m| + |b m - c| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add e₁ e₂
    _ = ε := add_halves ε

/-- x.ana.exchange.table.solution. (a) Both iterated limits are `0`. (b) No `N` works for
`ε = 1/2`. (c) The limit `n → ∞` is not uniform in `m`. (d) If `a m n → b m` uniformly in `m` and
`b m → c`, the joint limit is `c`. -/
theorem solution :
    ((∀ n, 1 ≤ n → Tendsto (fun m => entry m n) atTop (𝓝 0)) ∧
      (∀ m, 1 ≤ m → Tendsto (fun n => entry m n) atTop (𝓝 0)) ∧
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) ∧
    (¬ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 1 ≤ m → 1 ≤ n → |entry m n| < ε) ∧
    (¬ UniformRows entry fun _ => 0) ∧
    (∀ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (c : ℝ), UniformRows a b → Tendsto b atTop (𝓝 c) →
      ∀ ε > 0, ∃ N, 1 ≤ N ∧ ∀ m ≥ N, ∀ n ≥ N, |a m n - c| < ε) :=
  ⟨⟨fun n _ => limit_m n, fun m _ => limit_n m, tendsto_const_nhds⟩,
    fun h => no_common_index (h (1 / 2) one_half_pos), not_uniform,
    fun _ _ _ h hb _ he => joint_limit h hb he⟩

end Arche.Lessons.First.W5Exchange.Table
