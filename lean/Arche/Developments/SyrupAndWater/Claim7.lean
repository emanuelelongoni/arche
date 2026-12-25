import Arche.Lessons.First.W5Exchange.Table

set_option autoImplicit false

namespace Arche.Developments.SyrupAndWater.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.exchange.limits.syrup-and-water`, stated in the problem
"The same on both edges".

`entry m n = mn / (m² + n²)`; the rows and columns are numbered from 1.
-/

open Filter Topology
open Arche.Lessons.First.W5Exchange.Table

/-- The function `xy / (x² + y²)` with the value `0` at `(0, 0)`. -/
noncomputable def g (x y : ℝ) : ℝ := if x = 0 ∧ y = 0 then 0 else x * y / (x ^ 2 + y ^ 2)

theorem g_symm (x y : ℝ) : g x y = g y x := by
  simp only [g, and_comm, mul_comm, add_comm]

/-- For a fixed `y` the function is continuous in `x`. -/
theorem continuous_first (y : ℝ) : Continuous fun x => g x y := by
  rcases eq_or_ne y 0 with rfl | hy
  · have : (fun x => g x 0) = fun _ => 0 := funext fun x => by simp [g]
    rw [this]
    exact continuous_const
  · have : (fun x => g x y) = fun x => x * y / (x ^ 2 + y ^ 2) :=
      funext fun x => ite_eq_right fun h => hy h.2
    rw [this]
    have top : Continuous fun x : ℝ => x * y := by fun_prop
    have bottom : Continuous fun x : ℝ => x ^ 2 + y ^ 2 := by fun_prop
    have pos (x : ℝ) : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    exact top.div bottom pos

/-- On the diagonal the function is `1/2`, except at the corner. -/
theorem g_diagonal {x : ℝ} (hx : x ≠ 0) : g x x = 1 / 2 := by
  rw [g, ite_eq_right fun h => hx h.1]
  field_simp
  norm_num

theorem not_continuous : ¬ ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (0, 0) := by
  intro h
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 := h.tendsto.comp (t.prodMk_nhds t)
  have e : (fun p : ℝ × ℝ => g p.1 p.2) ∘ (fun n : ℕ => (1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1)))
      = fun _ => 1 / 2 := funext fun n => g_diagonal (by positivity)
  rw [e] at h1
  have := tendsto_nhds_unique tendsto_const_nhds h1
  simp [g] at this

/-- There is no value at the corner: on the diagonal stands `1/2`, and along a late row the entries
go to `0`. -/
theorem no_corner : ¬ ∃ L : ℝ, ∀ ε > 0, ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, 1 ≤ m → 1 ≤ n →
    |entry m n - L| < ε := by
  rintro ⟨L, h⟩
  obtain ⟨K, hK⟩ := h (1 / 8) (by norm_num)
  have diag := hK (K + 1) (by omega) (K + 1) (by omega) (by omega) (by omega)
  rw [diagonal (by omega)] at diag
  have row : |0 - L| ≤ 1 / 8 := by
    refine le_of_tendsto ((limit_n (K + 1)).sub_const L).abs ?_
    filter_upwards [eventually_ge_atTop (K + 1)] with n hn
    exact (hK (K + 1) (by omega) n (by omega) (by omega) (by omega)).le
  linarith [(abs_lt.1 diag).2, (abs_le.1 row).1]

/-- The claim `m7`. -/
theorem certificate :
    -- all limits of the rows and of the columns are 0, and so both limits in two steps are 0
    (∀ m : ℕ, 1 ≤ m → Tendsto (fun n => entry m n) atTop (𝓝 0)) ∧
    (∀ n : ℕ, 1 ≤ n → Tendsto (fun m => entry m n) atTop (𝓝 0)) ∧
    -- the bound of the text
    (∀ m n : ℕ, 1 ≤ m → 0 ≤ entry m n ∧ entry m n ≤ n / m) ∧
    -- on the diagonal stands 1/2
    (∀ n : ℕ, 1 ≤ n → entry n n = 1 / 2) ∧
    -- there is no value at the corner
    (¬ ∃ L : ℝ, ∀ ε > 0, ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, 1 ≤ m → 1 ≤ n → |entry m n - L| < ε) ∧
    -- the limit for `n → ∞` is not uniform in `m`
    (¬ UniformRows entry fun _ => 0) ∧
    -- with `x = 1/m` and `y = 1/n` the table is the function `xy / (x² + y²)`
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → entry m n = g (1 / m) (1 / n)) ∧
    -- which is continuous in each variable for each fixed value of the other
    (∀ y, Continuous fun x => g x y) ∧ (∀ x, Continuous fun y => g x y) ∧
    -- and not continuous at (0, 0)
    ¬ ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (0, 0) := by
  refine ⟨fun m _ => limit_n m, fun n _ => limit_m n, fun m n hm => entry_bounds hm n,
    fun n hn => diagonal hn, no_corner, not_uniform, fun m n hm hn => ?_, continuous_first,
    fun x => ?_, not_continuous⟩
  · have pm : (0 : ℝ) < m := by exact_mod_cast hm
    have pn : (0 : ℝ) < n := by exact_mod_cast hn
    rw [g, ite_eq_right fun h => (one_div_pos.2 pm).ne' h.1, entry]
    field_simp
    ring
  · simpa only [g_symm x] using continuous_first x

end Arche.Developments.SyrupAndWater.Claim7
