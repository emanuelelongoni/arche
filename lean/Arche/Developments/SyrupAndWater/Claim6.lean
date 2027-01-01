import Arche.Lessons.First.W5Exchange.Limits
import Arche.Lessons.First.W5Exchange.Table

set_option autoImplicit false

namespace Arche.Developments.SyrupAndWater.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.exchange.limits.syrup-and-water`, stated in the exercise
"The other edge".

The rows and columns are numbered from 1. `UniformRows a b` says that `a m n → b m` for `n → ∞`
uniformly in `m`: for every `ε > 0` one `N` serves for all rows.
-/

open Filter Topology Set
open Arche.Lessons.First.W5Exchange
open Arche.Lessons.First.W5Exchange.Table (UniformRows)

/-- The places on one side of the square: `0` and all `1/m` with `m ≥ 1`. -/
def side : Set ℝ := {x | x = 0 ∨ ∃ m : ℕ, 1 ≤ m ∧ x = 1 / m}

/-- The number of the place `1/m`, and `0` for the place `0`. -/
noncomputable def number (x : ℝ) : ℕ := ⌊x⁻¹⌋₊

theorem number_place (m : ℕ) : number (1 / m) = m := by
  rw [number, one_div, inv_inv, Nat.floor_natCast]

theorem place_ne_zero {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) / m ≠ 0 := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

/-- The table with its two edges and its corner as one function. Only its values at the places
`side ×ˢ side` have a meaning. -/
noncomputable def whole (a : ℕ → ℕ → ℝ) (b c : ℕ → ℝ) (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then if p.2 = 0 then L else c (number p.2)
  else if p.2 = 0 then b (number p.1) else a (number p.1) (number p.2)

section values

variable (a : ℕ → ℕ → ℝ) (b c : ℕ → ℝ) (L : ℝ)

theorem whole_corner : whole a b c L (0, 0) = L := by simp [whole]

theorem whole_row {m : ℕ} (hm : 1 ≤ m) : whole a b c L (1 / m, 0) = b m := by
  rw [whole, ite_eq_right (place_ne_zero hm), ite_eq_left rfl, number_place]

theorem whole_column {n : ℕ} (hn : 1 ≤ n) : whole a b c L (0, 1 / n) = c n := by
  rw [whole, ite_eq_left rfl, ite_eq_right (place_ne_zero hn), number_place]

theorem whole_inside {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    whole a b c L (1 / m, 1 / n) = a m n := by
  rw [whole, ite_eq_right (place_ne_zero hm), ite_eq_right (place_ne_zero hn), number_place,
    number_place]

end values

/-- Close to the place `1/m` there is no other place. -/
theorem alone {m : ℕ} (hm : 1 ≤ m) : ∀ᶠ x : ℝ in 𝓝[side] (1 / (m : ℝ)), x = 1 / m := by
  have cont : ContinuousAt (fun x : ℝ => x⁻¹) (1 / (m : ℝ)) := continuousAt_inv₀ (place_ne_zero hm)
  have h1 := Metric.tendsto_nhds.1 cont.tendsto 1 one_pos
  have h2 := isOpen_ne.mem_nhds (place_ne_zero hm)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
    with x hx hx0 hs
  obtain rfl | ⟨k, -, rfl⟩ := hs
  · exact absurd rfl hx0
  · simp only [one_div, inv_inv, Real.dist_eq] at hx
    have : |(k : ℤ) - m| < 1 := by exact_mod_cast hx
    rw [Int.abs_lt_one_iff] at this
    rw [show k = m by omega]

/-- Close to `0` there are only `0` and places with a large number. -/
theorem late (K : ℕ) : ∀ᶠ x : ℝ in 𝓝[side] 0, x = 0 ∨ ∃ m : ℕ, 1 ≤ m ∧ K ≤ m ∧ x = 1 / m := by
  have h := gt_mem_nhds (show (0 : ℝ) < 1 / ((K : ℝ) + 1) by positivity)
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with x hx hs
  obtain rfl | ⟨k, hk, rfl⟩ := hs
  · exact Or.inl rfl
  · refine Or.inr ⟨k, hk, ?_, rfl⟩
    have p : (0 : ℝ) < k := by exact_mod_cast hk
    have := (one_div_lt_one_div p (by positivity)).1 hx
    exact_mod_cast (by linarith : (K : ℝ) ≤ k)

/-- The third part of the exercise: the late columns are near `L` anyway, and only finitely many
columns are left. -/
theorem uniform_columns {a : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {L : ℝ}
    (corner : ∀ ε > 0, ∃ K, 1 ≤ K ∧ ∀ m ≥ K, ∀ n ≥ K, |a m n - L| < ε)
    (hc : ∀ n, 1 ≤ n → Tendsto (fun m => a m n) atTop (𝓝 (c n))) (hL : Tendsto c atTop (𝓝 L)) :
    ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ n, 1 ≤ n → |a m n - c n| < ε := by
  intro ε hε
  obtain ⟨K₁, -, h₁⟩ := corner (ε / 2) (half_pos hε)
  obtain ⟨K₂, h₂⟩ := Metric.tendsto_atTop.1 hL (ε / 2) (half_pos hε)
  let K := max K₁ K₂
  -- one place for the columns before `K`
  have few : ∀ᶠ m in atTop, ∀ n ∈ Finset.Ico 1 K, |a m n - c n| < ε :=
    (Finset.eventually_all _).2 fun n hn =>
      (Metric.tendsto_nhds.1 (hc n (Finset.mem_Ico.1 hn).1) ε hε)
  obtain ⟨M, hM⟩ := eventually_atTop.1 few
  refine ⟨max M K, fun m hm n hn => ?_⟩
  rcases lt_or_ge n K with h | h
  · exact hM m (le_of_max_le_left hm) n (Finset.mem_Ico.2 ⟨hn, h⟩)
  · have e₁ := h₁ m (by omega) n (by omega)
    have e₂ := h₂ n (by omega)
    rw [Real.dist_eq, abs_sub_comm] at e₂
    calc |a m n - c n| ≤ |a m n - L| + |L - c n| := abs_sub_le _ _ _
      _ < ε := by linarith

/-- The claim `m6`. -/
theorem certificate (a : ℕ → ℕ → ℝ) (b c : ℕ → ℝ) (rows : UniformRows a b)
    (columns : ∀ n, 1 ≤ n → Tendsto (fun m => a m n) atTop (𝓝 (c n))) :
    ∃ L : ℝ,
      -- the limits of the rows and those of the columns converge to the same number
      Tendsto b atTop (𝓝 L) ∧ Tendsto c atTop (𝓝 L) ∧
      -- it is the value at the corner
      (∀ ε > 0, ∃ K, 1 ≤ K ∧ ∀ m ≥ K, ∀ n ≥ K, |a m n - L| < ε) ∧
      -- the limits of the columns are uniform too
      (∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ n, 1 ≤ n → |a m n - c n| < ε) ∧
      -- the table with both edges and the corner is one function, continuous on `side ×ˢ side`
      ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (side ×ˢ side) ∧ F (0, 0) = L ∧
        (∀ m : ℕ, 1 ≤ m → F (1 / m, 0) = b m) ∧ (∀ n : ℕ, 1 ≤ n → F (0, 1 / n) = c n) ∧
        ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → F (1 / m, 1 / n) = a m n := by
  -- the theorem on the exchange, for the table without the row and the column 0
  obtain ⟨L, hc, hb⟩ := Limits.double_sequence (u := fun m n => a (m + 1) (n + 1))
    (b := fun m => b (m + 1)) (L := fun n => c (n + 1))
    (fun ε hε => (rows ε hε).imp fun N h n hn m => h (n + 1) (by omega) (m + 1) (by omega))
    fun n => (tendsto_add_atTop_iff_nat (f := fun m => a m (n + 1)) 1).2 (columns _ (by omega))
  rw [tendsto_add_atTop_iff_nat (f := c)] at hc
  rw [tendsto_add_atTop_iff_nat (f := b)] at hb
  have corner (ε : ℝ) (hε : ε > 0) := Table.joint_limit rows hb hε
  have cols := uniform_columns corner columns hc
  refine ⟨L, hb, hc, corner, cols, whole a b c L, ?_, whole_corner a b c L,
    fun m => whole_row a b c L, fun n => whole_column a b c L, fun m n => whole_inside a b c L⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  rw [nhdsWithin_prod_eq]
  obtain rfl | ⟨m, hm, rfl⟩ : x = 0 ∨ ∃ m : ℕ, 1 ≤ m ∧ x = 1 / m := hx <;>
    obtain rfl | ⟨n, hn, rfl⟩ : y = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ y = 1 / n := hy
  · -- at the corner
    obtain ⟨K₀, -, h₀⟩ := corner ε hε
    obtain ⟨K₁, h₁⟩ := Metric.tendsto_atTop.1 hb ε hε
    obtain ⟨K₂, h₂⟩ := Metric.tendsto_atTop.1 hc ε hε
    let K := max K₀ (max K₁ K₂)
    filter_upwards [(late K).prod_mk (late K)]
    rintro ⟨x, y⟩ ⟨rfl | ⟨m, hm, hmK, rfl⟩, rfl | ⟨n, hn, hnK, rfl⟩⟩
    · simpa using hε
    · rw [whole_corner, whole_column _ _ _ _ hn]
      exact h₂ n (by omega)
    · rw [whole_corner, whole_row _ _ _ _ hm]
      exact h₁ m (by omega)
    · rw [whole_corner, whole_inside _ _ _ _ hm hn]
      exact h₀ m (by omega) n (by omega)
  · -- on the lower edge
    obtain ⟨M, hM⟩ := cols ε hε
    filter_upwards [(late M).prod_mk (alone hn)]
    rintro ⟨x, y⟩ ⟨rfl | ⟨m, hm, hmM, rfl⟩, rfl⟩
    · simpa using hε
    · rw [whole_column _ _ _ _ hn, whole_inside _ _ _ _ hm hn]
      exact hM m hmM n hn
  · -- on the right edge
    obtain ⟨N, hN⟩ := rows ε hε
    filter_upwards [(alone hm).prod_mk (late N)]
    rintro ⟨x, y⟩ ⟨rfl, rfl | ⟨n, hn, hnN, rfl⟩⟩
    · simpa using hε
    · rw [whole_row _ _ _ _ hm, whole_inside _ _ _ _ hm hn]
      exact hN n hnN m hm
  · -- inside the table
    filter_upwards [(alone hm).prod_mk (alone hn)]
    rintro ⟨x, y⟩ ⟨rfl, rfl⟩
    simpa using hε

end Arche.Developments.SyrupAndWater.Claim6
