import Arche.Lessons.First.W5Exchange.FalseLimits

set_option autoImplicit false

namespace Arche.Developments.SyrupAndWater.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.exchange.limits.syrup-and-water`, stated in the opening
and in the section "The value at the corner".

`share m n = m / (m + n)` is the share of syrup in a mixture of `m` parts of syrup and `n` parts of
water.
-/

open Filter Topology
open Arche.Lessons.First.W5Exchange.FalseLimits

/-- The claim `m1`. -/
theorem certificate :
    -- the table is the one of the text
    (∀ m n : ℕ, share m n = (m : ℝ) / (m + n)) ∧
    -- the limits of the rows are 0, the limits of the columns are 1
    (∀ m : ℕ, 1 ≤ m → Tendsto (fun n => share m n) atTop (𝓝 0)) ∧
    (∀ n : ℕ, 1 ≤ n → Tendsto (fun m => share m n) atTop (𝓝 1)) ∧
    -- every real number from 0 to 1 can be brought to the corner as a limit
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ m n : ℕ → ℕ, (∀ k, 1 ≤ m k ∧ 1 ≤ n k) ∧
      Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧
      Tendsto (fun k => share (m k) (n k)) atTop (𝓝 t)) ∧
    -- a rational number strictly between 0 and 1 even as the share of all the mixtures
    (∀ t : ℚ, 0 < t → t < 1 → ∃ m n : ℕ → ℕ, (∀ k, 1 ≤ m k ∧ 1 ≤ n k) ∧
      Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧ ∀ k, share (m k) (n k) = t) ∧
    -- with three times as much water as syrup the share is 1/4
    (∀ m : ℕ, 1 ≤ m → share m (3 * m) = 1 / 4) ∧
    -- the corner has no value
    ¬ ∃ L : ℝ, ∀ ε > 0, ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, 1 ≤ m → 1 ≤ n → |share m n - L| < ε := by
  refine ⟨fun _ _ => rfl, fun m _ => share_row m, fun n _ => share_column n, ?_, ?_, ?_, ?_⟩
  · intro t h0 h1
    choose m hm n hn h using fun k : ℕ =>
      share_near h0 h1 (k + 1) (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
    refine ⟨m, n, fun k => ⟨by have := hm k; omega, by have := hn k; omega⟩,
      tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hm k)) tendsto_id,
      tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hn k)) tendsto_id, ?_⟩
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    exact (h k).le
  · intro t h0 h1
    choose m hm n hn h using fun k : ℕ => share_any_rational h0 h1 (k + 1)
    exact ⟨m, n, fun k => ⟨by have := hm k; omega, by have := hn k; omega⟩,
      tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hm k)) tendsto_id,
      tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hn k)) tendsto_id, h⟩
  · intro m hm
    have p : (0 : ℝ) < m := by exact_mod_cast hm
    rw [share]
    push_cast
    field_simp
    norm_num
  · rintro ⟨L, h⟩
    obtain ⟨K, hK⟩ := h (1 / 8) (by norm_num)
    -- two mixtures that are kept, with the shares 1/4 and 1/2
    obtain ⟨m, hm, n, hn, e⟩ := share_any_rational (q := 1 / 4) (by norm_num) (by norm_num) (K + 1)
    obtain ⟨m', hm', n', hn', e'⟩ :=
      share_any_rational (q := 1 / 2) (by norm_num) (by norm_num) (K + 1)
    have a := abs_lt.1 (hK m (by omega) n (by omega) (by omega) (by omega))
    have b := abs_lt.1 (hK m' (by omega) n' (by omega) (by omega) (by omega))
    rw [e] at a
    rw [e'] at b
    push_cast at a b
    linarith [a.1, a.2, b.1, b.2]

end Arche.Developments.SyrupAndWater.Claim1
