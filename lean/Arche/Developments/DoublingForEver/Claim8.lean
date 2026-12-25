import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.DoublingForEver.Claim8

open Filter Finset Topology

/-!
Certificate for the claim `m8` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the section
"To the other side": no averages with weights that are not negative give `-1` to `1 + 2 + 4 + 8 + ...`.

`HasSum (fun k => w k * s k) y` says that the average of the `s k` with the weights `w k` exists and is
`y`. The averages may be numbered in any way `L`: by `n = 0, 1, 2, …`, by `t → ∞`, by `x → 1`.
-/

/-- An average is large if the late numbers are large and the early weights are small. -/
lemma lower {w s : ℕ → ℝ} {y M : ℝ} (N : ℕ) (h0 : ∀ k, 0 ≤ w k) (h1 : HasSum w 1)
    (hs : ∀ k, 0 ≤ s k) (hM : ∀ k, N ≤ k → M ≤ s k) (hy : HasSum (fun k => w k * s k) y) :
    M * (1 - ∑ k ∈ range N, w k) ≤ y := by
  have late := (hasSum_nat_add_iff' N).2 h1
  refine (hasSum_le (fun k => ?_) (late.mul_left M) ((hasSum_nat_add_iff' N).2 hy)).trans
    (sub_le_self _ (sum_nonneg fun k _ => mul_nonneg (h0 k) (hs k)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hM _ (Nat.le_add_left N k)) (h0 _)

/-- The claim `m8`. -/
theorem certificate :
    -- an average of numbers that are at least 1 is at least 1
    (∀ w s : ℕ → ℝ, (∀ k, 0 ≤ w k) → HasSum w 1 → (∀ k, 1 ≤ s k) →
      ∀ y, HasSum (fun k => w k * s k) y → 1 ≤ y) ∧
    -- the partial sums of `1 + 2 + 4 + ...` are such numbers
    (∀ k : ℕ, ∑ i ∈ range (k + 1), (2 : ℝ) ^ i = 2 ^ (k + 1) - 1 ∧ (1 : ℝ) ≤ 2 ^ (k + 1) - 1) ∧
    -- their averages with fading weights, if they exist, pass every bound; so they do not go to `-1`,
    -- nor to any other number
    (∀ (ι : Type) (L : Filter ι) (w : ι → ℕ → ℝ) (y : ι → ℝ), (∀ i k, 0 ≤ w i k) →
      (∀ i, HasSum (w i) 1) → (∀ k, Tendsto (fun i => w i k) L (𝓝 0)) →
      (∀ i, HasSum (fun k => w i k * (2 ^ (k + 1) - 1)) (y i)) →
      Tendsto y L atTop ∧ (L.NeBot → ∀ l, ¬ Tendsto y L (𝓝 l))) := by
  have big (k : ℕ) : (1 : ℝ) ≤ 2 ^ (k + 1) - 1 := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  refine ⟨fun w s h0 h1 hs y hy => ?_, fun k => ⟨?_, big k⟩, fun ι L w y h0 h1 h2 hy => ?_⟩
  · simpa using lower 0 h0 h1 (fun k => zero_le_one.trans (hs k)) (fun k _ => hs k) hy
  · rw [geom_sum_eq (by norm_num)]
    norm_num
  · have up : Tendsto y L atTop := by
      refine tendsto_atTop.2 fun b => ?_
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * |b| + 1) (one_lt_two (α := ℝ))
      have early : Tendsto (fun i => ∑ k ∈ range N, w i k) L (𝓝 0) := by
        simpa using tendsto_finsetSum (range N) fun k _ => h2 k
      filter_upwards [early.eventually (gt_mem_nhds (half_pos zero_lt_one))] with i hi
      have := lower (M := 2 * |b|) N (h0 i) (h1 i) (fun k => zero_le_one.trans (big k))
        (fun k hk => by
          have : (2 : ℝ) ^ N ≤ 2 ^ (k + 1) := pow_le_pow_right₀ one_le_two (by omega)
          linarith) (hy i)
      nlinarith [le_abs_self b, abs_nonneg b]
    exact ⟨up, fun _ l => not_tendsto_nhds_of_tendsto_atTop up l⟩

end Arche.Developments.DoublingForEver.Claim8
