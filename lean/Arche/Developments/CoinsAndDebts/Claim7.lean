import Arche.Lessons.First.W5Exchange.FalseSums
import Arche.Lessons.First.W5Exchange.Termwise

set_option autoImplicit false

namespace Arche.Developments.CoinsAndDebts.Claim7

open Filter Topology Finset
open Arche.Lessons.First.W5Near.Series Arche.Lessons.First.W5Exchange
open Arche.Lessons.First.W5Exchange.FalseSums (SumsTo coin)

/-!
Certificate for the claim `m7` of `dev.ana.exchange.double-sum.coins-and-debts`, stated in the
section "The coin that walks away".

For the coin, rows and places are numbered from `1`: `coin n k` is `1` for `k = n` and `0` otherwise,
and `SumsTo v s` says that `v 1 + ⋯ + v N` goes to `s`. In the general theorem rows and places are
numbered from `0`: `ConvergesTo v s` says that `v 0 + ⋯ + v (N - 1)` goes to `s`. The heaps of the
bank are numbered from `0` in the text too.
-/

/-- The argument of the text. Let `K` places hold all but less than `ε` of the ceilings. From some
row on the row sum differs by less than `3 ε` from the sum of the limits. -/
theorem three_eps {V : Type*} [NormedAddCommGroup V] {a : ℕ → ℕ → V} {l r : ℕ → V} {t : V}
    {M : ℕ → ℝ} {T : ℝ} (ha : ∀ n k, ‖a n k‖ ≤ M k) (hM : ConvergesTo M T)
    (hl : ∀ k, Tendsto (fun n => a n k) atTop (𝓝 (l k))) (hr : ∀ n, ConvergesTo (a n) (r n))
    (ht : ConvergesTo l t) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ‖r n - t‖ < 3 * ε := by
  have hle : ∀ k, ‖l k‖ ≤ M k := fun k => le_of_tendsto' (hl k).norm fun n => ha n k
  -- choose `K`, and keep it
  obtain ⟨K, hK⟩ := (hM.eventually (lt_mem_nhds (sub_lt_self T hε))).exists
  -- the terms with `k ≥ K` add up to less than `ε` in size in every row, and in the row of the limits
  have h1 : ∀ n, ‖r n - ∑ k ∈ range K, a n k‖ < ε := fun n =>
    (Majorant.remainder_le (f := fun k n => a n k) (s := n) (fun k n => ha n k) hM K
      (Shared.tail (hr n) K)).trans_lt (by linarith)
  have h2 : ‖t - ∑ k ∈ range K, l k‖ < ε :=
    (Majorant.remainder_le (f := fun k (_ : Unit) => l k) (s := ()) (fun k _ => hle k) hM K
      (Shared.tail ht K)).trans_lt (by linarith)
  -- there are only `K` places with `k < K`
  have h3 : Tendsto (fun n => ‖∑ k ∈ range K, a n k - ∑ k ∈ range K, l k‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_finsetSum _ fun k _ => hl k)
  filter_upwards [h3.eventually (gt_mem_nhds hε)] with n hn
  calc ‖r n - t‖ = ‖(r n - ∑ k ∈ range K, a n k) + (∑ k ∈ range K, a n k - ∑ k ∈ range K, l k)
          - (t - ∑ k ∈ range K, l k)‖ := by congr 1; abel
    _ ≤ ‖r n - ∑ k ∈ range K, a n k‖ + ‖∑ k ∈ range K, a n k - ∑ k ∈ range K, l k‖
          + ‖t - ∑ k ∈ range K, l k‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < 3 * ε := by linarith [h1 n]

/-- A limit under a ceiling. -/
theorem ceiling {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] {a : ℕ → ℕ → V} {l : ℕ → V}
    {M : ℕ → ℝ} {T : ℝ} (ha : ∀ n k, ‖a n k‖ ≤ M k) (hM : ConvergesTo M T)
    (hl : ∀ k, Tendsto (fun n => a n k) atTop (𝓝 (l k))) :
    ∃ (r : ℕ → V) (t : V), (∀ n, ConvergesTo (a n) (r n)) ∧
      ConvergesAbsolutely l ∧ ConvergesTo l t ∧ Tendsto r atTop (𝓝 t) := by
  choose r hr using fun n =>
    converges (Majorant.absolutely (f := fun k n => a n k) (fun k n => ha n k) hM n)
  have habs := Termwise.limits_absolutely ha hM hl
  obtain ⟨t, ht⟩ := converges habs
  refine ⟨r, t, hr, habs, ht, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [three_eps ha hM hl hr ht (ε := ε / 3) (by positivity)] with n hn
  rw [dist_zero_right, norm_norm]
  linarith

/-- The heap number `k` of the bank that pays the rate `x` in `n ≥ 1` parts. It is `0` for `k > n`. The row
`n = 0` has no meaning for the bank, and it plays no part in the limit. -/
noncomputable def heap (x : ℝ) (n k : ℕ) : ℝ := (n.choose k : ℝ) * x ^ k / (n : ℝ) ^ k

theorem heap_cast (x : ℝ) (n k : ℕ) : Termwise.entry x n k = (heap x n k : ℝ) := by
  rw [Termwise.entry, heap, mul_div_assoc]
  push_cast
  rfl

theorem heap_bound (x : ℝ) (n k : ℕ) : |heap x n k| ≤ |x| ^ k / (k.factorial : ℝ) := by
  have h := Termwise.bound x n k
  rwa [heap_cast, Complex.norm_real, Complex.norm_real] at h

theorem heap_limit (x : ℝ) (k : ℕ) :
    Tendsto (fun n => heap x n k) atTop (𝓝 (x ^ k / (k.factorial : ℝ))) := by
  have h := (Complex.continuous_re.tendsto _).comp (Termwise.column x k)
  have e : ((x : ℂ) ^ k / (k.factorial : ℂ)) = ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e, Complex.ofReal_re] at h
  exact h.congr fun n => by simp only [Function.comp_apply, heap_cast, Complex.ofReal_re]

theorem heap_row (x : ℝ) (n : ℕ) : ConvergesTo (heap x n) ((1 + x / n) ^ n) := by
  have h := (Complex.continuous_re.tendsto _).comp (Termwise.row x n)
  have e : (1 + (x : ℂ) / n) ^ n = (((1 + x / n) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.ofReal_re] at h
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, heap_cast, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- The claim `m7`. -/
theorem certificate :
    -- the coin that walks away: all row sums are `1`, all columns go to `0`
    (∀ n ≥ 1, SumsTo (coin n) 1) ∧
    (∀ k ≥ 1, Tendsto (fun n => coin n k) atTop (𝓝 0)) ∧
    -- `1` is a ceiling at each place, every ceiling is at least `1` there,
    (∀ n k, |coin n k| ≤ 1) ∧
    (∀ M : ℕ → ℝ, (∀ n ≥ 1, ∀ k ≥ 1, |coin n k| ≤ M k) → (∀ k ≥ 1, 1 ≤ M k) ∧
      -- and so no ceiling has a finite sum
      ¬ ∃ T, SumsTo M T) ∧
    -- a limit under a ceiling, for entries in a complete normed space such as the real numbers
    (∀ (V : Type*) [NormedAddCommGroup V] [CompleteSpace V] (a : ℕ → ℕ → V) (l : ℕ → V)
      (M : ℕ → ℝ), (∀ n k, ‖a n k‖ ≤ M k) → (∃ T, ConvergesTo M T) →
      (∀ k, Tendsto (fun n => a n k) atTop (𝓝 (l k))) →
      ∃ (r : ℕ → V) (t : V), (∀ n, ConvergesTo (a n) (r n)) ∧
        ConvergesAbsolutely l ∧ ConvergesTo l t ∧ Tendsto r atTop (𝓝 t)) ∧
    -- the bank, for every real rate `x`
    (∀ x : ℝ,
      -- the ceiling
      (∀ n : ℕ, n ≥ 1 → ∀ k, |(n.choose k : ℝ) * x ^ k / (n : ℝ) ^ k| ≤ |x| ^ k / (k.factorial : ℝ)) ∧
      (∃ T, ConvergesTo (fun k => |x| ^ k / (k.factorial : ℝ)) T) ∧
      -- the limit of every heap
      (∀ k, Tendsto (fun n : ℕ => (n.choose k : ℝ) * x ^ k / (n : ℝ) ^ k) atTop
        (𝓝 (x ^ k / (k.factorial : ℝ)))) ∧
      -- and the limit of `(1 + x/n)^n`
      ∃ e : ℝ, ConvergesTo (fun k => x ^ k / (k.factorial : ℝ)) e ∧
        Tendsto (fun n : ℕ => (1 + x / n) ^ n) atTop (𝓝 e)) := by
  refine ⟨fun n hn => FalseSums.coin_row hn, fun k _ => FalseSums.coin_column k, fun n k => ?_,
    fun M hM => ?_, ?_, fun x => ?_⟩
  · unfold coin
    split_ifs <;> simp
  · obtain ⟨h1, h2⟩ := FalseSums.bound_diverges (M := M)
      fun n k hn hk => (le_abs_self _).trans (hM n hn k hk)
    exact ⟨h1, fun ⟨T, hT⟩ => not_tendsto_nhds_of_tendsto_atTop h2 T hT⟩
  · rintro V _ _ a l M ha ⟨T, hT⟩ hl
    exact ceiling ha hT hl
  · have hM : ConvergesTo (fun k => |x| ^ k / (k.factorial : ℝ))
        (∑' k, |x| ^ k / (k.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial |x|).hasSum.tendsto_sum_nat
    obtain ⟨r, e, hr, -, he, hlim⟩ := ceiling (heap_bound x) hM (heap_limit x)
    refine ⟨fun n _ k => heap_bound x n k, ⟨_, hM⟩, heap_limit x, e, he, hlim.congr fun n => ?_⟩
    exact tendsto_nhds_unique (hr n) (heap_row x n)

end Arche.Developments.CoinsAndDebts.Claim7
