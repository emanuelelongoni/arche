import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.series.blocks.over-the-edge`, stated in the opening and
in the section "What one more book gives".

Books of length 1 and equal weight are numbered `1, 2, …, n` from the top. Places are measured on a
line that points away from the table, and the edge of the table is at the place `t`. A pile is
given by the places `r k` of the right ends of its books.
-/

open Finset

/-- The centre of gravity of the book with number `i`. It is taken to be in the middle, half a length
behind the right end. -/
noncomputable def centre (r : ℕ → ℝ) (i : ℕ) : ℝ := r i - 1 / 2

/-- The mean of the centres of the books `1, …, k`: their common centre of gravity, since the weights
are equal. -/
noncomputable def meanCentre (r : ℕ → ℝ) (k : ℕ) : ℝ := (∑ i ∈ Icc 1 k, centre r i) / k

/-- The pile of the text: the right end of book `n` is `1/(2n)` beyond the edge `t` of the table,
and that of every other book `k` is `1/(2k)` beyond the right end of book `k + 1`. -/
def Pile (n : ℕ) (t : ℝ) (r : ℕ → ℝ) : Prop :=
  r n = t + 1 / (2 * (n : ℝ)) ∧ ∀ k, 1 ≤ k → k < n → r k = r (k + 1) + 1 / (2 * (k : ℝ))

/-- The computation behind the claim, with the table counted as one more book. -/
theorem aux (f : ℕ → ℝ) (n : ℕ) (h : ∀ k, 1 ≤ k → k ≤ n → f k = f (k + 1) + 1 / (2 * (k : ℝ))) :
    ∀ k ≤ n, ∑ i ∈ Icc 1 k, centre f i = k * f (k + 1) ∧
      f 1 = f (k + 1) + 1 / 2 * ∑ i ∈ Icc 1 k, 1 / (i : ℝ) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e := h (k + 1) (by omega) hk
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), h1, h2, centre, e]
    push_cast
    constructor <;> field_simp <;> ring

/-- The claim `m1`. -/
theorem certificate :
    -- in the pile of `n` books
    (∀ (n : ℕ) (t : ℝ) (r : ℕ → ℝ), 1 ≤ n → Pile n t r →
      -- the mean of the centres of the first `k` books is at the right end of the next one
      (∀ k, 1 ≤ k → k < n → meanCentre r k = r (k + 1)) ∧
      -- the mean of all centres is at the edge of the table
      meanCentre r n = t ∧
      -- and the top book reaches half of `1 + 1/2 + ⋯ + 1/n` beyond the edge
      r 1 = t + 1 / 2 * ∑ i ∈ Icc 1 n, 1 / (i : ℝ)) ∧
    -- there is such a pile for every `n`
    (∀ (n : ℕ) (t : ℝ), ∃ r, Pile n t r) ∧
    -- one more book under a pile whose mean is at the right end of the new book
    (∀ (n : ℕ) (r : ℕ → ℝ), 2 ≤ n → meanCentre r (n - 1) = r n →
      meanCentre r n = r n - 1 / (2 * (n : ℝ))) ∧
    -- (the first book has no pile above it)
    (∀ r : ℕ → ℝ, meanCentre r 1 = r 1 - 1 / (2 * ((1 : ℕ) : ℝ))) ∧
    -- the reach for 1, 2, 3 and 4 books
    (∀ (t : ℝ) (r : ℕ → ℝ), (Pile 1 t r → r 1 - t = 1 / 2) ∧ (Pile 2 t r → r 1 - t = 3 / 4) ∧
      (Pile 3 t r → r 1 - t = 11 / 12) ∧ (Pile 4 t r → r 1 - t = 25 / 24)) := by
  have main : ∀ (n : ℕ) (t : ℝ) (r : ℕ → ℝ), 1 ≤ n → Pile n t r →
      (∀ k, 1 ≤ k → k < n → meanCentre r k = r (k + 1)) ∧ meanCentre r n = t ∧
      r 1 = t + 1 / 2 * ∑ i ∈ Icc 1 n, 1 / (i : ℝ) := by
    rintro n t r hn ⟨hr, hk⟩
    let f : ℕ → ℝ := fun i => if i ≤ n then r i else t
    have fr : ∀ i ≤ n, f i = r i := fun i hi => by simp [f, hi]
    have ft : f (n + 1) = t := by simp [f]
    have a := aux f n (by
      intro k h1 h2
      rcases h2.lt_or_eq with h | rfl
      · rw [fr k h2, fr (k + 1) h, hk k h1 h]
      · rw [fr k h2, ft, hr])
    have c : ∀ k ≤ n, 1 ≤ k → meanCentre r k = f (k + 1) := by
      intro k h1 h2
      have : ∑ i ∈ Icc 1 k, centre r i = ∑ i ∈ Icc 1 k, centre f i :=
        sum_congr rfl fun i hi => by rw [centre, centre, fr i ((mem_Icc.1 hi).2.trans h1)]
      have pos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [meanCentre, this, (a k h1).1, mul_div_cancel_left₀ _ pos]
    refine ⟨fun k h1 h2 => (c k h2.le h1).trans (fr _ h2), (c n le_rfl hn).trans ft, ?_⟩
    rw [← fr 1 hn, (a n le_rfl).2, ft]
  refine ⟨main, ?_, ?_, ?_, ?_⟩
  · intro n t
    refine ⟨fun k => t + ∑ i ∈ Icc k n, 1 / (2 * (i : ℝ)), by simp, fun k _ h => ?_⟩
    simp only
    rw [← Finset.sum_Ioc_add_eq_sum_Icc (f := fun i : ℕ => 1 / (2 * (i : ℝ))) h.le, ← add_assoc,
      show Ioc k n = Icc (k + 1) n by ext i; simp]
  · intro n r hn h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [Nat.add_sub_cancel, meanCentre, div_eq_iff pos.ne'] at h
    rw [meanCentre, sum_Icc_succ_top (by omega), h, centre]
    push_cast
    field_simp
    ring
  · intro r
    simp [meanCentre, centre]
  · intro t r
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · rw [(main _ t r (by norm_num) h).2.2]
      norm_num [sum_Icc_succ_top]

end Arche.Developments.OverTheEdge.Claim1
