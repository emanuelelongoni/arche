import Arche.Lessons.Nonstandard.Calculus
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

open Filter Topology
open Arche.Lessons.Nonstandard.Shared
namespace Arche.Lessons.Nonstandard.Mean
noncomputable section

variable {U : Ultrafilter ℕ}

/-- `n ↦ x₁ + ⋯ + xₙ`; the sequence is numbered from `0`, so that `x k` is `xₖ₊₁`. -/
def sum (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, x k

/-- `L_N(x)`: the standard part of `1/N` times the value at `N` of the extension of the sums. -/
def L (N : Hyper U) (x : ℕ → ℝ) : ℝ := st (1 / N * seq (sum x) N)

def Bounded (x : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ k, |x k| ≤ C

lemma Bounded.lin {x y : ℕ → ℝ} (hx : Bounded x) (hy : Bounded y) (a b : ℝ) :
    Bounded fun k => a * x k + b * y k := by
  obtain ⟨C, hC⟩ := hx; obtain ⟨D, hD⟩ := hy
  refine ⟨|a| * C + |b| * D, fun k => (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hC k) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hD k) (abs_nonneg _))
lemma bounded_const (c : ℝ) : Bounded fun _ => c := ⟨|c|, fun _ => le_rfl⟩
lemma Bounded.shift {x : ℕ → ℝ} (hx : Bounded x) (m : ℕ) : Bounded fun k => x (k + m) :=
  hx.imp fun _ h _ => h _

/-- The average is the value at `N` of the extension of the sequence of the averages. -/
lemma average {N : Hyper U} (hN : N ∈ starNat) (x : ℕ → ℝ) :
    1 / N * seq (sum x) N = seq (fun n => 1 / (n : ℝ) * sum x n) N := by
  obtain ⟨k, rfl⟩ := exists_nat_rep hN
  rw [seq_mk, seq_mk]; rfl

/-- If `|xₖ| ≤ C`, all averages are at most `C` in absolute value. -/
lemma average_le {x : ℕ → ℝ} {C : ℝ} (hC : ∀ k, |x k| ≤ C) (n : ℕ) :
    |1 / (n : ℝ) * sum x n| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h : |sum x n| ≤ n * C := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ => hC k).trans (by simp))
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)]
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hC0
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [one_div, inv_mul_le_iff₀ hn']; exact h

/-- By transfer the average for `N` is finite. -/
lemma isFin_average {N : Hyper U} (hN : N ∈ starNat) {x : ℕ → ℝ} (hx : Bounded x) :
    IsFin (1 / N * seq (sum x) N) := by
  obtain ⟨C, hC⟩ := hx
  rw [average hN]
  obtain ⟨k, rfl⟩ := exists_nat_rep hN
  rw [seq_mk]
  exact isFin_mk.mpr ⟨C, .of_forall fun n => average_le hC _⟩

/-- Linearity. -/
theorem linear {N : Hyper U} (hN : N ∈ starNat) {x y : ℕ → ℝ} (hx : Bounded x) (hy : Bounded y)
    (a b : ℝ) : L N (fun k => a * x k + b * y k) = a * L N x + b * L N y := by
  have e : 1 / N * seq (sum fun k => a * x k + b * y k) N =
      a * (1 / N * seq (sum x) N) + b * (1 / N * seq (sum y) N) := by
    have e1 : ∀ n, sum (fun k => a * x k + b * y k) n = a * sum x n + b * sum y n := fun n => by
      simp only [sum, Finset.sum_add_distrib, Finset.mul_sum]
    obtain ⟨k, rfl⟩ := exists_nat_rep hN
    have e2 : seq (sum fun k => a * x k + b * y k) (mk fun n => (k n : ℝ) : Hyper U) =
        (a : Hyper U) * seq (sum x) (mk fun n => (k n : ℝ)) +
          (b : Hyper U) * seq (sum y) (mk fun n => (k n : ℝ)) := by
      rw [seq_mk, seq_mk, seq_mk]; simp only [e1]; rfl
    rw [e2]; ring
  have fx := isFin_average hN hx
  have fy := isFin_average hN hy
  rw [L, e, st_add ((isFin_real a).mul fx) ((isFin_real b).mul fy), st_mul (isFin_real a) fx,
    st_mul (isFin_real b) fy, st_real, st_real]
  rfl

/-- Positivity. -/
theorem positive {N : Hyper U} (hN : N ∈ starNat) {x : ℕ → ℝ} (hx : Bounded x)
    (h : ∀ k, 0 ≤ x k) : 0 ≤ L N x := by
  rw [← st_real (U := U) 0]
  refine st_mono (isFin_real 0) (isFin_average hN hx) ?_
  rw [average hN]
  obtain ⟨k, rfl⟩ := exists_nat_rep hN
  rw [seq_mk]
  exact mk_le.mpr (.of_forall fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => h k))

theorem one {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) : L N (fun _ => 1) = 1 := by
  refine st_eq ?_
  have h0 := lt_of_infinite hN hi 0
  rw [average hN]
  obtain ⟨k, rfl⟩ := exists_nat_rep hN
  rw [seq_mk]
  have : (mk fun n => 1 / (k n : ℝ) * sum (fun _ => 1) (k n) : Hyper U) = ((1 : ℝ) : Hyper U) :=
    mk_eq.mpr ((mk_lt.mp h0).mono fun n hn => by
      have : (k n : ℝ) ≠ 0 := ne_of_gt hn
      simp [sum, this])
  rw [this]; exact Near.refl _

/-- The averages of a sequence and of the shifted one differ by `(x₁ - xₙ₊₁)/n`. -/
lemma shift_difference (x : ℕ → ℝ) (n : ℕ) :
    1 / (n : ℝ) * sum x n - 1 / (n : ℝ) * sum (fun k => x (k + 1)) n = (x 0 - x n) / n := by
  have h1 := Finset.sum_range_succ x n
  rw [Finset.sum_range_succ' x n] at h1
  simp only [sum]
  rw [← mul_sub, one_div, div_eq_inv_mul]
  congr 1; linarith

/-- The difference is at most `2C/n`, and for `n = N` this is infinitesimal. -/
theorem shift {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) {x : ℕ → ℝ} (hx : Bounded x) :
    L N x = L N fun k => x (k + 1) := by
  refine st_congr (isFin_average hN (hx.shift 1)) ?_
  obtain ⟨C, hC⟩ := hx
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [average hN, average hN]
  have hlt := lt_of_infinite hN hi
  obtain ⟨k, rfl⟩ := exists_nat_rep hN
  rw [seq_mk, seq_mk]
  refine near_mk.mpr fun r hr => (mk_lt.mp (hlt (2 * C / r))).mono fun n hn => ?_
  have hn0 : (0 : ℝ) < k n := lt_of_le_of_lt (by positivity) hn
  rw [shift_difference, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  rw [div_lt_iff₀ hr] at hn
  have := (abs_sub (x 0) (x (k n))).trans (add_le_add (hC 0) (hC (k n)))
  linarith

/-- By shifting we may omit finitely many terms. -/
lemma omit_terms {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) {x : ℕ → ℝ} (hx : Bounded x)
    (m : ℕ) : L N x = L N fun k => x (k + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ih, shift hN hi (hx.shift m)]
    simp only [add_right_comm _ 1 m, add_assoc]

/-- If `xₖ ≤ c` for all `k ≥ m`, then `L_N(x) ≤ c`. -/
lemma le_of_le {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) {x : ℕ → ℝ} (hx : Bounded x)
    {c : ℝ} {m : ℕ} (h : ∀ k ≥ m, x k ≤ c) : L N x ≤ c := by
  have h1 := positive hN ((bounded_const 1).lin (hx.shift m) c (-1)) fun k => by
    linarith [h (k + m) (Nat.le_add_left _ _)]
  rw [linear hN (bounded_const 1) (hx.shift m), one hN hi, ← omit_terms hN hi hx m] at h1
  linarith

/-- If `c ≤ xₖ` for all `k ≥ m`, then `c ≤ L_N(x)`, in the same way. -/
lemma ge_of_ge {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) {x : ℕ → ℝ} (hx : Bounded x)
    {c : ℝ} {m : ℕ} (h : ∀ k ≥ m, c ≤ x k) : c ≤ L N x := by
  have h1 := positive hN ((bounded_const 1).lin (hx.shift m) (-c) 1) fun k => by
    linarith [h (k + m) (Nat.le_add_left _ _)]
  rw [linear hN (bounded_const 1) (hx.shift m), one hN hi, ← omit_terms hN hi hx m] at h1
  linarith

lemma Bounded.above {x : ℕ → ℝ} (hx : Bounded x) : IsBoundedUnder (· ≤ ·) atTop x := by
  obtain ⟨C, hC⟩ := hx
  exact isBoundedUnder_of ⟨C, fun k => (abs_le.mp (hC k)).2⟩
lemma Bounded.below {x : ℕ → ℝ} (hx : Bounded x) : IsBoundedUnder (· ≥ ·) atTop x := by
  obtain ⟨C, hC⟩ := hx
  exact isBoundedUnder_of ⟨-C, fun k => (abs_le.mp (hC k)).1⟩

theorem le_limsup {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) {x : ℕ → ℝ} (hx : Bounded x) :
    L N x ≤ limsup x atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hc hx.above)
  exact le_of_le hN hi hx fun k hk => (hm k hk).le

theorem liminf_le {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) {x : ℕ → ℝ} (hx : Bounded x) :
    liminf x atTop ≤ L N x := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hc hx.below)
  exact ge_of_ge hN hi hx fun k hk => (hm k hk).le

/-- Step 2: part (a) of the theorem on limits, for the sequence of the averages. -/
theorem averages (hU : Free U) {x : ℕ → ℝ} (hx : Bounded x) (a : ℝ) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) * sum x n) atTop (𝓝 a) ↔
      ∀ N ∈ (starNat : Set (Hyper U)), ¬ IsFin N → L N x = a := by
  rw [Calculus.limits hU]
  refine forall_congr' fun N => forall_congr' fun hN => forall_congr' fun _ => ?_
  rw [← average hN]
  refine ⟨st_eq, fun h => ?_⟩
  have := near_st (isFin_average hN hx)
  rwa [show st (1 / N * seq (sum x) N) = a from h] at this

/-- `logic.nonstandard.mean.proof`. The infinite average `L_N` on bounded sequences. -/
theorem mean (hU : Free U) :
    -- (a)
    (∀ N ∈ (starNat : Set (Hyper U)), ¬ IsFin N →
      (∀ x y, Bounded x → Bounded y → ∀ a b : ℝ,
        L N (fun k => a * x k + b * y k) = a * L N x + b * L N y) ∧
      (∀ x, Bounded x → (∀ k, 0 ≤ x k) → 0 ≤ L N x) ∧
      L N (fun _ => 1) = 1 ∧
      (∀ x, Bounded x → L N x = L N fun k => x (k + 1)) ∧
      ∀ x, Bounded x → liminf x atTop ≤ L N x ∧ L N x ≤ limsup x atTop) ∧
    -- (b)
    ∀ x, Bounded x → ∀ a : ℝ, Tendsto (fun n : ℕ => 1 / (n : ℝ) * sum x n) atTop (𝓝 a) ↔
      ∀ N ∈ (starNat : Set (Hyper U)), ¬ IsFin N → L N x = a :=
  ⟨fun _ hN hi => ⟨fun _ _ hx hy => linear hN hx hy, fun _ => positive hN, one hN hi,
    fun _ => shift hN hi, fun _ hx => ⟨liminf_le hN hi hx, le_limsup hN hi hx⟩⟩,
    fun _ => averages hU⟩

end
end Arche.Lessons.Nonstandard.Mean
