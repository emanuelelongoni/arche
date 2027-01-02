import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesAbelFadingWeights1.Ordinary
open Filter Finset
open scoped Topology

lemma average (m : ℕ) (hm : 0 < m) (e : ℕ → ℝ) (per : ∀ i, e (i+m) = e i)
    (bit : ∀ i, e i = 0 ∨ e i = 1) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, e i) / (n:ℝ)) atTop
      (𝓝 ((∑ i ∈ Finset.range m, e i) / (m:ℝ))) := by
  let S (n : ℕ) := ∑ i ∈ range n, e i
  let a := S m / (m:ℝ)
  have bound (n : ℕ) : 0 ≤ S n ∧ S n ≤ n := by
    constructor
    · exact sum_nonneg fun i _ => by rcases bit i with h|h <;> simp [h]
    · calc
        S n ≤ ∑ _i ∈ range n, (1:ℝ) := sum_le_sum fun i _ => by
          rcases bit i with h|h <;> simp [h]
        _ = n := by simp
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have a₀ : 0 ≤ a := div_nonneg (bound m).1 mp.le
  have a₁ : a ≤ 1 := (div_le_one mp).mpr (bound m).2
  have eq : (m:ℝ)*a = S m := mul_div_cancel₀ _ mp.ne'
  let D (n : ℕ) := S n - n*a
  have repeatBlock (n k : ℕ) : D (n + m*k) = D n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have shift (r : ℕ) : S (m+r) = S m + S r := by
        unfold S
        rw [sum_range_add]
        congr 1
        exact sum_congr rfl fun i _ => by rw [Nat.add_comm,per]
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_comm _ m,← ih]
      unfold D
      rw [shift,Nat.cast_add,add_mul,eq]
      ring
  have err (n : ℕ) : |D n| ≤ (m:ℝ) := by
    have hmod : D n = D (n%m) := by
      simpa only [Nat.mod_add_div] using repeatBlock (n%m) (n/m)
    rw [hmod]
    have lt : (↑(n%m):ℝ) < m := by exact_mod_cast Nat.mod_lt n hm
    have hp : (0:ℝ) ≤ ↑(n%m) := by positivity
    unfold D
    exact abs_le.mpr ⟨by nlinarith [(bound (n%m)).1],by nlinarith [(bound (n%m)).2]⟩
  have small : Tendsto (fun n : ℕ => (m:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => S n / n) atTop (𝓝 a)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have h : S n / n - a = D n / n := by unfold D; field_simp
  rw [Real.norm_eq_abs,h,abs_div,abs_of_pos np]
  exact div_le_div_of_nonneg_right (err n) np.le

end Arche.Lessons.Astra.ClaimsDevAnaSeriesAbelFadingWeights1.Ordinary
