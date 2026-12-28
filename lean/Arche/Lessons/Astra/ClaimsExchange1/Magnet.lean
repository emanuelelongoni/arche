import Mathlib

/-! The two laws about arrows in the exchange inquiry. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsExchange1.Magnet

open Filter Topology Finset Real

abbrev State (n : ℕ) := Fin n → Bool

def spin (b : Bool) : ℝ := if b then 1 else -1

def mean {n : ℕ} (s : State n) : ℝ := (∑ i, spin (s i)) / n

def weight (J h : ℝ) {n : ℕ} (s : State n) : ℝ :=
  exp (n * (J / 2 * mean s ^ 2 + h * mean s))

def Z (J h : ℝ) (n : ℕ) : ℝ := ∑ s : State n, weight J h s

def mu (J : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (∑ s : State n, mean s * weight J h s) / Z J h n

lemma Z_pos (J h : ℝ) (n : ℕ) : 0 < Z J h n :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

variable {n : ℕ}

lemma factor (hn : 0 < n) (h : ℝ) (s : State n) :
    weight 0 h s = ∏ i, exp (h * spin (s i)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [weight, mean, ← Real.exp_sum, ← mul_sum]
  congr 1
  field_simp
  ring

/-- In the product of one-arrow sums, centring one spin makes its factor zero. -/
lemma one_spin (hn : 0 < n) (h : ℝ) (i : Fin n) :
    ∑ s : State n, spin (s i) * weight 0 h s =
      ((exp h - exp (-h)) / (exp h + exp (-h))) * Z 0 h n := by
  let a := (exp h - exp (-h)) / (exp h + exp (-h))
  let f (j : Fin n) (b : Bool) := (if j = i then spin b - a else 1) * exp (h * spin b)
  have zero : ∑ b, f i b = 0 := by
    have hp : 0 < exp h + exp (-h) := by positivity
    simp [f, spin, a]
    field_simp
    ring
  rw [Z, mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  calc
    _ = ∑ s : State n, ∏ j, f j (s j) := by
      refine sum_congr rfl fun s _ => ?_
      rw [← sub_mul, factor hn]
      simp only [f, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, a]
    _ = 0 := by
      rw [← Fintype.prod_sum]
      exact prod_eq_zero (mem_univ i) zero

/-- Try hot. The magnetisation does not depend on the positive number of arrows. -/
theorem hot (hn : 0 < n) (h : ℝ) :
    mu 0 n h = (exp h - exp (-h)) / (exp h + exp (-h)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mu, div_eq_iff (Z_pos _ _ _).ne']
  simp_rw [mean, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  simp_rw [one_spin hn]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

def reverse (n : ℕ) : State n ≃ State n where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by ext i; simp
  right_inv s := by ext i; simp

lemma reverse_mean (s : State n) : mean (reverse n s) = -mean s := by
  have flip (i : Fin n) : spin (reverse n s i) = -spin (s i) := by
    change spin (!(s i)) = _
    cases s i <;> norm_num [spin]
  simp_rw [mean, flip, sum_neg_distrib, neg_div]

lemma zero_field (J : ℝ) (n : ℕ) : mu J n 0 = 0 := by
  have eq := Equiv.sum_comp (reverse n) (fun s => mean s * weight J 0 s)
  have same (s : State n) : weight J 0 (reverse n s) = weight J 0 s := by
    simp [weight, reverse_mean]
  simp only [reverse_mean, same, neg_mul, sum_neg_distrib] at eq
  rw [mu, show (∑ s : State n, mean s * weight J 0 s) = 0 by linarith, zero_div]

lemma finite_nail (J : ℝ) (n : ℕ) : Tendsto (mu J n) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (mu J n) := by
    have num : Continuous (fun h => ∑ s : State n, mean s * weight J h s) := by
      unfold weight
      fun_prop
    have den : Continuous (fun h => Z J h n) := by
      unfold Z weight
      fun_prop
    exact num.div den (fun h => (Z_pos J h n).ne')
  simpa only [zero_field] using hc.tendsto 0

/-- The two orders of limits agree for noninteracting arrows. -/
theorem hot_limits :
    (∀ n, Tendsto (mu 0 n) (𝓝 0) (𝓝 0)) ∧
    (∀ h, Tendsto (fun n => mu 0 n h) atTop (𝓝 (mu 0 1 h))) ∧
    Tendsto (mu 0 1) (𝓝 0) (𝓝 0) := by
  refine ⟨finite_nail 0, fun h => ?_, finite_nail 0 1⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hot (n := 1) (by decide) h).trans (hot hn h).symm

variable {h : ℝ}

lemma all_up (hn : 0 < n) (h : ℝ) : exp (n * (1 + h)) ≤ Z 2 h n := by
  let up : State n := fun _ => true
  have hd : mean up = 1 := by
    have ne : (n : ℝ) ≠ 0 := by positivity
    simp [mean, up, spin, ne]
  have bound : weight 2 h up ≤ Z 2 h n :=
    single_le_sum (f := weight 2 h) (fun _ _ => (exp_pos _).le) (mem_univ up)
  simpa [weight, hd] using bound

def undecided (h : ℝ) {n : ℕ} (s : State n) : ℝ :=
  if |mean s| ≤ 1 / 2 then weight 2 h s else 0

/-- Even if all the states were counted at the largest undecided weight,
the result would be small compared with the single all-up state. -/
lemma undecided_bound (hn : 0 < n) (hh : 0 ≤ h) :
    ∑ s : State n, undecided h s ≤ exp (-(n : ℝ) * 0.05) * Z 2 h n := by
  calc
    _ ≤ ∑ _s : State n, exp (n * (1 / 4 + h / 2)) := by
      apply sum_le_sum
      intro s _
      unfold undecided
      split_ifs with hs
      · apply exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        obtain ⟨hl, hu⟩ := abs_le.mp hs
        nlinarith [mul_le_mul_of_nonneg_left hu hh]
      · exact (exp_pos _).le
    _ = exp (n * log 2) * exp (n * (1 / 4 + h / 2)) := by
      simp only [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp [State, Fintype.card_fun]
    _ ≤ exp (-(n : ℝ) * 0.05) * exp (n * (1 + h)) := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      have lb : log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
      nlinarith [mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (all_up hn h) (exp_pos _).le

/-- The weight at or below the threshold. -/
def bad (h : ℝ) {n : ℕ} (s : State n) : ℝ :=
  if mean s ≤ 1 / 2 then weight 2 h s else 0

lemma reverse_bound (hh : 0 ≤ h) (s : State n) :
    bad h s ≤ undecided h s + exp (-(n : ℝ) * h) * weight 2 h (reverse n s) := by
  have pos : 0 < exp (-(n : ℝ) * h) * weight 2 h (reverse n s) :=
    mul_pos (exp_pos _) (exp_pos _)
  unfold bad undecided
  split_ifs with lo middle
  · exact le_add_of_nonneg_right pos.le
  · have hm : mean s < -(1 / 2) := by
      by_contra! he
      exact middle (abs_le.mpr ⟨he, lo⟩)
    rw [zero_add, weight, weight, reverse_mean, ← exp_add, exp_le_exp]
    have hh' := mul_le_mul_of_nonneg_left hm.le hh
    nlinarith [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · exact add_nonneg (exp_pos _).le pos.le
  · exact add_nonneg le_rfl pos.le

lemma bad_bound (hn : 0 < n) (hh : 0 ≤ h) :
    ∑ s : State n, bad h s ≤ (exp (-(n : ℝ) * 0.05) + exp (-(n : ℝ) * h)) * Z 2 h n := by
  refine (sum_le_sum (s := univ) fun s _ => reverse_bound hh s).trans ?_
  rw [sum_add_distrib, ← mul_sum, Equiv.sum_comp (reverse n) (weight 2 h), add_mul]
  exact add_le_add_left (undecided_bound hn hh) _

lemma mean_lower (hn : 0 < n) (s : State n) : -1 ≤ mean s := by
  rw [mean, le_div_iff₀ (by positivity : (0 : ℝ) < n)]
  calc
    _ = ∑ _ : Fin n, (-1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => by unfold spin; split <;> norm_num

lemma weighted_lower (hn : 0 < n) (h : ℝ) (s : State n) :
    1 / 2 * weight 2 h s - 3 / 2 * bad h s ≤ mean s * weight 2 h s := by
  have hw : 0 ≤ weight 2 h s := (exp_pos _).le
  unfold bad
  split_ifs with hm
  · linarith [mul_le_mul_of_nonneg_right (mean_lower hn s) hw]
  · linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hm) hw]

lemma decay (hh : 0 < h) :
    Tendsto (fun n : ℕ => exp (-(n : ℝ) * h)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hh)

/-- Law "A magnet". The second assertion is eventual, with the threshold
allowed to depend on the fixed positive field. -/
theorem magnet :
    (∀ n, Tendsto (mu 2 n) (𝓝 0) (𝓝 0)) ∧
    ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, 0.4 < mu 2 n h := by
  refine ⟨finite_nail 2, fun h hh => ?_⟩
  have small := ((decay (by norm_num : (0 : ℝ) < 0.05)).add (decay hh)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1 / 15))
  filter_upwards [small, eventually_gt_atTop 0] with n he hn
  have lower := sum_le_sum (s := univ) (fun s _ => weighted_lower hn h s)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at lower
  have bound := (bad_bound hn hh.le).trans_lt (mul_lt_mul_of_pos_right he (Z_pos 2 h n))
  rw [mu, lt_div_iff₀ (Z_pos _ _ _)]
  unfold Z at *
  linarith

end Arche.Lessons.Astra.ClaimsExchange1.Magnet
