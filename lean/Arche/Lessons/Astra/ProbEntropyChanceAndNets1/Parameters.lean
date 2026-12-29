import Mathlib

namespace Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Parameters

open Filter
open scoped Topology

noncomputable section

def phi : ℝ := (Real.sqrt 5 - 1) / 2

def psi : ℝ := 1 - phi

theorem phi_sq : phi ^ 2 = psi := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold psi phi
  nlinarith only [hs]

theorem phi_bounds : (3 / 5 : ℝ) < phi ∧ phi < 1 := by
  have lo : (11 / 5 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hi : Real.sqrt 5 < (3 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold phi
  constructor <;> linarith

theorem psi_bounds : 0 < psi ∧ psi < 2 / 5 := by
  unfold psi
  have h := phi_bounds
  constructor <;> linarith [h.1, h.2]

def growth (n : ℕ) : ℝ := (n : ℝ) ^ (2 / 3 : ℝ)

def delta (n : ℕ) : ℝ := (n : ℝ) ^ (-1 / 3 : ℝ)

def a (n : ℕ) : ℕ := ⌈psi * n + growth n⌉₊

def b (n : ℕ) : ℕ := ⌈phi * n⌉₊

def c (n : ℕ) : ℕ := n - b n

lemma growth_nonneg (n : ℕ) : 0 ≤ growth n := by unfold growth; positivity

lemma delta_nonneg (n : ℕ) : 0 ≤ delta n := by unfold delta; positivity

lemma growth_div {n : ℕ} (hn : 0 < n) : growth n / n = delta n := by
  unfold growth delta
  rw [← Real.rpow_sub_one (by exact_mod_cast hn.ne')]
  congr 1
  norm_num

lemma n_mul_delta {n : ℕ} (hn : 0 < n) : (n : ℝ) * delta n = growth n := by
  rw [← growth_div hn]
  field_simp

lemma a_bounds (n : ℕ) :
    psi * n + growth n ≤ a n ∧ (a n : ℝ) < psi * n + growth n + 1 := by
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one
    (add_nonneg (mul_nonneg psi_bounds.1.le (Nat.cast_nonneg _)) (growth_nonneg n))⟩

lemma b_bounds (n : ℕ) : phi * n ≤ b n ∧ (b n : ℝ) < phi * n + 1 := by
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one
    (mul_nonneg (by linarith [phi_bounds.1]) (Nat.cast_nonneg _))⟩

lemma b_le (n : ℕ) : b n ≤ n := by
  rw [b, Nat.ceil_le]
  simpa using mul_le_mul_of_nonneg_right phi_bounds.2.le (Nat.cast_nonneg n)

lemma c_le (n : ℕ) : (c n : ℝ) ≤ psi * n := by
  rw [c, Nat.cast_sub (b_le n), psi]
  linarith [(b_bounds n).1]

lemma c_floor (n : ℕ) : c n = ⌊psi * n⌋₊ := by
  symm
  apply (Nat.floor_eq_iff (mul_nonneg psi_bounds.1.le (Nat.cast_nonneg n))).2
  refine ⟨c_le n, ?_⟩
  rw [c, Nat.cast_sub (b_le n), psi]
  linarith [(b_bounds n).2]

lemma gap (n : ℕ) : growth n ≤ (a n - c n : ℕ) := by
  have hca : c n ≤ a n := by
    exact_mod_cast (show (c n : ℝ) ≤ a n by
      linarith [c_le n, (a_bounds n).1, growth_nonneg n])
  rw [Nat.cast_sub hca]
  linarith [c_le n, (a_bounds n).1]

lemma a_error {n : ℕ} (hn : 0 < n) :
    |(a n : ℝ) / n - psi| ≤ delta n + 1 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have lower : psi + delta n ≤ (a n : ℝ) / n := by
    apply (le_div_iff₀ hnR).2
    rw [add_mul, mul_comm (delta n), n_mul_delta hn]
    exact (a_bounds n).1
  have upper : (a n : ℝ) / n ≤ psi + delta n + 1 / n := by
    apply (div_le_iff₀ hnR).2
    rw [add_mul, add_mul, mul_comm (delta n), n_mul_delta hn, div_mul_cancel₀ _ hnR.ne']
    exact (a_bounds n).2.le
  rw [abs_of_nonneg (by linarith [delta_nonneg n] : 0 ≤ (a n : ℝ) / n - psi)]
  linarith

theorem delta_tends : Tendsto delta atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (n : ℝ) ^ (-1 / 3 : ℝ)) atTop (𝓝 0)
  rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring]
  exact (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
    tendsto_natCast_atTop_atTop

theorem growth_tends : Tendsto growth atTop atTop :=
  (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp tendsto_natCast_atTop_atTop

lemma inverse_tends : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem sizes_eventually :
    ∀ᶠ n in atTop, 2 ≤ a n ∧ a n < b n ∧ 5 * a n ≤ 2 * n := by
  have err := delta_tends.add inverse_tends
  rw [zero_add] at err
  have small := (tendsto_order.1 err).2 _ (sub_pos.mpr psi_bounds.2)
  have large := growth_tends.eventually_ge_atTop (2 : ℝ)
  filter_upwards [small, large, eventually_ge_atTop 1] with n small large hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have head : (2 : ℝ) ≤ a n := by
    have := (a_bounds n).1
    linarith [mul_nonneg psi_bounds.1.le hnR.le]
  have ratio : (a n : ℝ) / n ≤ (2 / 5 : ℝ) := by
    linarith [a_error (show 0 < n by omega), le_abs_self ((a n : ℝ) / n - psi)]
  have scale := (div_le_iff₀ hnR).mp ratio
  refine ⟨by exact_mod_cast head, ?_, ?_⟩
  · have hs : (a n : ℝ) < b n := by
      have comp : ((2 / 5 : ℝ) * n) < phi * n :=
        mul_lt_mul_of_pos_right (by linarith [phi_bounds.1]) hnR
      exact scale.trans_lt (comp.trans_le (b_bounds n).1)
    exact_mod_cast hs
  · have : (5 : ℝ) * a n ≤ 2 * n := by linarith
    exact_mod_cast this

theorem union_mean_eventually :
    ∀ᶠ n in atTop, phi * n + growth n ≤ 2 * a n - (a n : ℝ) ^ 2 / n := by
  have small := (tendsto_order.1 delta_tends).2 _ (show (0 : ℝ) < 2 * phi - 1 by linarith [phi_bounds.1])
  filter_upwards [sizes_eventually, small, eventually_ge_atTop 1] with n sizes small hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnP : 0 < n := by omega
  let r := (a n : ℝ) / n
  have hr : r ≤ 1 := by
    apply (div_le_iff₀ hnR).2
    have hsize := sizes.2.2
    simpa using (show (a n : ℝ) ≤ n by exact_mod_cast (show a n ≤ n by omega))
  have lower : psi + delta n ≤ r := by
    apply (le_div_iff₀ hnR).2
    rw [add_mul, mul_comm (delta n), n_mul_delta hnP]
    exact (a_bounds n).1
  have bounds : 0 ≤ 1 - r ∧ 1 - r ≤ phi - delta n := by
    unfold psi at lower
    constructor <;> linarith
  have squared := pow_le_pow_left₀ bounds.1 bounds.2 2
  have mean : 2 * (a n : ℝ) - (a n : ℝ) ^ 2 / n = n * (1 - (1 - r) ^ 2) := by
    dsimp [r]
    field_simp; ring
  have expose : n * (1 - (phi - delta n) ^ 2) =
      phi * n + growth n * (2 * phi - delta n) := by
    rw [← n_mul_delta hnP]
    have ident : 1 - (phi - delta n) ^ 2 = phi + delta n * (2 * phi - delta n) := by
      have h := phi_sq
      unfold psi at h
      nlinarith only [h]
    rw [ident]
    ring
  rw [mean]
  calc
    phi * n + growth n ≤ phi * n + growth n * (2 * phi - delta n) := by
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * phi - delta n by linarith) (growth_nonneg n)
      linarith
    _ = n * (1 - (phi - delta n) ^ 2) := expose.symm
    _ ≤ n * (1 - (1 - r) ^ 2) := by gcongr

theorem union_margin_eventually :
    ∀ᶠ n in atTop, (b n : ℝ) + (growth n - 1) ≤ 2 * a n - (a n : ℝ) ^ 2 / n := by
  filter_upwards [union_mean_eventually] with n mean
  exact (show (b n : ℝ) + (growth n - 1) ≤ phi * n + growth n by
    linarith [(b_bounds n).2]).trans mean

lemma growth_sq (n : ℕ) : growth n ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
  unfold growth
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  congr 1
  norm_num

lemma chebyshev_decay :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / (growth n - 1) ^ 2 ≤ 4 * delta n := by
  filter_upwards [growth_tends.eventually_ge_atTop (2 : ℝ), eventually_ge_atTop 1] with n hg hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hgp : 0 < growth n := by linarith
  have exp : (n : ℝ) / growth n ^ 2 = delta n := by
    rw [growth_sq]
    calc
      (n : ℝ) / (n : ℝ) ^ (4 / 3 : ℝ) =
          (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (4 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 - 4 / 3 : ℝ) := (Real.rpow_sub hnR _ _).symm
      _ = delta n := by unfold delta; congr 1; norm_num
  have square := pow_le_pow_left₀ (show 0 ≤ growth n / 2 by positivity)
    (show growth n / 2 ≤ growth n - 1 by linarith) 2
  calc
    (n : ℝ) / (growth n - 1) ^ 2 ≤ (n : ℝ) / (growth n / 2) ^ 2 :=
      div_le_div_of_nonneg_left hnR.le (by positivity) square
    _ = 4 * delta n := by rw [← exp]; field_simp; ring

def tailBound (n : ℕ) : ℝ := (n + 1 : ℝ) * (2 / 3 : ℝ) ^ growth n

lemma tail_bound_nonneg (n : ℕ) : 0 ≤ tailBound n := by unfold tailBound; positivity

lemma tail_dominates (n : ℕ) :
    (n + 1 : ℝ) * (2 / 3 : ℝ) ^ (a n - c n) ≤ tailBound n := by
  unfold tailBound
  gcongr
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (gap n)

theorem tail_tends : Tendsto tailBound atTop (𝓝 0) := by
  let β := -Real.log (2 / 3 : ℝ)
  have βpos : 0 < β := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have exp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) β βpos).comp growth_tends
  have bound := exp.const_mul (2 : ℝ)
  rw [mul_zero] at bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
    (Eventually.of_forall tail_bound_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have nn : (n : ℝ) ≤ growth n ^ 2 := by
    rw [growth_sq]
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have poly : (n + 1 : ℝ) ≤ 2 * growth n ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact (show (n + 1 : ℝ) ≤ 2 * (n : ℝ) by linarith).trans
      (mul_le_mul_of_nonneg_left nn (by norm_num))
  calc
    tailBound n ≤ (2 * growth n ^ (2 : ℝ)) * (2 / 3 : ℝ) ^ growth n := by
      exact mul_le_mul_of_nonneg_right poly (by positivity)
    _ = _ := by
      simp only [Function.comp_apply, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
        β, neg_neg, mul_assoc]

end

end Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Parameters
