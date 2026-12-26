import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Find

open MeasureTheory Set Real

/-- A pointwise bound on the positive half-line, for all positive indices. -/
def Roof (F : ℕ → ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ n : ℕ, 1 ≤ n → ∀ x > 0, |F n x| ≤ g x

noncomputable def block (n : ℕ) (x : ℝ) := if x ≤ n then 1/(n : ℝ) else 0
noncomputable def spike (n : ℕ) (x : ℝ) := (n : ℝ)*exp (-(n : ℝ)*x)
noncomputable def oscillation (n : ℕ) (x : ℝ) := cos (x^n)/(1+x^2)

private theorem block_estimate (x : ℝ) (hx : 1 ≤ x) :
    ∃ n : ℕ, 1 ≤ n ∧ x ≤ n ∧ (n : ℝ) < x+1 ∧ 1/(x+1) ≤ |block n x| := by
  have hn := Nat.le_ceil x
  have hu := Nat.ceil_lt_add_one (zero_le_one.trans hx)
  have hn1 := hx.trans hn
  refine ⟨⌈x⌉₊,by exact_mod_cast hn1,hn,hu,?_⟩
  rw [block, ite_eq_left hn]
  exact (one_div_le_one_div_of_le (by linarith) hu.le).trans (le_abs_self _)

/-- Rounding 1/x up gives an even stronger bound than the one in the answer. -/
private theorem spike_estimate (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ 1/x ≤ n ∧ (n : ℝ) < 2/x ∧ exp (-2)/x ≤ |spike n x| := by
  have hn := Nat.le_ceil (1/x)
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/x)
  have h1 : 1 < 1/x := (lt_div_iff₀ hx).mpr (by linarith)
  have hn1 := (h1.trans_le hn).le
  have h2 : (⌈1/x⌉₊ : ℝ) < 2/x := by rw [show 2/x = 1/x+1/x by ring]; linarith
  refine ⟨⌈1/x⌉₊,by exact_mod_cast hn1,hn,h2,?_⟩
  have hn2 := (lt_div_iff₀ hx).mp h2
  rw [show exp (-2)/x = 1/x * exp (-2) by ring]
  exact (mul_le_mul hn (Real.exp_le_exp.mpr (by linarith)) (exp_pos _).le
    (by positivity)).trans (le_abs_self _)

private theorem no_block : ¬ Roof block := by
  rintro ⟨g,hg,h⟩
  have hg1 : IntegrableOn g (Ioi 1) := hg.mono_set (Ioi_subset_Ioi zero_le_one)
  apply not_integrableOn_Ioi_inv (a := 1)
  apply (Integrable.const_mul hg1 (2 : ℝ)).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h1 : 1 < x := hx
  have hx0 : 0 < x := zero_lt_one.trans h1
  obtain ⟨n,hn,-,-,he⟩ := block_estimate x h1.le
  have bound := he.trans (h n hn x hx0)
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx0)]
  have lt : x⁻¹ ≤ 2*(1/(x+1)) := by field_simp; linarith
  exact lt.trans (by gcongr)

private theorem no_spike : ¬ Roof spike := by
  rintro ⟨g,hg,h⟩
  have hg1 : IntegrableOn g (Ioo 0 1) := hg.mono_set Ioo_subset_Ioi_self
  have bad : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) := by
    apply (Integrable.div_const hg1 (exp (-2))).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨n,hn,-,-,he⟩ := spike_estimate x hx.1 hx.2
    have bound := he.trans (h n hn x hx.1)
    rw [Real.rpow_neg_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx.1),
      le_div_iff₀ (exp_pos _),mul_comm,← div_eq_mul_inv]
    exact bound
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp bad)

private theorem cos_bound (n : ℕ) (x : ℝ) : |oscillation n x| ≤ (1+x^2)⁻¹ := by
  rw [oscillation,abs_div,abs_of_pos (show 0 < 1+x^2 by positivity),← one_div]
  exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)

/-- At x = 1/2 there is no largest absolute value in the fourth sequence. -/
private theorem no_max (n : ℕ) : |oscillation n (1/2)| < |oscillation (n+1) (1/2)| := by
  have h (k : ℕ) : (1/2 : ℝ)^k ∈ Icc 0 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have pos (k : ℕ) : 0 < oscillation k (1/2) := by
    refine div_pos (cos_pos_of_mem_Ioo ?_) (by positivity)
    constructor <;> linarith [(h k).1,(h k).2,Real.pi_gt_three]
  rw [abs_of_pos (pos n),abs_of_pos (pos (n+1))]
  apply div_lt_div_of_pos_right _ (by positivity)
  have mem (k : ℕ) : (1/2 : ℝ)^k ∈ Icc 0 π :=
    ⟨(h k).1,by linarith [(h k).2,Real.pi_gt_three]⟩
  apply strictAntiOn_cos (mem (n+1)) (mem n)
  rw [pow_succ]
  linarith [show 0 < (1/2 : ℝ)^n by positivity]

/-- Options 0 and 3 admit integrable majorants. The upper envelope in
option 3 is a supremum and need not be attained. -/
theorem certificate :
    Roof (fun n x => exp (-x)*sin (n*x)) ∧ ¬ Roof block ∧ ¬ Roof spike ∧ Roof oscillation ∧
    (∀ x ≥ (1 : ℝ), ∃ n : ℕ, 1 ≤ n ∧ x ≤ n ∧ (n : ℝ) < x+1 ∧ 1/(x+1) ≤ |block n x|) ∧
    (∀ x : ℝ, 0 < x → x < 1 →
      ∃ n : ℕ, 1 ≤ n ∧ 1/x ≤ n ∧ (n : ℝ) < 2/x ∧ exp (-2)/x ≤ |spike n x|) ∧
    (∀ x : ℝ, sSup ((fun n : ℕ => |oscillation n x|) '' Ici 1) ≤ (1+x^2)⁻¹) ∧
    (∀ n : ℕ, |oscillation n (1/2)| < |oscillation (n+1) (1/2)|) := by
  refine ⟨⟨fun x => exp (-x), integrableOn_exp_neg_Ioi 0, ?_⟩,no_block,no_spike,
    ⟨_,integrable_inv_one_add_sq.integrableOn,fun n _ x _ => cos_bound n x⟩,
    block_estimate,spike_estimate,?_,no_max⟩
  · intro n _ x _
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)
  · intro x
    refine csSup_le (Set.Nonempty.image _ (nonempty_Ici)) ?_
    rintro _ ⟨n,-,rfl⟩
    exact cos_bound n x

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Find
