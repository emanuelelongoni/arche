import Mathlib
open Filter Topology Finset
namespace Arche.Lessons.Padic.Exponential

variable {p : ℕ} [hp : Fact p.Prime]

-- Each division drops the units digit. A digit at position j thus enters
-- j successive quotients with weights p^(j-1), ..., 1.
private lemma floors (b n : ℕ) (h : n < p^b) :
    (p-1) * (∑ i ∈ range b, n / p^(1+i)) + (p.digits n).sum = n := by
  induction b generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this]
  | succ b ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hq : n / p < p^b := by
      rw [Nat.div_lt_iff_lt_mul hp.out.pos, ← pow_succ]
      exact h
    have step := ih (n/p) hq
    have shift (i : ℕ) : n / p^(1+(i+1)) = n/p / p^(1+i) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', ← Nat.add_assoc]
    rw [sum_range_succ', Nat.digits_of_two_le_of_pos hp.out.two_le (Nat.pos_of_ne_zero hn),
      List.sum_cons, Nat.add_zero, pow_one, Nat.mul_add]
    simp_rw [shift]
    have e : (p-1)*(n/p) + n/p = p*(n/p) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos]
    have := Nat.mod_add_div n p
    omega

private lemma floorCount (b n : ℕ) (large : n < p^b) :
    multiplicity p n.factorial = ∑ i ∈ range b, n / p^(1+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have bound : multiplicity p (n+1) < b := by
      by_contra! h
      have div := (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (Nat.succ_ne_zero n)).mpr h
      exact large.not_ge (Nat.le_of_dvd (Nat.succ_pos n) div)
    have indices : (range b).filter (fun i => p^(1+i) ∣ n+1) =
        range (multiplicity p (n+1)) := by
      ext i
      rw [mem_filter, mem_range, mem_range,
        Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (show n+1 ≠ 0 by omega)]
      omega
    rw [Nat.factorial_succ, Nat.multiplicity_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      ih (by omega), add_comm]
    simp_rw [Nat.succ_div]
    rw [sum_add_distrib, ← sum_filter, indices, sum_const, card_range, smul_eq_mul, mul_one]

private lemma count (n : ℕ) :
    (p-1) * multiplicity p n.factorial + (p.digits n).sum = n := by
  let b := Nat.log p n + 1
  have large : n < p^b := Nat.lt_pow_succ_log_self hp.out.one_lt _
  rw [floorCount b n large]
  exact floors b n large

private lemma size (x : ℚ_[p]) (n : ℕ) :
    ‖x^n / (n.factorial : ℚ_[p])‖ =
    (‖x‖ * (p:ℝ)^(1/((p:ℝ)-1)))^n * (p:ℝ)^(-((p.digits n).sum:ℝ)/((p:ℝ)-1)) := by
  have pp : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h : ((p:ℝ)-1) * multiplicity p n.factorial + (p.digits n).sum = n := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.out.pos, Nat.cast_one]
        using congrArg (Nat.cast : ℕ → ℝ) (count (p := p) n)
  have fact : ‖(n.factorial : ℚ_[p])‖ = ((p:ℝ)^multiplicity p n.factorial)⁻¹ := by
    rw [← Rat.cast_natCast, Padic.eq_padicNorm,
      padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      padicValRat.of_nat, zpow_neg, zpow_natCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]
  rw [norm_div, norm_pow, fact, div_inv_eq_mul, mul_pow, mul_assoc,
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by linarith : (0:ℝ) < p),
    ← Real.rpow_natCast (p:ℝ) (multiplicity p n.factorial)]
  congr 2
  have hpos := sub_pos.mpr pp
  field_simp
  nlinarith

private lemma sparse (k : ℕ) : (p.digits (p^k)).sum = 1 := by
  have h := Nat.digits_base_pow_mul (k := k) hp.out.one_lt Nat.one_pos
  rw [mul_one, Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt] at h
  simp [h]

/-- x.nt.padic.exponential.solution -/
theorem exponential (x : ℚ_[p]) :
    (∀ n : ℕ, (p-1) * multiplicity p n.factorial + (p.digits n).sum = n) ∧
    (Summable (fun n : ℕ => x^n / (n.factorial : ℚ_[p])) ↔
      ‖x‖ < (p:ℝ)^((-1:ℝ)/((p:ℝ)-1))) := by
  refine ⟨count, ?_⟩
  have pp : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  let c := ‖x‖ * (p:ℝ)^(1/((p:ℝ)-1))
  have pos : 0 < (p:ℝ)^(1/((p:ℝ)-1)) := by positivity
  have crit : ‖x‖ < (p:ℝ)^((-1:ℝ)/((p:ℝ)-1)) ↔ c < 1 := by
    rw [neg_div, Real.rpow_neg (by positivity), ← one_div ((p:ℝ) ^ _), lt_div_iff₀ pos]
  rw [crit, NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, size]
  constructor
  · intro lim
    by_contra! h
    have t := lim.comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)
    have low : (p:ℝ)^((-1:ℝ)/((p:ℝ)-1)) ≤ 0 := by
      apply ge_of_tendsto t
      filter_upwards with k
      simp only [Function.comp_apply, sparse, Nat.cast_one]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h)
    exact (by positivity : 0 < (p:ℝ)^((-1:ℝ)/((p:ℝ)-1))).not_ge low
  intro hc
  apply squeeze_zero (fun n => by positivity) _ (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by unfold c; positivity) hc)
  intro n
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos pp.le
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by linarith)))



end Arche.Lessons.Padic.Exponential
