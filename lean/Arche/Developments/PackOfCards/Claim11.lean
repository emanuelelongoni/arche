import Mathlib

set_option autoImplicit false

open Real Filter Set
open scoped Topology Nat

noncomputable section

namespace Arche.Developments.PackOfCards.Claim11

/-!
Certificate for the trap named at the end of "A smoother and smoother saw" of
`dev.ana.series.stirling.pack-of-cards`: for `1/x` the corrections of the formula of Euler and
Maclaurin get smaller at first, but in the end they pass every bound.
-/

/-- The correction with the number `j` in the formula, for the function `f` between `a` and `b`. -/
def correction (f : ℝ → ℝ) (a b : ℝ) (j : ℕ) : ℝ :=
  (-1) ^ j * (bernoulli j : ℝ) / j ! * (iteratedDeriv (j - 1) f b - iteratedDeriv (j - 1) f a)

/-- The derivatives of `1/x` grow like factorials. -/
lemma derivatives (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun x : ℝ => 1 / x) x = (-1) ^ n * n ! / x ^ (n + 1) := by
  rw [iteratedDeriv_eq_iterate]
  simp only [one_div]
  rw [show (fun x : ℝ => x⁻¹) = Inv.inv from rfl, iter_deriv_inv,
    show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    div_eq_mul_inv]

/-- The correction for `1/x`. -/
lemma correction_eq (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    correction (fun x => 1 / x) a b (2 * k) =
      (bernoulli (2 * k) : ℝ) / (2 * k) * (1 / a ^ (2 * k) - 1 / b ^ (2 * k)) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  have o : Odd m := ⟨k - 1, by omega⟩
  have c : (2 * (k : ℝ)) = (m : ℝ) + 1 := by exact_mod_cast hm
  have f0 : (m ! : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have m0 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [correction, derivatives, derivatives, (even_two_mul k).neg_one_pow, c, hm,
    Nat.add_sub_cancel, o.neg_one_pow, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The Bernoulli numbers are large: `|B_2k| ≥ 2 (2k)!/(2π)^(2k)`, because the sum of all
`1/n^(2k)` is at least 1. -/
lemma bernoulli_large {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (2 * π) ^ (2 * k) ≤ |(bernoulli (2 * k) : ℝ)| := by
  have h := le_hasSum (hasSum_zeta_nat (by omega : k ≠ 0)) 1 (fun _ _ => by positivity)
  have f0 : (0 : ℝ) < (2 * k)! := by exact_mod_cast (2 * k).factorial_pos
  have h' := h.trans (le_abs_self _)
  have p2 : (2 : ℝ) ^ (2 * k) = 2 ^ (2 * k - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  rw [Nat.cast_one, one_pow, div_one, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos f0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * k - 1)),
    abs_of_pos (by positivity : (0 : ℝ) < π ^ (2 * k)), le_div_iff₀ f0] at h'
  rw [div_le_iff₀ (by positivity), mul_pow, p2]
  linarith

/-- For every `a > 0` the sizes `|B_2k| / (2k a^(2k))` go to infinity. -/
lemma sizes {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => |(bernoulli (2 * k) : ℝ)| / (2 * k * a ^ (2 * k))) atTop atTop := by
  have c0 : 0 < 2 * π * a := by positivity
  -- the factorials win against the powers
  have z : Tendsto (fun m : ℕ => (2 * π * a) ^ m / (m ! : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨FloorSemiring.tendsto_pow_div_factorial_atTop _,
      Eventually.of_forall fun m => by
        have := m.factorial_pos
        exact Set.mem_Ioi.2 (by positivity)⟩
  have odd : Tendsto (fun k : ℕ => 2 * k - 1) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun k hk => by
      change k ≤ 2 * k - 1; omega) tendsto_id
  have big := (z.inv_tendsto_nhdsGT_zero.comp odd).const_mul_atTop
    (by positivity : 0 < 2 / (2 * π * a))
  refine tendsto_atTop_mono' atTop ?_ big
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  have c : (2 * (k : ℝ)) = (m : ℝ) + 1 := by exact_mod_cast hm
  have h := bernoulli_large hk
  have f0 : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  have pi0 := pi_pos
  simp only [Function.comp_apply, Pi.inv_apply, inv_div]
  rw [c]
  rw [hm] at h ⊢
  rw [Nat.add_sub_cancel, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- For `1/x` the corrections win in the end. -/
theorem certificate :
    -- the derivatives grow like factorials
    (∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun x : ℝ => 1 / x) x = (-1) ^ n * n ! / x ^ (n + 1)) ∧
    -- the corrections; the end `a` alone gives a term of the size `|B_2k| / (2k a^(2k))`
    (∀ (a b : ℝ) (k : ℕ), 1 ≤ k → correction (fun x => 1 / x) a b (2 * k) =
      (bernoulli (2 * k) : ℝ) / (2 * k) * (1 / a ^ (2 * k) - 1 / b ^ (2 * k))) ∧
    -- they get smaller at first: the second is smaller than the first
    (∀ a b : ℝ, 1 ≤ a → a < b →
      |correction (fun x => 1 / x) a b 4| < |correction (fun x => 1 / x) a b 2|) ∧
    -- but in the end they pass every bound, however far out one begins
    (∀ a : ℝ, 0 < a →
      Tendsto (fun k : ℕ => |(bernoulli (2 * k) : ℝ)| / (2 * k * a ^ (2 * k))) atTop atTop ∧
      ¬ BddAbove (range fun k : ℕ => |(bernoulli (2 * k) : ℝ)| / (2 * k * a ^ (2 * k)))) ∧
    -- the same with both ends
    (∀ a b : ℝ, 0 < a → a < b →
      Tendsto (fun k : ℕ => |correction (fun x => 1 / x) a b (2 * k)|) atTop atTop) := by
  refine ⟨derivatives, fun a b k => correction_eq a b, fun a b ha hab => ?_,
    fun a ha => ⟨sizes ha, not_bddAbove_of_tendsto_atTop (sizes ha)⟩, fun a b ha hab => ?_⟩
  · have e2 := correction_eq a b (k := 1) le_rfl
    have e4 := correction_eq a b (k := 2) (by norm_num)
    norm_num at e2 e4
    simp only [one_div]
    rw [e2, e4]
    have a0 : 0 < a := by linarith
    have b0 : 0 < b := by linarith
    have u1 : (a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ha)
    have u2 : (b ^ 2)⁻¹ < (a ^ 2)⁻¹ := by gcongr
    have v : 0 < (b ^ 2)⁻¹ := by positivity
    have q : (a ^ 4)⁻¹ - (b ^ 4)⁻¹ = ((a ^ 2)⁻¹ - (b ^ 2)⁻¹) * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹) := by
      field_simp
      ring
    rw [q]
    generalize (a ^ 2)⁻¹ = u at *
    generalize (b ^ 2)⁻¹ = w at *
    have d : 0 < u - w := by linarith
    have s : 0 < u + w := by linarith
    have ds := mul_pos d s
    rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    nlinarith
  · have b0 : 0 < b := ha.trans hab
    have q : 0 < 1 - (a / b) ^ 2 := by
      have : (a / b) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one b0).2 hab) two_ne_zero
      linarith
    refine tendsto_atTop_mono' atTop ?_ ((sizes ha).atTop_mul_const q)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have w : (a / b) ^ (2 * k) ≤ (a / b) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) ((div_lt_one b0).2 hab).le (by omega)
    have e : 1 / a ^ (2 * k) - 1 / b ^ (2 * k) = 1 / a ^ (2 * k) * (1 - (a / b) ^ (2 * k)) := by
      rw [div_pow]; field_simp
    have k0 : (0 : ℝ) < 2 * k := by positivity
    rw [correction_eq a b hk, e, abs_mul, abs_div, abs_of_pos k0, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / a ^ (2 * k)),
      abs_of_nonneg (by linarith : 0 ≤ 1 - (a / b) ^ (2 * k)), ← mul_assoc, div_mul_div_comm,
      mul_one]
    gcongr

end Arche.Developments.PackOfCards.Claim11
