import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option autoImplicit false

open Finset Nat Filter Topology

namespace Arche.Developments.TheGenerousBank.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.series.e.the-generous-bank`, stated in the section
"Other rates of interest".
-/

/-- The inequality of the means for `n` factors `a` and one factor 1, strict for `a ≠ 1`. -/
lemma mean (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 ≤ a) (h1 : a ≠ 1) :
    a ^ n < ((n * a + 1) / (n + 1)) ^ (n + 1) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos (univ : Finset Bool)
    (fun b => if b then (n : ℝ) / (n + 1) else 1 / (n + 1)) (fun b => if b then a else 1)
    (by intro b _; cases b <;> simp <;> positivity) (by simp; field_simp)
    (by intro b _; cases b <;> simp [ha])).2 ⟨true, by simp, false, by simp, by simpa using h1⟩
  simp only [Fintype.prod_bool, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    Real.one_rpow, mul_one] at h
  have t := pow_lt_pow_left₀ h (Real.rpow_nonneg ha _) (Nat.succ_ne_zero n)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha] at t
  have e : (n : ℝ) / (n + 1) * ((n + 1 : ℕ) : ℝ) = n := by push_cast; field_simp
  rw [Nat.succ_eq_add_one, e, Real.rpow_natCast] at t
  convert t using 2
  field_simp

/-- For `x > 0` it is always better to be paid more often. -/
lemma rises (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 1 ≤ n) :
    (1 + x / n) ^ n < (1 + x / (n + 1 : ℕ)) ^ (n + 1) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have p : 0 < x / n := by positivity
  convert mean n hn (1 + x / n) (by positivity) (by linarith) using 2
  push_cast
  field_simp
  ring

lemma hasSum_exp (x : ℝ) : HasSum (fun k : ℕ => x ^ k / k !) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rwa [← Real.exp_eq_exp_ℝ] at h

/-- The claim `m7`. -/
theorem certificate :
    -- the calculation of the text for `x = p/q` and the multiples `n = p m` of `p`
    (∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      (∀ m : ℕ, 1 ≤ m →
        (1 + (p / q : ℝ) / (p * m : ℕ)) ^ (p * m) = (1 + 1 / ((q * m : ℕ) : ℝ)) ^ (p * m) ∧
        (1 + (p / q : ℝ) / (p * m : ℕ)) ^ (p * m) =
          ((1 + 1 / ((q * m : ℕ) : ℝ)) ^ (q * m)) ^ (p / q : ℝ)) ∧
      Tendsto (fun m : ℕ => (1 + (p / q : ℝ) / (p * m : ℕ)) ^ (p * m)) atTop
        (𝓝 (Real.exp 1 ^ (p / q : ℝ))) ∧
      Real.exp 1 ^ (p / q : ℝ) = Real.exp (p / q)) ∧
    -- for every real `x` the limit is `e^x`, and `e^x` is the sum of all `x^k/k!`
    (∀ x : ℝ, Tendsto (fun n : ℕ => (1 + x / n) ^ n) atTop (𝓝 (Real.exp x)) ∧
      HasSum (fun k : ℕ => x ^ k / k !) (Real.exp x)) ∧
    -- `1 + x ≤ e^x`, with equality only for `x = 0`
    (∀ x : ℝ, 1 + x ≤ Real.exp x ∧ (1 + x = Real.exp x ↔ x = 0)) ∧
    -- for `x > 0` more payments are better, so one payment gives at most as much as `n` payments,
    -- and these give less than payments at every moment
    (∀ x : ℝ, 0 < x → ∀ n : ℕ, 1 ≤ n →
      (1 + x / n) ^ n < (1 + x / (n + 1 : ℕ)) ^ (n + 1) ∧
      1 + x ≤ (1 + x / n) ^ n ∧ (1 + x / n) ^ n < Real.exp x) := by
  have calculation (p q m : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 1 ≤ m) :
      (1 + (p / q : ℝ) / (p * m : ℕ)) ^ (p * m) = (1 + 1 / ((q * m : ℕ) : ℝ)) ^ (p * m) ∧
      (1 + (p / q : ℝ) / (p * m : ℕ)) ^ (p * m) =
        ((1 + 1 / ((q * m : ℕ) : ℝ)) ^ (q * m)) ^ (p / q : ℝ) := by
    have p0 : (0 : ℝ) < p := by exact_mod_cast hp
    have q0 : (0 : ℝ) < q := by exact_mod_cast hq
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e : (p / q : ℝ) / (p * m : ℕ) = 1 / ((q * m : ℕ) : ℝ) := by push_cast; field_simp
    refine ⟨by rw [e], ?_⟩
    rw [e, ← Real.rpow_natCast _ (q * m), ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  refine ⟨fun p q hp hq => ⟨fun m hm => calculation p q m hp hq hm, ?_, Real.exp_one_rpow _⟩,
    fun x => ⟨Real.tendsto_one_add_div_pow_exp x, hasSum_exp x⟩, fun x => ⟨?_, ?_, ?_⟩,
    fun x hx => ?_⟩
  · have sub : Tendsto (fun m : ℕ => q * m) atTop atTop :=
      tendsto_id.const_mul_atTop' (by omega)
    have lim := ((Real.tendsto_one_add_div_pow_exp 1).comp sub).rpow_const
      (p := (p / q : ℝ)) (Or.inl (Real.exp_pos 1).ne')
    refine lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (calculation p q m hp hq hm).2.symm
  · linarith [Real.add_one_le_exp x]
  · intro h
    by_contra hx
    linarith [Real.add_one_lt_exp hx]
  · rintro rfl
    simp
  · have mono : StrictMono fun i : ℕ => (1 + x / (i + 1 : ℕ)) ^ (i + 1) :=
      strictMono_nat_of_lt_succ fun i => rises x hx (i + 1) (by omega)
    have lim := (tendsto_add_atTop_iff_nat 1).2 (Real.tendsto_one_add_div_pow_exp x)
    intro n hn
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    refine ⟨rises x hx _ hn, ?_, ?_⟩
    · simpa using mono.monotone (Nat.zero_le i)
    · exact (mono (Nat.lt_succ_self i)).trans_le (mono.monotone.ge_of_tendsto lim (i + 1))

end Arche.Developments.TheGenerousBank.Claim7
