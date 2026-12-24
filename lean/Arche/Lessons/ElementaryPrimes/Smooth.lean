import Mathlib
import Arche.Lessons.AnalyticPrimes.Mertens
import Arche.Lessons.ArithmeticFunctions.ChebyshevOrder
import Arche.Lessons.ArithmeticFunctions.HarmonicSum

/-! Numbers with only small prime factors: nt.elementary-primes.smooth.proof. -/

namespace Arche.Lessons.ElementaryPrimes.Smooth
open Finset Real Filter Topology Classical
open AnalyticPrimes.Mertens (primes S reciprocal)
noncomputable section

/-- The number of positive integers `n ≤ x` all of whose prime factors are at most `y`. -/
def Psi (x y : ℝ) : ℕ :=
  ((Icc 1 ⌊x⌋₊).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ y).card

/-- Dickman's function on `[0, 2]`. -/
def rho (u : ℝ) : ℝ := if u ≤ 1 then 1 else 1 - log u

lemma rho_of_one_le {u : ℝ} (hu : 1 ≤ u) : rho u = 1 - log u := by
  unfold rho
  split
  · rw [show u = 1 by linarith, log_one, sub_zero]
  · rfl

lemma one_le_quot {x : ℝ} (hx : 2 ≤ x) : 1 ≤ x / log x := by
  rw [one_le_div (log_pos (by linarith))]
  linarith [log_le_sub_one_of_pos (show 0 < x by linarith)]

lemma floor_close {x : ℝ} (hx : 0 ≤ x) : |(⌊x⌋₊:ℝ) - x| ≤ 1 := by
  have := Nat.floor_le hx
  have := Nat.lt_floor_add_one x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Step 1. The range `0 < u ≤ 1`, with `C = 1`. -/
lemma trivial_range {x u : ℝ} (hx : 2 ≤ x) (u0 : 0 < u) (hu : u ≤ 1) :
    |(Psi x (x ^ (1 / u)) : ℝ) - rho u * x| ≤ x / log x := by
  have x0 : 0 ≤ x := by linarith
  have hy : x ≤ x ^ (1 / u) := by
    conv_lhs => rw [← rpow_one x]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by rwa [one_le_div u0])
  have e : Psi x (x ^ (1 / u)) = ⌊x⌋₊ := by
    unfold Psi
    rw [filter_true_of_mem, Nat.card_Icc, Nat.add_sub_cancel]
    intro n hn p _ hpn
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    have : (p:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd h1 hpn
    exact this.trans (((Nat.le_floor_iff x0).mp h2).trans hy)
  rw [e, rho, ite_eq_left hu, one_mul]
  exact (floor_close x0).trans (one_le_quot hx)

/-- The primes in `(y, x]`. -/
def large (x y : ℝ) : Finset ℕ := (primes x).filter fun p : ℕ => y < p

/-- Step 2. Every number that is not counted has exactly one prime factor above `y`. -/
lemma count_exceptions {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y ^ 2) :
    (Psi x y : ℝ) = ⌊x⌋₊ - ∑ p ∈ large x y, (⌊x / p⌋₊ : ℝ) := by
  have h := card_filter_add_card_filter_not (s := Icc 1 ⌊x⌋₊)
    (fun n => ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ y)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  have e : ((Icc 1 ⌊x⌋₊).filter fun n => ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ y) =
      (large x y).biUnion fun p => (Icc 1 ⌊x⌋₊).filter (p ∣ ·) := by
    ext n
    simp only [mem_filter, mem_biUnion, large, primes, mem_Icc]
    constructor
    · rintro ⟨hn, k⟩
      push Not at k
      obtain ⟨p, pp, hpn, hp⟩ := k
      exact ⟨p, ⟨⟨⟨Nat.zero_le _, (Nat.le_of_dvd hn.1 hpn).trans hn.2⟩, pp⟩, hp⟩, hn, hpn⟩
    · rintro ⟨p, ⟨⟨-, pp⟩, hp⟩, hn, hpn⟩
      exact ⟨hn, fun k => absurd (k p pp hpn) (not_le.mpr hp)⟩
  have d : (large x y : Set ℕ).PairwiseDisjoint fun p => (Icc 1 ⌊x⌋₊).filter (p ∣ ·) := by
    intro p hp q hq hne
    obtain ⟨hp1, hp2⟩ := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨hq1, hq2⟩ := mem_filter.mp (mem_coe.mp hq)
    refine disjoint_left.mpr fun n hn hn' => ?_
    obtain ⟨hn, h1⟩ := mem_filter.mp hn
    have h2 := (mem_filter.mp hn').2
    obtain ⟨n1, n2⟩ := mem_Icc.mp hn
    have h3 := Nat.le_of_dvd n1 (((Nat.coprime_primes (mem_filter.mp hp1).2
      (mem_filter.mp hq1).2).mpr hne).mul_dvd_of_dvd_of_dvd h1 h2)
    have h4 : (p:ℝ) * q ≤ n := by exact_mod_cast h3
    have h5 := (Nat.le_floor_iff hx).mp n2
    nlinarith
  rw [e, card_biUnion d] at h
  have h' : (Psi x y : ℝ) + ∑ p ∈ large x y, (⌊x / p⌋₊ : ℝ) = ⌊x⌋₊ := by
    rw [← h]
    push_cast
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunctions.HarmonicSum.multiples _ _
      (mem_filter.mp (mem_filter.mp hp).1).2.pos, Nat.floor_div_natCast]
  linarith

/-- The number of primes up to `x` in the notation of the certificate of `nt.analytic.mertens`. -/
lemma card_primes {x : ℝ} (hx : 2 ≤ x) : ((primes x).card : ℝ) ≤ 5 * (x / log x) := by
  have : primes x = Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp [primes, Nat.mem_primesLE]
  rw [this, Nat.primesLE_card_eq_primeCounting]
  exact (ArithmeticFunctions.ChebyshevOrder.chebyshevOrder x hx).2

lemma sum_large {x y : ℝ} (hxy : y ≤ x) : ∑ p ∈ large x y, 1 / (p:ℝ) = S x - S y := by
  have h := sum_filter_add_sum_filter_not (primes x) (fun p : ℕ => y < p) fun p => 1 / (p:ℝ)
  have e : (primes x).filter (fun p : ℕ => ¬ y < p) = primes y := by
    ext p
    simp only [primes, mem_filter, mem_Icc, not_lt]
    constructor
    · rintro ⟨⟨-, pp⟩, h⟩
      exact ⟨⟨Nat.zero_le _, Nat.le_floor h⟩, pp⟩
    · rintro ⟨⟨-, h⟩, pp⟩
      exact ⟨⟨⟨Nat.zero_le _, h.trans (Nat.floor_mono hxy)⟩, pp⟩,
        (Nat.le_floor_iff' pp.ne_zero).mp h⟩
  rw [e] at h
  unfold S large
  linarith

/-- Step 3. The range `1 ≤ u ≤ 2`, with `C = 6 + 3 · 8`. -/
lemma main_range {x u : ℝ} (hx : 2 ≤ x) (h1 : 1 ≤ u) (h2 : u ≤ 2) :
    |(Psi x (x ^ (1 / u)) : ℝ) - rho u * x| ≤ 30 * (x / log x) := by
  have x0 : 0 < x := by linarith
  have u0 : 0 < u := by linarith
  have l : 0 < log x := log_pos (by linarith)
  have q := one_le_quot hx
  have lu0 : 0 ≤ log u := log_nonneg h1
  have lu1 : log u ≤ 1 := by linarith [log_le_sub_one_of_pos u0]
  rw [rho_of_one_le h1]
  rcases lt_or_ge x 4 with hx4 | hx4
  · have hP : (Psi x (x ^ (1 / u)) : ℝ) ≤ x := by
      refine le_trans ?_ (Nat.floor_le x0.le)
      have := card_filter_le (Icc 1 ⌊x⌋₊)
        fun n => ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ x ^ (1 / u)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hP0 : (0:ℝ) ≤ Psi x (x ^ (1 / u)) := Nat.cast_nonneg _
    have r0 : 0 ≤ (1 - log u) * x := mul_nonneg (by linarith) x0.le
    have r1 : (1 - log u) * x ≤ x := mul_le_of_le_one_left x0.le (by linarith)
    have l2 : log x < 2 := by
      have := log_lt_log x0 hx4
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow] at this
      have := log_two_lt_d9
      push_cast at *
      linarith
    have : x ≤ 2 * (x / log x) := by
      rw [← mul_div_assoc, le_div_iff₀ l]
      nlinarith
    refine abs_le.mpr ⟨by linarith, by linarith⟩
  set y := x ^ (1 / u) with hy
  have y0 : 0 ≤ y := by positivity
  have hle : (1:ℝ) / 2 ≤ 1 / u := one_div_le_one_div_of_le u0 h2
  have ysq : x ≤ y ^ 2 := by
    rw [hy, ← rpow_natCast, ← rpow_mul x0.le]
    conv_lhs => rw [← rpow_one x]
    refine rpow_le_rpow_of_exponent_le (by linarith) ?_
    push_cast
    linarith
  have y2 : 2 ≤ y := by nlinarith
  have yx : y ≤ x := by
    conv_rhs => rw [← rpow_one x]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by rw [div_le_one u0]; exact h1)
  have ly : log y = log x / u := by rw [hy, log_rpow x0]; ring
  have ly0 : 0 < log y := log_pos (by linarith)
  have ll : log (log x) - log (log y) = log u := by
    rw [ly, log_div l.ne' u0.ne']
    ring
  obtain ⟨B, hB⟩ := reciprocal
  have m1 := abs_le.mp (hB x hx)
  have m2 := abs_le.mp (hB y y2)
  have m3 : 8 / log y ≤ 16 / log x := by
    rw [ly, div_div_eq_mul_div]
    gcongr
    linarith
  have s : |∑ p ∈ large x y, 1 / (p:ℝ) - log u| ≤ 24 / log x := by
    rw [sum_large yx]
    have : 24 / log x = 8 / log x + 16 / log x := by ring
    refine abs_le.mpr ⟨by linarith [m1.1, m2.2], by linarith [m1.2, m2.1]⟩
  have s' : |x * ∑ p ∈ large x y, 1 / (p:ℝ) - x * log u| ≤ 24 * (x / log x) := by
    rw [← mul_sub, abs_mul, abs_of_pos x0]
    refine (mul_le_mul_of_nonneg_left s x0.le).trans (le_of_eq (by ring))
  have r : |∑ p ∈ large x y, (⌊x / p⌋₊ : ℝ) - x * ∑ p ∈ large x y, 1 / (p:ℝ)| ≤
      5 * (x / log x) := by
    rw [mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ p ∈ large x y, (1:ℝ) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
          rw [mul_one_div]
          exact floor_close (by positivity)
      _ = (large x y).card := by simp
      _ ≤ (primes x).card := by exact_mod_cast card_filter_le _ _
      _ ≤ _ := card_primes hx
  rw [count_exceptions x0.le y0 ysq]
  have f := abs_le.mp (floor_close x0.le)
  have s' := abs_le.mp s'
  have r := abs_le.mp r
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [f.1, f.2, s'.1, s'.2, r.1, r.2]

/-- The remark on `u = 2`: the limit is `1 - ln 2 = 0.306…`. -/
theorem rho_two : rho 2 = 1 - log 2 ∧ 0.306 < rho 2 ∧ rho 2 < 0.307 := by
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  rw [rho_of_one_le one_le_two]
  exact ⟨rfl, by linarith, by linarith⟩

/-- nt.elementary-primes.smooth.proof. One constant for all `x ≥ 2` and `0 < u ≤ 2`, and the
limit for fixed `u`. -/
theorem smooth :
    (∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ u : ℝ, 0 < u → u ≤ 2 →
      |(Psi x (x ^ (1 / u)) : ℝ) - rho u * x| ≤ C * x / log x) ∧
    ∀ u : ℝ, 0 < u → u ≤ 2 →
      Tendsto (fun x : ℝ => 1 / x * (Psi x (x ^ (1 / u)) : ℝ)) atTop (𝓝 (rho u)) := by
  have b : ∀ x : ℝ, 2 ≤ x → ∀ u : ℝ, 0 < u → u ≤ 2 →
      |(Psi x (x ^ (1 / u)) : ℝ) - rho u * x| ≤ 30 * x / log x := by
    intro x hx u u0 u2
    rw [mul_div_assoc]
    rcases le_total u 1 with h | h
    · exact (trivial_range hx u0 h).trans (by linarith [one_le_quot hx])
    · exact main_range hx h u2
  refine ⟨⟨30, b⟩, fun u u0 u2 => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_ge_atTop (2:ℝ)).mono fun x hx => ?_)
    (tendsto_log_atTop.const_div_atTop (30:ℝ))
  have x0 : 0 < x := by linarith
  have e : 1 / x * (Psi x (x ^ (1 / u)) : ℝ) - rho u =
      ((Psi x (x ^ (1 / u)) : ℝ) - rho u * x) / x := by field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos x0, div_le_iff₀ x0]
  exact (b x hx u u0 u2).trans (le_of_eq (by ring))

end
end Arche.Lessons.ElementaryPrimes.Smooth
