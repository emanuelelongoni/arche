import Arche.Lessons.ContinuedFractions.Euler
import Arche.Lessons.ContinuedFractions.Error
import Arche.Lessons.NumberFieldUnits.HalfSquare

namespace Arche.Lessons.Astra.NtContinuedFractionsNumbers1.EDistance

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions
open Arche.Lessons.NumberFieldUnits
open Filter

local notation "e" => Real.exp 1
local notation "Q" => fun k : ℕ => q e (k + 1)

private lemma irrationalE : Irrational e := Euler.euler.2.1

private lemma digit (k : ℕ) : 1 ≤ a e (k + 1) := Error.digit_pos irrationalE k

private lemma digit_bound (k : ℕ) : 3 * (a e (k + 1) + 2) ≤ 2 * (k : ℤ) + 10 := by
  obtain ⟨first, middle, last⟩ := Euler.euler.2.2.2 (k / 3 + 1) (by omega)
  have cases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases cases with h | h | h
  · rw [show k + 1 = 3 * (k / 3 + 1) - 2 by omega, first]
    omega
  · rw [show k + 1 = 3 * (k / 3 + 1) - 1 by omega, middle]
    push_cast
    omega
  · rw [show k + 1 = 3 * (k / 3 + 1) by omega, last]
    omega

private lemma den0 : Q 0 = 1 := rfl
private lemma den1 : Q 1 = 1 := by
  have h : a e 1 = 1 := (Euler.euler.2.2.2 1 (by decide)).1
  change a e 1 * 1 + 0 = 1
  omega

private lemma den_le (k : ℕ) : Q k ≤ Q (k + 1) := by
  change Q k ≤ a e (k + 1) * Q k + q e k
  exact le_add_of_le_of_nonneg
    (le_mul_of_one_le_left (pos irrationalE k).2.le (digit k)) (pos irrationalE k).1

private lemma den_lt (k : ℕ) : Q (k + 1) < Q (k + 2) := by
  change Q (k + 1) < a e (k + 2) * Q (k + 1) + Q k
  exact lt_add_of_le_of_pos
    (le_mul_of_one_le_left (pos irrationalE (k + 1)).2.le (digit (k + 1))) (pos irrationalE k).2

private lemma den_linear (k : ℕ) : (k : ℤ) + 2 ≤ Q (k + 2) := by
  induction k with
  | zero =>
    have h : a e 2 = 2 := (Euler.euler.2.2.2 1 (by decide)).2.1
    change 0 + 2 ≤ a e 2 * Q 1 + Q 0
    rw [h, den1, den0]
    norm_num
  | succ k ih =>
    have h : Q (k + 2) < Q (k + 1 + 2) := den_lt (k + 1)
    change ((k : ℤ) + 1) + 2 ≤ Q (k + 1 + 2)
    omega

private lemma digit_den (k : ℕ) : a e (k + 1) + 2 ≤ 4 * Q k := by
  rcases k with _ | _ | k
  · rw [den0, show a e 1 = 1 from (Euler.euler.2.2.2 1 (by decide)).1]
    norm_num
  · rw [den1, show a e 2 = 2 from (Euler.euler.2.2.2 1 (by decide)).2.1]
    norm_num
  · change a e (k + 2 + 1) + 2 ≤ 4 * Q (k + 2)
    have h := digit_bound (k + 2)
    have h' := den_linear k
    omega

private lemma reduced (u v : ℤ) (hv : 1 ≤ v) :
    ∃ r s : ℤ, 1 ≤ s ∧ s ≤ v ∧ IsCoprime r s ∧ (u : ℝ) / v = (r : ℝ) / s := by
  let f := Rat.divInt u v
  have hs : (0 : ℤ) < f.den := by exact_mod_cast f.den_pos
  refine ⟨f.num, f.den, by omega, Int.le_of_dvd (by omega) (Rat.den_dvd u v), ?_, ?_⟩
  · exact Int.isCoprime_iff_gcd_eq_one.mpr f.reduced
  · rw [Int.cast_natCast, ← Rat.cast_def f]
    exact (Rat.cast_divInt u v).symm

private lemma lower_bound (u v : ℤ) (hv : 1 ≤ v) :
    1 / (4 * (v : ℝ)^3) < |e - u / (v : ℝ)| := by
  obtain ⟨r, s, hs, hsv, hcoprime, heq⟩ := reduced u v hv
  have S : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have V : (s : ℝ) ≤ v := by exact_mod_cast hsv
  rw [heq]
  refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) V 3) (by norm_num))) ?_
  by_cases near : |e - r / (s : ℝ)| < 1 / (2 * (s : ℝ)^2)
  · obtain ⟨k, _, rfl, rfl⟩ := HalfSquare.certificate irrationalE r s hs hcoprime near
    have digit' : (a e (k + 1) : ℝ) + 2 ≤ 4 * (Q k : ℝ) := by
      exact_mod_cast digit_den k
    have dp : (0 : ℝ) < (a e (k + 1) : ℝ) + 2 := by
      have d : (1 : ℝ) ≤ a e (k + 1) := by exact_mod_cast digit k
      linarith
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_)
      ((Error.error irrationalE).2.2 k).1
    calc
      ((a e (k + 1) : ℝ) + 2) * (Q k : ℝ)^2 ≤ _ :=
        mul_le_mul_of_nonneg_right digit' (sq_nonneg _)
      _ = 4 * (Q k : ℝ)^3 := by ring
  · refine (one_div_lt_one_div_of_lt (by positivity) ?_).trans_le (le_of_not_gt near)
    nlinarith only [mul_pos (show 0 < 4 * (s : ℝ) - 2 by linarith) (show 0 < (s : ℝ)^2 by positivity)]

private lemma den_exponential (n : ℕ) : (2 : ℤ)^n ≤ Q (2 * n) := by
  induction n with
  | zero => simp [den0]
  | succ n ih =>
    rw [pow_succ, show 2 * (n + 1) = 2 * n + 2 by omega]
    have h : Q (2 * n + 1) + Q (2 * n) ≤ Q (2 * n + 2) := by
      change _ ≤ a e (2 * n + 2) * Q (2 * n + 1) + Q (2 * n)
      exact add_le_add_left (le_mul_of_one_le_left (pos irrationalE (2 * n + 1)).2.le
        (digit (2 * n + 1))) _
    linarith [den_le (2 * n)]

private lemma eventually_large (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, (a e (k + 1) : ℝ) + 2 ≤ (Q k : ℝ)^δ := by
  have hr : 1 < (2 : ℝ)^δ := Real.one_lt_rpow (by norm_num) hδ
  have little := isLittleO_coe_const_pow_of_one_lt (R := ℝ) hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (little.bound (show 0 < (1 : ℝ) / 6 by norm_num))
  refine ⟨2 * (N + 1), fun k hk ↦ ?_⟩
  have hn := hN (k / 2) (by omega)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k / 2)),
    abs_of_pos (pow_pos (zero_lt_one.trans hr) _)] at hn
  have dk : (3 : ℝ) * ((a e (k + 1) : ℝ) + 2) ≤ 2 * (k : ℝ) + 10 := by
    exact_mod_cast digit_bound k
  have ksmall : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k ≤ 2 * (k / 2) + 1 by omega)
  have kbig : (1 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k / 2 by omega)
  have den : (2 : ℝ)^(k / 2) ≤ (Q k : ℝ) := by
    have hmono := monotone_nat_of_le_succ den_le (show 2 * (k / 2) ≤ k by omega)
    exact_mod_cast (den_exponential (k / 2)).trans hmono
  have hpow := Real.rpow_le_rpow (show 0 ≤ (2 : ℝ)^(k / 2) by positivity) den hδ.le
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (↑(k / 2) : ℝ) δ,
    Real.rpow_mul (by norm_num),
    Real.rpow_natCast] at hpow
  linarith

private lemma finite_above_two (δ : ℝ) (hδ : 0 < δ) :
    {z : ℤ × ℤ | 1 ≤ z.2 ∧ |e - z.1 / (z.2 : ℝ)| < 1 / (z.2 : ℝ)^(2 + δ)}.Finite := by
  obtain ⟨N, hN⟩ := eventually_large δ hδ
  let M := max 2 (2 * (N : ℝ) + 10)
  have bounded (u v : ℤ) (hv : 1 ≤ v)
      (close : |e - u / (v : ℝ)| < 1 / (v : ℝ)^(2 + δ)) : (v : ℝ)^δ < M := by
    obtain ⟨r, s, hs, hsv, hcoprime, heq⟩ := reduced u v hv
    have S : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have V : (s : ℝ) ≤ v := by exact_mod_cast hsv
    have vp : (0 : ℝ) < v := by linarith
    have pow' : (v : ℝ)^(2 + δ) = (v : ℝ)^2 * (v : ℝ)^δ := by
      rw [Real.rpow_add vp, Real.rpow_two]
    have compare (B : ℝ) (hB : 0 < B) (lo : 1 / (B * (s : ℝ)^2) < 1 / (v : ℝ)^(2 + δ)) :
        (v : ℝ)^δ < B := by
      rw [one_div_lt_one_div (by positivity) (Real.rpow_pos_of_pos vp _), pow'] at lo
      have hsquare := pow_le_pow_left₀ (show (0 : ℝ) ≤ s by linarith) V 2
      have h := lo.trans_le (mul_le_mul_of_nonneg_left hsquare hB.le)
      rw [mul_comm B] at h
      exact lt_of_mul_lt_mul_left h (sq_nonneg _)
    rw [heq] at close
    by_cases near : |e - r / (s : ℝ)| < 1 / (2 * (s : ℝ)^2)
    · obtain ⟨k, _, rfl, rfl⟩ := HalfSquare.certificate irrationalE r s hs hcoprime near
      have d : (1 : ℝ) ≤ a e (k + 1) := by exact_mod_cast digit k
      have lt' := compare _ (by linarith) (((Error.error irrationalE).2.2 k).1.trans close)
      have hq := Real.rpow_le_rpow (show (0 : ℝ) ≤ Q k by linarith) V hδ.le
      have kN : k < N := by
        by_contra! contra
        linarith [hN k contra]
      have dk : (3 : ℝ) * ((a e (k + 1) : ℝ) + 2) ≤ 2 * (k : ℝ) + 10 := by
        exact_mod_cast digit_bound k
      have kn : (k : ℝ) ≤ N := by exact_mod_cast kN.le
      exact lt'.trans_le (le_max_of_le_right (by linarith))
    · exact (compare 2 (by norm_num) ((le_of_not_gt near).trans_lt close)).trans_le (le_max_left _ _)
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  let L := M ^ δ⁻¹
  have hL : L ^ δ = M := by
    rw [← Real.rpow_mul hM, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
  obtain ⟨T, hT⟩ := exists_nat_gt L
  obtain ⟨U, hU⟩ := exists_nat_gt ((|e| + 1) * (T : ℝ))
  refine ((Set.finite_Icc (-(U : ℤ)) U).prod (Set.finite_Icc 1 (T : ℤ))).subset ?_
  rintro ⟨u, v⟩ ⟨hv, close⟩
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have vp : (0 : ℝ) < v := by linarith
  have vT : (v : ℝ) ≤ T := by
    by_contra! h
    have bound := Real.rpow_le_rpow (Real.rpow_nonneg hM _) ((hT.trans h).le) hδ.le
    rw [hL] at bound
    exact (bound.not_gt (bounded u v hv close))
  have err1 : |e - u / (v : ℝ)| < 1 := close.trans_le
    ((div_le_iff₀ (Real.rpow_pos_of_pos vp _)).2
      (by simpa using Real.one_le_rpow v1 (show 0 ≤ (2 : ℝ) + δ by linarith)))
  have ua : |(u : ℝ)| ≤ (|e| + 1) * (T : ℝ) := by
    have tr := abs_sub (e - (u : ℝ) / v) e
    rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos vp] at tr
    have inner : |(u : ℝ)| / v ≤ |e| + 1 := by linarith
    exact ((div_le_iff₀ vp).1 inner).trans
      (mul_le_mul_of_nonneg_left vT (by positivity))
  have ul := abs_lt.mp (ua.trans_lt hU)
  exact ⟨⟨by exact_mod_cast ul.1.le, by exact_mod_cast ul.2.le⟩, hv, by exact_mod_cast vT⟩

private lemma infinitely_many (c : ℝ) (hc : 0 < c) :
    {r : ℚ | ∃ u v : ℤ, 1 ≤ v ∧ r = Rat.divInt u v ∧
      |e - u / (v : ℝ)| < c / (v : ℝ)^2}.Infinite := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  let k (n : ℕ) := 3 * (M + n + 1) - 2
  let f (n : ℕ) := Rat.divInt (p e (k n + 1)) (Q (k n))
  have kpos (n : ℕ) : 1 ≤ k n := by unfold k; omega
  have kmono : StrictMono k := by intro n m h; unfold k; omega
  have qmono : StrictMono fun n ↦ Q (k n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k n ≠ 0 by have := kpos n; omega)
    have h : k n < k (n + 1) := kmono (Nat.lt_succ_self n)
    exact (by rw [hj]; exact den_lt j : Q (k n) < Q (k n + 1)).trans_le
      (monotone_nat_of_le_succ den_le (by omega : k n + 1 ≤ k (n + 1)))
  have fden (n : ℕ) : ((f n).den : ℤ) = Q (k n) := by
    have coprime := (convergents irrationalE (k n)).2.1
    have hp := (pos irrationalE (k n)).2
    have hg := Int.isCoprime_iff_gcd_eq_one.mp coprime
    change ((Rat.divInt (p e (k n + 1)) (Q (k n))).den : ℤ) = Q (k n)
    rw [Rat.den_divInt, ite_eq_right hp.ne', Int.gcd_comm, hg, Nat.div_one, Int.natAbs_of_nonneg hp.le]
  refine (Set.infinite_range_of_injective (f := f) ?_).mono ?_
  · intro n m eq
    exact qmono.injective (by rw [← fden n, ← fden m, eq])
  · rintro _ ⟨n, rfl⟩
    have hq : 0 < Q (k n) := (pos irrationalE (k n)).2
    have he := ((Error.error irrationalE).2.2 (k n)).2
    refine ⟨_, _, (by omega : 1 ≤ Q (k n)), rfl, he.trans ?_⟩
    have hd := (Euler.euler.2.2.2 (M + n + 1) (by omega)).2.1
    have ha : (a e (k n + 1) : ℝ) = 2 * (M + n + 1 : ℕ) := by
      exact_mod_cast ((show a e (k n + 1) = a e (3 * (M + n + 1) - 1) by
        congr 1).trans hd)
    have hD : 1 / c < (a e (k n + 1) : ℝ) := by rw [ha]; push_cast; linarith
    have hdpos : (0 : ℝ) < a e (k n + 1) := (by positivity : 0 < 1 / c).trans hD
    have hqr : (0 : ℝ) < Q (k n) := by exact_mod_cast hq
    have hquot : 1 / (a e (k n + 1) : ℝ) < c := (div_lt_iff₀ hdpos).2
      (by simpa [mul_comm] using (div_lt_iff₀ hc).1 hD)
    change 1 / ((a e (k n + 1) : ℝ) * (Q (k n) : ℝ)^2) < c / (Q (k n) : ℝ)^2
    rw [← div_div]
    exact div_lt_div_of_pos_right hquot (pow_pos hqr 2)

/-- nt.continued-fractions.e-distance.proof. The cubic bound, finiteness above exponent two,
and infinitely many distinct rational approximations at exponent two. -/
theorem certificate :
    (∀ u v : ℤ, 1 ≤ v → 1 / (4 * (v : ℝ)^3) < |e - u / (v : ℝ)|) ∧
    (∀ δ : ℝ, 0 < δ →
      {z : ℤ × ℤ | 1 ≤ z.2 ∧ |e - z.1 / (z.2 : ℝ)| < 1 / (z.2 : ℝ)^(2 + δ)}.Finite) ∧
    (∀ c : ℝ, 0 < c →
      {r : ℚ | ∃ u v : ℤ, 1 ≤ v ∧ r = Rat.divInt u v ∧
        |e - u / (v : ℝ)| < c / (v : ℝ)^2}.Infinite) :=
  ⟨lower_bound, finite_above_two, infinitely_many⟩

end Arche.Lessons.Astra.NtContinuedFractionsNumbers1.EDistance
