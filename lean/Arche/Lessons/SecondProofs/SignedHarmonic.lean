import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

noncomputable section

namespace Arche.Lessons.SecondProofs.SignedHarmonic

open Filter Finset Real
open scoped Topology

/-- The terms `1, -1/2, 1/3, …`; index zero is the first term. -/
def a (n : ℕ) : ℝ := (-1) ^ n / ((n:ℝ)+1)

/-- The number of the term at the place `n`. The place `s` of round `r` (both from zero) holds the
positive term with the number `r p + s` if `s < p`, and otherwise the negative term with the number
`r q + (s - p)`, each kind counted from zero in its order. -/
def place (p q n : ℕ) : ℕ :=
  if n % (p+q) < p then 2 * (n / (p+q) * p + n % (p+q))
  else 2 * (n / (p+q) * q + (n % (p+q) - p)) + 1

lemma place_eq {p q r s : ℕ} (hs : s < p + q) :
    place p q (r * (p+q) + s) = if s < p then 2 * (r * p + s) else 2 * (r * q + (s - p)) + 1 := by
  have h1 : (r * (p+q) + s) % (p+q) = s := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have h2 : (r * (p+q) + s) / (p+q) = r := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]
  rw [place, h1, h2]

/-- The rule describes a rearrangement. -/
lemma place_bijective {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : Function.Bijective (place p q) := by
  let back : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 / p * (p+q) + m / 2 % p
    else m / 2 / q * (p+q) + (p + m / 2 % q)
  refine Function.bijective_iff_has_inverse.mpr ⟨back, fun n => ?_, fun m => ?_⟩
  · obtain ⟨r, s, hs, rfl⟩ : ∃ r s, s < p + q ∧ n = r * (p+q) + s :=
      ⟨n / (p+q), n % (p+q), Nat.mod_lt _ (by omega), (Nat.div_add_mod' n (p+q)).symm⟩
    rw [place_eq hs]
    split_ifs with h
    · have e1 : 2 * (r * p + s) % 2 = 0 := by omega
      have e2 : 2 * (r * p + s) / 2 = p * r + s := by rw [mul_comm p]; omega
      simp only [back, e1, e2, ite_true]
      rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h,
        add_zero]
    · have h' : s - p < q := by omega
      have e1 : (2 * (r * q + (s - p)) + 1) % 2 = 1 := by omega
      have e2 : (2 * (r * q + (s - p)) + 1) / 2 = q * r + (s - p) := by rw [mul_comm q]; omega
      simp only [back, e1, e2, one_ne_zero, ite_false]
      rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h', Nat.mod_eq_of_lt h',
        add_zero]
      omega
  · simp only [back]
    split_ifs with h
    · have b := Nat.mod_lt (m/2) (show 0 < p by omega)
      rw [place_eq (by omega), ite_eq_left b, Nat.div_add_mod']
      omega
    · have b := Nat.mod_lt (m/2) (show 0 < q by omega)
      rw [place_eq (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.div_add_mod']
      omega

/-! ### Step 1 -/

/-- The sum of `1, 1/3, …` with `m` terms. -/
lemma oddSum (m : ℕ) : ∑ i ∈ range m, 1 / (2 * (i:ℝ) + 1) =
    (harmonic (2*m) : ℝ) - 1/2 * (harmonic m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show 2 * (m+1) = 2 * m + 1 + 1 by ring, harmonic_succ, harmonic_succ,
      harmonic_succ]
    push_cast
    field_simp
    ring

/-- The sum of `1/2, 1/4, …` with `m` terms. -/
lemma evenSum (m : ℕ) : ∑ i ∈ range m, 1 / (2 * (i:ℝ) + 2) = 1/2 * (harmonic m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, harmonic_succ]
    push_cast
    field_simp

lemma a_even (k : ℕ) : a (2*k) = 1 / (2 * (k:ℝ) + 1) := by simp [a]

lemma a_odd (k : ℕ) : a (2*k+1) = -(1 / (2 * (k:ℝ) + 2)) := by
  simp only [a, (odd_two_mul_add_one k).neg_one_pow]
  push_cast
  ring

/-- The partial sum after `r` rounds. -/
lemma rounds (p q r : ℕ) : ∑ i ∈ range (r * (p+q)), a (place p q i) =
    (harmonic (2 * (r*p)) : ℝ) - 1/2 * (harmonic (r*p) : ℝ) - 1/2 * (harmonic (r*q) : ℝ) := by
  rw [← oddSum, ← evenSum]
  induction r with
  | zero => simp
  | succ r ih =>
    have round : ∑ s ∈ range (p+q), a (place p q (r * (p+q) + s)) =
        ∑ s ∈ range p, 1 / (2 * ((r * p + s : ℕ):ℝ) + 1) -
          ∑ s ∈ range q, 1 / (2 * ((r * q + s : ℕ):ℝ) + 2) := by
      rw [sum_range_add, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      · refine sum_congr rfl (fun s hs => ?_)
        have hs := mem_range.mp hs
        rw [place_eq (by omega), ite_eq_left hs, a_even]
      · refine sum_congr rfl (fun s hs => ?_)
        have hs := mem_range.mp hs
        rw [place_eq (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, a_odd]
    rw [add_mul, one_mul, sum_range_add, ih, round, add_mul, one_mul, add_mul, one_mul,
      sum_range_add _ (r*p) p, sum_range_add _ (r*q) q]
    ring

/-- Step 1. The limit after full rounds. -/
lemma step1 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Tendsto (fun r => ∑ i ∈ range (r * (p+q)), a (place p q i)) atTop
      (𝓝 (log 2 + 1/2 * log (p/q))) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have grow (c : ℕ) (hc : 1 ≤ c) : Tendsto (fun r : ℕ => r * c) atTop atTop :=
    tendsto_id.atTop_mul_const' hc
  have γ := tendsto_harmonic_sub_log
  have t1 := γ.comp ((tendsto_id.const_mul_atTop' two_pos).comp (grow p hp))
  have t2 := (γ.comp (grow p hp)).const_mul (1/2)
  have t3 := (γ.comp (grow q hq)).const_mul (1/2)
  have t := ((t1.sub t2).sub t3).add_const (log 2 + 1/2 * log (p/q))
  rw [show eulerMascheroniConstant - 1/2 * eulerMascheroniConstant
    - 1/2 * eulerMascheroniConstant + (log 2 + 1/2 * log (p/q)) = log 2 + 1/2 * log (p/q) by ring] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [rounds]
  simp only [Function.comp, id]
  push_cast
  rw [log_mul two_ne_zero (by positivity), log_mul hr'.ne' hp'.ne', log_mul hr'.ne' hq'.ne',
    log_div hp'.ne' hq'.ne']
  ring

/-! ### Step 2 -/

/-- A term of round `r + 1` has a size of at most `1/(2r)`. -/
lemma size {p q r s : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : s < p + q) :
    |a (place p q (r * (p+q) + s))| ≤ 1 / (2 * (r:ℝ)) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [place_eq hs]
  split_ifs with h
  · have : (r:ℝ) ≤ ((r * p + s : ℕ):ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right r hp).trans (Nat.le_add_right _ _)
    rw [a_even, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · have : (r:ℝ) ≤ ((r * q + (s - p) : ℕ):ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right r hq).trans (Nat.le_add_right _ _)
    rw [a_odd, abs_neg, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Step 2. The rearranged series converges. -/
lemma step2 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Tendsto (fun n => ∑ i ∈ range n, a (place p q i)) atTop (𝓝 (log 2 + 1/2 * log (p/q))) := by
  have rounds_ : Tendsto (fun n : ℕ => n / (p+q)) atTop atTop :=
    Nat.tendsto_div_const_atTop (by omega)
  have main := (step1 hp hq).comp rounds_
  have bound : Tendsto (fun n : ℕ => ((p+q : ℕ):ℝ) / (2 * ((n / (p+q) : ℕ):ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp rounds_).const_mul_atTop two_pos)
  have rest : Tendsto (fun n => ∑ i ∈ range n, a (place p q i) -
      ∑ i ∈ range (n / (p+q) * (p+q)), a (place p q i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ bound
    filter_upwards [rounds_.eventually_ge_atTop 1] with n hn
    have hs : n % (p+q) < p + q := Nat.mod_lt _ (by omega)
    have e : ∑ i ∈ range n, a (place p q i) = ∑ i ∈ range (n / (p+q) * (p+q)), a (place p q i) +
        ∑ s ∈ range (n % (p+q)), a (place p q (n / (p+q) * (p+q) + s)) := by
      rw [← sum_range_add, Nat.div_add_mod']
    rw [e, add_sub_cancel_left]
    calc _ ≤ ∑ s ∈ range (n % (p+q)), 1 / (2 * ((n / (p+q) : ℕ):ℝ)) :=
          norm_sum_le_of_le _ (fun s h => size hp hq hn ((mem_range.mp h).trans hs))
      _ = (n % (p+q) : ℕ) * (1 / (2 * ((n / (p+q) : ℕ):ℝ))) := by simp
      _ ≤ ((p+q : ℕ):ℝ) * (1 / (2 * ((n / (p+q) : ℕ):ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs.le) (by positivity)
      _ = _ := by rw [mul_one_div]
  have := rest.add main
  rw [zero_add] at this
  exact this.congr (fun n => by simp only [Function.comp]; ring)

/-- Step 3. When the sum is zero. -/
lemma step3 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    log 2 + 1/2 * log (p/q) = 0 ↔ q = 4 * p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have e : log 2 + 1/2 * log (p/q) = 1/2 * log (4 * (p/q)) := by
    rw [log_mul (by norm_num) (by positivity), show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast; ring
  have : log 2 + 1/2 * log (p/q) = 0 ↔ 4 * ((p:ℝ)/q) = 1 := by
    rw [e]
    constructor
    · intro h
      exact eq_one_of_pos_of_log_eq_zero (by positivity) (by linarith)
    · intro h; rw [h, log_one, mul_zero]
  rw [this, ← mul_div_assoc, div_eq_one_iff_eq hq'.ne']
  constructor
  · intro h; exact_mod_cast h.symm
  · intro h; rw [h]; push_cast; rfl

/-- x.ana.second-proofs.p-and-q-signs.solution. The rule `place p q` is a rearrangement of the
series, its sum is `log 2 + 1/2 log (p/q)`, and this is zero exactly for `q = 4p`. -/
theorem signedHarmonic {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Function.Bijective (place p q) ∧
    Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ) ^ place p q i / ((place p q i : ℝ) + 1)) atTop
      (𝓝 (log 2 + 1/2 * log (p/q))) ∧
    (log 2 + 1/2 * log (p/q) = 0 ↔ q = 4 * p) :=
  ⟨place_bijective hp hq, step2 hp hq, step3 hp hq⟩

/-- The beginning of the series for `p = 1` and `q = 4`, as in the remark. -/
example : (List.range 7).map (place 1 4) = [0, 1, 3, 5, 7, 2, 9] := by decide

end Arche.Lessons.SecondProofs.SignedHarmonic
