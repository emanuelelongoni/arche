import Mathlib

open Polynomial

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Weights

noncomputable section

def weight (n t x : ℕ) : ℝ :=
  1 / ((x.factorial : ℝ) * (n+t-1-x).factorial *
    (2*n-1-x).factorial * (n-t+x).factorial)

def B (n t : ℕ) (x : ℝ) : ℝ := ((n : ℝ)+t-1-x)*(2*(n : ℝ)-1-x)
def E (n t : ℕ) (x : ℝ) : ℝ := x*((n : ℝ)-t+x)

private theorem balance (n t x : ℕ) (hn : 1 ≤ n) (ht : t ≤ n) (hx : x < n+t-1) :
    weight n t (x+1) * E n t (x+1) = weight n t x * B n t x := by
  have a : n+t-1-x = (n+t-1-(x+1)) + 1 := by omega
  have b : 2*n-1-x = (2*n-1-(x+1)) + 1 := by omega
  have d : n-t+(x+1) = (n-t+x) + 1 := by omega
  have ha : ((n+t-1-x : ℕ) : ℝ) = (n : ℝ)+t-1-x := by
    push_cast [Nat.cast_sub (show x ≤ n+t-1 by omega), Nat.cast_sub (show 1 ≤ n+t by omega)]
    ring
  have hb : ((2*n-1-x : ℕ) : ℝ) = 2*(n : ℝ)-1-x := by
    push_cast [Nat.cast_sub (show x ≤ 2*n-1 by omega), Nat.cast_sub (show 1 ≤ 2*n by omega)]
    ring
  unfold weight B E
  conv_rhs => rw [a, b]
  rw [d, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast [Nat.cast_sub ht]
  have fa : (0 : ℝ) < (n+t-1-(x+1)).factorial := by positivity
  have fb : (0 : ℝ) < (2*n-1-(x+1)).factorial := by positivity
  have fc : (0 : ℝ) < x.factorial := by positivity
  have fd : (0 : ℝ) < (n-t+x).factorial := by positivity
  have ap : ((n+t-1-(x+1) : ℕ) : ℝ) + 1 = (n : ℝ)+t-1-x := by rw [← ha, a, Nat.cast_add, Nat.cast_one]
  have bp : ((2*n-1-(x+1) : ℕ) : ℝ) + 1 = 2*(n : ℝ)-1-x := by rw [← hb, b, Nat.cast_add, Nat.cast_one]
  rw [← ap, ← bp]
  have hp : (0 : ℝ) < 1 + (n : ℝ) - t + x := by
    have htR : (t : ℝ) ≤ n := by exact_mod_cast ht
    have hxR : (0 : ℝ) ≤ x := by positivity
    linarith
  field_simp [ne_of_gt hp]
  ring_nf
  field_simp [ne_of_gt hp]
  ring

def operator (n t : ℕ) (k : ℕ) : ℝ[X] :=
  (C ((n : ℝ)+t-1) - X) * (C (2*(n : ℝ)-1) - X) * (X^k - (X+1)^k) +
    X * (C ((n : ℝ)-t) + X) * (X^k - (X-1)^k)

private def diffPower (k : ℕ) (s : ℝ) : ℝ[X] := X^k - (X+C s)^k

private theorem coeff_high (k j : ℕ) (s : ℝ) (hj : k ≤ j) :
    (diffPower k s).coeff j = 0 := by
  rcases eq_or_lt_of_le hj with rfl | hh
  · simp [diffPower, coeff_X_add_C_pow]
  · simp [diffPower, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hh, hh.ne.symm]

private theorem coeff_first (k : ℕ) (s : ℝ) (hk : 1 ≤ k) :
    (diffPower k s).coeff (k-1) = -(k : ℝ)*s := by
  have ne : k ≠ k-1 := by omega
  have e : k - (k-1) = 1 := by omega
  simp [diffPower, coeff_X_pow, coeff_X_add_C_pow, ne.symm, e, Nat.choose_symm hk, mul_comm]

private theorem coeff_second (k : ℕ) (s : ℝ) (hk : 2 ≤ k) :
    (diffPower k s).coeff (k-2) = -(k : ℝ)*((k : ℝ)-1)/2*s^2 := by
  have ne : k ≠ k-2 := by omega
  have e : k - (k-2) = 2 := by omega
  simp [diffPower, coeff_X_pow, coeff_X_add_C_pow, ne.symm, e, Nat.choose_symm hk, Nat.cast_choose_two]
  ring

private theorem op_expand (n t k : ℕ) :
    operator n t k =
      X^2 * (diffPower k 1 + diffPower k (-1)) -
        C (3*(n : ℝ)+t-2) * (X * diffPower k 1) +
        C ((n : ℝ)-t) * (X * diffPower k (-1)) +
        C (((n : ℝ)+t-1)*(2*(n : ℝ)-1)) * diffPower k 1 := by
  unfold operator diffPower
  simp only [map_one, map_neg, sub_eq_add_neg, map_add, map_mul, map_ofNat]
  ring

private theorem coeff_shift (p : ℝ[X]) (j : ℕ) :
    (X * p).coeff j = if 1 ≤ j then p.coeff (j-1) else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul' p 1 j

set_option maxHeartbeats 1500000 in
private theorem lower_order (n t k : ℕ) :
    ∃ q : ℝ[X], q.degree < (k : ℕ) ∧
      operator n t k = C ((k : ℝ)*(4*(n : ℝ)-1-k)) * X^k + q := by
  let lead : ℝ[X] := C ((k : ℝ)*(4*(n : ℝ)-1-k)) * X^k
  refine ⟨operator n t k - lead, ?_, by dsimp [lead]; ring⟩
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  rw [coeff_sub, op_expand]
  simp only [coeff_add, coeff_sub, coeff_C_mul]
  change ((X^2 * (diffPower k 1 + diffPower k (-1))).coeff j -
      (3*(n : ℝ)+t-2)*(X*diffPower k 1).coeff j +
      ((n : ℝ)-t)*(X*diffPower k (-1)).coeff j +
      (((n : ℝ)+t-1)*(2*(n : ℝ)-1)) * (diffPower k 1).coeff j) -
    (lead.coeff j) = 0
  rw [coeff_high k j 1 hj]
  dsimp [lead]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk : k = 0
  · subst k
    simp [diffPower]
  have hkpos : 1 ≤ k := by omega
  by_cases hj_eq : j = k
  · subst j
    rw [coeff_X_pow_mul', coeff_shift, coeff_shift, coeff_add]
    simp only [ite_eq_left hkpos, ite_true]
    rw [coeff_first k 1 hkpos, coeff_first k (-1) hkpos]
    by_cases hk₂ : 2 ≤ k
    · rw [ite_eq_left hk₂, coeff_second k 1 hk₂, coeff_second k (-1) hk₂]
      ring
    · have h1 : k = 1 := by omega
      subst k
      norm_num
      ring
  · have hj1 : 1 ≤ j := by omega
    have hj2 : 2 ≤ j := by omega
    rw [coeff_X_pow_mul', coeff_shift, coeff_shift, coeff_add,
      ite_eq_left hj1, ite_eq_left hj1, ite_eq_left hj2,
      coeff_high k (j-1) 1 (by omega), coeff_high k (j-1) (-1) (by omega)]
    simp only [ite_eq_right hj_eq, mul_zero, sub_zero, add_zero]
    by_cases hh : j = k+1
    · rw [show j-2 = k-1 by omega, coeff_first k 1 hkpos, coeff_first k (-1) hkpos]
      ring
    · rw [coeff_high k (j-2) 1 (by omega), coeff_high k (j-2) (-1) (by omega), add_zero]

theorem low_degree (n t : ℕ) (hn : 1 ≤ n) (ht : t ≤ n) :
    (∀ x : ℕ, x < n+t-1 → weight n t (x+1)*E n t (x+1) = weight n t x*B n t x) ∧
    (∀ k : ℕ, ∃ q : ℝ[X], q.degree < (k : ℕ) ∧
      operator n t k = C ((k : ℝ)*(4*(n : ℝ)-1-k)) * X^k + q) :=
  ⟨fun x => balance n t x hn ht, lower_order n t⟩

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Weights
