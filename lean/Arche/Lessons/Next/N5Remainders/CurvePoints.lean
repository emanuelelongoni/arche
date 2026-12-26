import Arche.Lessons.Next.N5Remainders.Values

/-! The points of the curve `y ^ 2 = f(x)` modulo `p`, for `f` of degree `3`. -/

namespace Arche.Lessons.Next.N5Remainders.CurvePoints
open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- The number of the pairs `(x, y)` of classes modulo `p` with `y ^ 2 = f(x)`. -/
def points (f : (ZMod p)[X]) : ℕ := #{z : ZMod p × ZMod p | z.2 ^ 2 = f.eval z.1}

/-- The number of the classes `y` with `y ^ 2 = a`. -/
def roots (a : ZMod p) : ℕ := #{y : ZMod p | y ^ 2 = a}

lemma points_eq (f : (ZMod p)[X]) : points f = ∑ x : ZMod p, roots (f.eval x) := by
  simp only [points, roots, card_filter, Fintype.sum_prod_type]

lemma half (h2 : p ≠ 2) : p = 2 * ((p - 1) / 2) + 1 := by
  have := hp.out.eq_two_or_odd
  omega

lemma power_sign (h2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) :
    a ^ ((p - 1) / 2) = 1 ∨ a ^ ((p - 1) / 2) = -1 := by
  have hh := half h2
  have h : (a ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one ha]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm)

lemma one_ne_neg_one (h2 : p ≠ 2) : (1 : ZMod p) ≠ -1 := by
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le h2.symm⟩
  exact (ZMod.neg_one_ne_one).symm

/-- Step 1, the number of the roots: one for `a = 0`, and two or none for `a ≠ 0`. -/
lemma roots_eq (h2 : p ≠ 2) (a : ZMod p) :
    roots a = if a = 0 then 1 else if a ^ ((p - 1) / 2) = 1 then 2 else 0 := by
  have hh := half h2
  split_ifs with h0 h1
  · subst h0
    rw [roots, card_eq_one]
    exact ⟨0, by ext; simp⟩
  · obtain ⟨z, hz⟩ := (ZMod.euler_criterion p h0).mpr
      (by rwa [show p / 2 = (p - 1) / 2 by omega])
    have z0 : z ≠ 0 := by rintro rfl; simp at hz; exact h0 hz
    rw [roots, card_eq_two]
    refine ⟨z, -z, fun h => ?_, ?_⟩
    · have : z * 1 = z * -1 := by rw [mul_one, mul_neg_one]; exact h
      exact one_ne_neg_one h2 (mul_left_cancel₀ z0 this)
    · ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [hz, ← pow_two, sq_eq_sq_iff_eq_or_eq_neg]
  · rw [roots, card_eq_zero, filter_eq_empty_iff]
    intro y _ hy
    apply h1
    rw [show (p - 1) / 2 = p / 2 by omega]
    exact (ZMod.euler_criterion p h0).mp ⟨y, by rw [← hy, pow_two]⟩

/-- Step 1: the number of the roots of `a` is congruent to `1 + a ^ ((p - 1) / 2)`. -/
lemma roots_cast (h2 : p ≠ 2) (a : ZMod p) :
    (roots a : ZMod p) = 1 + a ^ ((p - 1) / 2) := by
  have hh := half h2
  have := hp.out.two_le
  rw [roots_eq h2]
  split_ifs with h0 h1
  · rw [h0, zero_pow (by omega)]; simp
  · rw [h1]; norm_num
  · rw [(power_sign h2 h0).resolve_left h1]; simp

/-- Step 2, which is part (a). -/
lemma points_cast (h2 : p ≠ 2) (f : (ZMod p)[X]) (hf : f.natDegree = 3) :
    (points f : ZMod p) = -(f ^ ((p - 1) / 2)).coeff (p - 1) := by
  have hh := half h2
  have := hp.out.two_le
  have key := Values.one_coefficient (f ^ ((p - 1) / 2))
    (by rw [natDegree_pow, hf, ZMod.card]; omega)
  rw [ZMod.card] at key
  rw [points_eq, Nat.cast_sum]
  simp_rw [roots_cast h2]
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_one, ZMod.natCast_self, zero_add,
    ← key]
  simp only [eval_pow]

lemma cubic_degree : (X ^ 3 + X : (ZMod p)[X]).natDegree = 3 := by compute_degree!

/-- `(X ^ 3 + X) ^ m = X ^ m (X ^ 2 + 1) ^ m` has the exponents `m + 2 i` with `0 ≤ i ≤ m`. -/
lemma cubic_power (m : ℕ) : (X ^ 3 + X : (ZMod p)[X]) ^ m =
    ∑ i ∈ range (m + 1), C (m.choose i : ZMod p) * X ^ (m + 2 * i) := by
  rw [show (X ^ 3 + X : (ZMod p)[X]) = X * (X ^ 2 + 1) by ring, mul_pow, add_pow, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow, C_eq_natCast]
  ring

lemma cubic_coeff (m k : ℕ) : ((X ^ 3 + X : (ZMod p)[X]) ^ m).coeff k =
    ∑ i ∈ range (m + 1), if k = m + 2 * i then (m.choose i : ZMod p) else 0 := by
  rw [cubic_power, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  simp_rw [coeff_C_mul_X_pow]

/-- Step 3: for `p ≡ 3` modulo `4` the coefficient of `X ^ (p - 1)` is `0`. -/
lemma cubic_zero (h : p % 4 = 3) :
    ((X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  rw [cubic_coeff]
  exact sum_eq_zero fun i _ => ite_eq_right (by omega)

/-- Step 4: for `p ≡ 3` modulo `4` the classes `x` and `-x` together give two points. -/
lemma cubic_points (h : p % 4 = 3) : points (X ^ 3 + X : (ZMod p)[X]) = p := by
  have h2 : p ≠ 2 := by omega
  have hodd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  let g (x : ZMod p) : ZMod p := x * (x ^ 2 + 1)
  have he (x : ZMod p) : (X ^ 3 + X : (ZMod p)[X]).eval x = g x := by simp [g]; ring
  -- `-1` is not a square
  have hns (x : ZMod p) : x ^ 2 + 1 ≠ 0 := by
    intro hx
    have h1 : IsSquare (-1 : ZMod p) := ⟨x, by linear_combination -hx⟩
    rw [ZMod.euler_criterion p (neg_ne_zero.mpr one_ne_zero),
      show p / 2 = (p - 1) / 2 by omega, hodd.neg_one_pow] at h1
    exact one_ne_neg_one h2 h1.symm
  have g0 (x : ZMod p) (hx : x ≠ 0) : g x ≠ 0 := mul_ne_zero hx (hns x)
  have gneg (x : ZMod p) : g (-x) = -g x := by simp only [g]; ring
  have pair (x : ZMod p) (hx : x ≠ 0) : roots (g x) + roots (g (-x)) = 2 := by
    rw [roots_eq h2, roots_eq h2, ite_eq_right (g0 x hx), ite_eq_right (g0 _ (neg_ne_zero.mpr hx)),
      gneg, hodd.neg_pow]
    have h1 := one_ne_neg_one h2
    rcases power_sign h2 (g0 x hx) with h | h <;> simp [h, h1.symm]
  have zero : roots (g 0) = 1 := by rw [roots_eq h2]; simp [g]
  have swap : ∑ x ∈ univ.erase (0 : ZMod p), roots (g (-x))
      = ∑ x ∈ univ.erase (0 : ZMod p), roots (g x) :=
    sum_nbij' (- ·) (- ·) (by simp) (by simp) (by simp) (by simp) (by simp)
  have double : 2 * ∑ x ∈ univ.erase (0 : ZMod p), roots (g x) = 2 * (p - 1) := by
    rw [two_mul]
    nth_rw 2 [← swap]
    rw [← sum_add_distrib, sum_congr rfl fun x hx => pair x (ne_of_mem_erase hx), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card, smul_eq_mul, mul_comm]
  rw [points_eq]
  simp_rw [he]
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero]
  have := hp.out.two_le
  omega

/-- Step 5: `p = 13`. -/
lemma cubic_thirteen : ((X ^ 3 + X : (ZMod 13)[X]) ^ 6).coeff 12 = 20 ∧
    points (X ^ 3 + X : (ZMod 13)[X]) = 19 := by
  have h2 : (13 : ℕ) ≠ 2 := by norm_num
  have hc : ((X ^ 3 + X : (ZMod 13)[X]) ^ 6).coeff 12 = 20 := by
    rw [cubic_coeff, sum_eq_single 3 (fun i _ hi => ite_eq_right (by omega)) (by simp)]
    rw [ite_eq_left (by norm_num), show Nat.choose 6 3 = 20 by decide]
    rfl
  refine ⟨hc, ?_⟩
  have h1 : points (X ^ 3 + X : (ZMod 13)[X]) ≡ 6 [MOD 13] := by
    rw [← ZMod.natCast_eq_natCast_iff, points_cast h2 _ cubic_degree]
    change -((X ^ 3 + X : (ZMod 13)[X]) ^ 6).coeff 12 = _
    rw [hc]
    decide
  have h3 : points (X ^ 3 + X : (ZMod 13)[X]) ≤ 26 := by
    rw [points_eq]
    refine (sum_le_card_nsmul univ _ 2 fun x _ => ?_).trans (by simp [ZMod.card])
    rw [roots_eq h2]
    split_ifs <;> norm_num
  -- the zeros of `X (X ^ 2 + 1)` are `0`, `5` and `-5`
  have zeros : #{x : ZMod 13 | (X ^ 3 + X : (ZMod 13)[X]).eval x = 0} = 3 := by
    have : (univ.filter fun x : ZMod 13 => (X ^ 3 + X : (ZMod 13)[X]).eval x = 0) = {0, 5, -5} := by
      ext x
      have hx : (X ^ 3 + X : (ZMod 13)[X]).eval x = x * ((x - 5) * (x + 5)) := by
        have : (26 : ZMod 13) = 0 := rfl
        simp only [eval_add, eval_pow, eval_X]
        linear_combination x * this
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hx, mul_eq_zero,
        sub_eq_zero, add_eq_zero_iff_eq_neg]
    rw [this]
    decide
  have h4 : points (X ^ 3 + X : (ZMod 13)[X]) % 2 = 1 := by
    have parity (a : ZMod 13) : roots a % 2 = if a = 0 then 1 else 0 := by
      rw [roots_eq h2]
      split_ifs <;> norm_num
    rw [points_eq, sum_nat_mod]
    simp_rw [parity]
    rw [← card_filter, zeros]
  rw [Nat.ModEq] at h1
  omega

/-- Certifies `x.nt.remainders.curve-points.solution`. -/
theorem curvePoints (h2 : p ≠ 2) :
    (∀ f : (ZMod p)[X], f.natDegree = 3 →
      (points f : ZMod p) = -(f ^ ((p - 1) / 2)).coeff (p - 1)) ∧
    (p % 4 = 3 → (points (X ^ 3 + X : (ZMod p)[X]) : ZMod p) = 0 ∧
      points (X ^ 3 + X : (ZMod p)[X]) = p) ∧
    points (X ^ 3 + X : (ZMod 13)[X]) = 19 :=
  ⟨points_cast h2, fun h => ⟨by rw [points_cast h2 _ cubic_degree, cubic_zero h, neg_zero],
    cubic_points h⟩, cubic_thirteen.2⟩

end Arche.Lessons.Next.N5Remainders.CurvePoints
