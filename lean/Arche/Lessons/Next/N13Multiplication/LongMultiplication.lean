import Arche.Lessons.Next.N13Multiplication.School

/-! Multiplication of whole numbers with three products of halves, with its steps counted, and the
certificate of comb.algorithms.long-multiplication. -/

namespace Arche.Lessons.Next.N13Multiplication.LongMultiplication

open Arche.Lessons.Algorithms.Karatsuba (Counted choice pow_bound log_bound
  pure_val pure_mults pure_adds bind_val bind_mults bind_adds)

open Digits School

variable {B : ℕ} [B.AtLeastTwo]

/-! ### Steps 2 and 3: one round with differences of halves -/

/-- The absolute difference of two numbers: compare them, then subtract the smaller one from
the larger one. The result of the comparison is kept. -/
def absDiff (x y : List (Fin B)) : Counted (Ordering × List (Fin B)) := do
  let s ← cmpNum x y
  let r ← if s = .lt then subNum false y x else subNum false x y
  pure (s, r.1)

/-- Both differences are `≥ 0`, or both are `≤ 0`. -/
def sameSign (s t : Ordering) : Bool := (s != .lt && t != .lt) || (s != .gt && t != .gt)

/-- Subtract, or add. -/
def subOrAdd (same : Bool) (l m : List (Fin B)) : Counted (List (Fin B) × Bool) :=
  if same then subNum false l m else addNum false l m

/-- The end of a round: from `P`, `T`, `D` with `2h` digits find `P + T`, then
`M = P + T - D` or `M = P + T + D`, and add `M` to `P + T B^(2h)` from the place `h` on. -/
def finish (h : ℕ) (same : Bool) (P T D : List (Fin B)) : Counted (List (Fin B)) := do
  let s ← addNum false P T
  let S := s.1 ++ [carryDigit s.2]
  let M ← subOrAdd same S (D ++ [0])
  let r ← addNum false ((P ++ T).drop h) (M.1 ++ List.replicate (h - 1) 0)
  pure ((P ++ T).take h ++ r.1)

/-- The method for `2^k` digits. -/
def fast : ℕ → List (Fin B) → List (Fin B) → Counted (List (Fin B))
  | 0, x :: _, y :: _ => do
    let p ← mulDigit x y
    pure [p.1, p.2]
  | 0, _, _ => pure []
  | k + 1, a, b => do
    let h := 2 ^ k
    let P ← fast k (a.take h) (b.take h)
    let T ← fast k (a.drop h) (b.drop h)
    let u ← absDiff (a.drop h) (a.take h)
    let v ← absDiff (b.drop h) (b.take h)
    let D ← fast k u.2 v.2
    finish h (sameSign u.1 v.1) P T D

omit [B.AtLeastTwo] in
/-- A difference costs at most `2h` steps, and `|x - y|` has again `h` digits. -/
lemma absDiff_spec (x y : List (Fin B)) (h : x.length = y.length) :
    (absDiff x y).val.1 = compare (num x) (num y) ∧
    (num (absDiff x y).val.2 : ℤ) = |(num x : ℤ) - num y| ∧
    (absDiff x y).val.2.length = x.length ∧
    (absDiff x y).mults = 0 ∧ (absDiff x y).adds ≤ 2 * x.length := by
  obtain ⟨c1, c2, c3⟩ := cmpNum_spec x y h
  simp only [absDiff, bind_val, bind_mults, bind_adds]
  generalize cmpNum x y = s at *
  by_cases hs : s.val = .lt
  · have hlt : num x < num y := compare_lt_iff_lt.1 (c1 ▸ hs)
    obtain ⟨r1, r2, r3, r4⟩ := subNum_spec false y x h.symm
    simp only [hs, ite_true, bind_val, bind_mults, bind_adds, pure_val, pure_mults, pure_adds]
    generalize subNum false y x = r at *
    have hr : num x + num r.val.1 = num y := by
      have h1 := num_lt' r2
      have : num y + B ^ y.length * r.val.2.toNat = num r.val.1 + num x := by simpa using r1
      cases hc : r.val.2 <;> simp [hc] at this <;> omega
    refine ⟨by rw [← c1, hs], ?_, by omega, by omega, by omega⟩
    rw [abs_of_nonpos (by omega)]; omega
  · have hge : num y ≤ num x := not_lt.1 fun e => hs (c1.trans (compare_lt_iff_lt.2 e))
    obtain ⟨r1, r2, r3, r4⟩ := subNum_spec false x y h
    simp only [hs, ite_false, bind_val, bind_mults, bind_adds, pure_val, pure_mults, pure_adds]
    generalize subNum false x y = r at *
    have hr : num y + num r.val.1 = num x := by
      have h1 := num_lt' r2
      have : num x + B ^ x.length * r.val.2.toNat = num r.val.1 + num y := by simpa using r1
      cases hc : r.val.2 <;> simp [hc] at this <;> omega
    refine ⟨c1, ?_, by omega, by omega, by omega⟩
    rw [abs_of_nonneg (by omega)]; omega

/-- Step 2: the product from three products of halves. -/
lemma three_products (a₀ a₁ b₀ b₁ q : ℕ) :
    (a₀ + q * a₁) * (b₀ + q * b₁) =
      a₀ * b₀ + q * (a₀ * b₁ + a₁ * b₀) + q * q * (a₁ * b₁) := by ring

/-- Step 2: `M = P + T - D` if the differences have the same sign, else `M = P + T + D`. -/
lemma middle (a₀ a₁ b₀ b₁ : ℕ) (D : ℤ) (hD : D = |(a₁ : ℤ) - a₀| * |(b₁ : ℤ) - b₀|) :
    ((a₀ * b₁ + a₁ * b₀ : ℕ) : ℤ) =
      if sameSign (compare a₁ a₀) (compare b₁ b₀) then ((a₀ * b₀ + a₁ * b₁ : ℕ) : ℤ) - D
      else ((a₀ * b₀ + a₁ * b₁ : ℕ) : ℤ) + D := by
  have key : ((a₁ : ℤ) - a₀) * (b₁ - b₀) =
      ((a₀ * b₀ + a₁ * b₁ : ℕ) : ℤ) - ((a₀ * b₁ + a₁ * b₀ : ℕ) : ℤ) := by push_cast; ring
  rw [← abs_mul] at hD
  split_ifs with hs
  · have h0 : 0 ≤ ((a₁ : ℤ) - a₀) * (b₁ - b₀) := by
      simp only [sameSign, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
        compare_lt_iff_lt, compare_gt_iff_gt, not_lt] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [abs_of_nonneg h0] at hD
    linarith
  · have h0 : ((a₁ : ℤ) - a₀) * (b₁ - b₀) ≤ 0 := by
      simp only [sameSign, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
        compare_lt_iff_lt, compare_gt_iff_gt, not_lt, not_or, not_and, not_le] at hs
      rcases le_total a₀ a₁ with h1 | h1
      · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by have := hs.1 h1; omega)
      · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by have := hs.2 h1; omega)
    rw [abs_of_nonpos h0] at hD
    linarith

/-- Step 3, the end of a round: `2h + (2h + 1) + 3h` steps. -/
lemma finish_spec (h m : ℕ) (hh : 1 ≤ h) (same : Bool) (P T D : List (Fin B))
    (hP : P.length = 2 * h) (hT : T.length = 2 * h) (hD : D.length = 2 * h)
    (hm : (m : ℤ) = if same then ((num P + num T : ℕ) : ℤ) - num D
      else ((num P + num T : ℕ) : ℤ) + num D)
    (hm2 : m < 2 * B ^ (2 * h))
    (hr : num P + B ^ h * m + B ^ h * B ^ h * num T < B ^ (4 * h)) :
    num (finish h same P T D).val = num P + B ^ h * m + B ^ h * B ^ h * num T ∧
    (finish h same P T D).val.length = 4 * h ∧
    (finish h same P T D).mults = 0 ∧
    (finish h same P T D).adds = 2 * h + (2 * h + 1) + 3 * h := by
  have hB := two_le (B := B)
  simp only [finish, bind_val, bind_mults, bind_adds, pure_val, pure_mults, pure_adds]
  -- the sum `P + T`; its first digit is the last carry
  obtain ⟨s1, s2, s3, s4⟩ := addNum_spec false P T (by omega)
  generalize addNum false P T = s at *
  rw [hP] at s1 s2 s4
  have hS : num (s.val.1 ++ [carryDigit s.val.2]) = num P + num T := by
    rw [num_append, s2]; simpa [num, carryDigit] using s1
  have lS : (s.val.1 ++ [carryDigit (B := B) s.val.2]).length = 2 * h + 1 := by simp [s2]
  generalize s.val.1 ++ [carryDigit s.val.2] = S at *
  have hD0 : num (D ++ [(0 : Fin B)]) = num D := by simp [num_append, num]
  have lD : (D ++ [(0 : Fin B)]).length = 2 * h + 1 := by simp [hD]
  have hm3 : m < B ^ (2 * h + 1) := by
    have : B ^ (2 * h) * 2 ≤ B ^ (2 * h) * B := Nat.mul_le_mul_left _ hB
    rw [pow_succ]; omega
  -- subtract or add `D`; nothing is carried further
  obtain ⟨M, hMdef, M1, M2, M3, M4⟩ : ∃ M : Counted (List (Fin B) × Bool),
      subOrAdd same S (D ++ [0]) = M ∧
      num M.val.1 = m ∧ M.val.1.length = 2 * h + 1 ∧ M.mults = 0 ∧ M.adds = 2 * h + 1 := by
    refine ⟨_, rfl, ?_⟩
    unfold subOrAdd
    cases same
    · obtain ⟨r1, r2, r3, r4⟩ := addNum_spec false S (D ++ [0]) (by omega)
      rw [lS] at r1 r2 r4
      simp only [Bool.false_eq_true, ite_false] at hm ⊢
      refine ⟨no_carry (r1.trans ?_) hm3, r2, r3, r4⟩
      rw [hS, hD0, Bool.toNat_false]; omega
    · obtain ⟨r1, r2, r3, r4⟩ := subNum_spec false S (D ++ [0]) (by omega)
      rw [lS] at r1 r2 r4
      simp only [ite_true] at hm ⊢
      refine ⟨?_, r2, r3, r4⟩
      have h1 := num_lt' r2
      rw [hS, hD0, Bool.toNat_false] at r1
      generalize subNum false S (D ++ [0]) = r at *
      cases hc : r.val.2 <;> simp [hc] at r1 <;> omega
  rw [hMdef]
  -- add `M` from the place `h` on; nothing is carried further
  have lW : ((P ++ T).drop h).length = 3 * h := by simp [hP, hT]; omega
  have lW0 : ((P ++ T).take h).length = h := by simp [hP]; omega
  obtain ⟨r1, r2, r3, r4⟩ := addNum_spec false ((P ++ T).drop h)
    (M.val.1 ++ List.replicate (h - 1) 0) (by rw [lW]; simp [M2]; omega)
  generalize addNum false ((P ++ T).drop h) (M.val.1 ++ List.replicate (h - 1) 0) = r at *
  rw [lW] at r1 r2 r4
  refine ⟨?_, by rw [List.length_append, lW0, r2]; ring, by omega, by omega⟩
  apply no_carry (c := r.val.2) ?_ hr
  have hW := num_split (P ++ T) h (by simp [hP]; omega)
  rw [num_append, hP] at hW
  rw [num_append, num_zeros, M1, Bool.toNat_false] at r1
  rw [num_append, lW0, show 4 * h = h + 3 * h by ring, pow_add]
  rw [show 2 * h = h + h by ring, pow_add] at hW
  linear_combination B ^ h * r1 - hW

/-- Steps 2 to 4 for `2^k` digits: the value, `3^k` multiplications, and at most
`(23·3^k - 22·2^k - 1)/2` other steps, by `3 s_k + 11·2^k + 1 = s_(k+1)`. -/
lemma fast_spec (k : ℕ) (a b : List (Fin B)) (ha : a.length = 2 ^ k) (hb : b.length = 2 ^ k) :
    num (fast k a b).val = num a * num b ∧ (fast k a b).val.length = 2 * 2 ^ k ∧
    (fast k a b).mults = 3 ^ k ∧
    2 * (fast k a b).adds + 22 * 2 ^ k + 1 ≤ 23 * 3 ^ k := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hb
    refine ⟨?_, by simp [fast], by simp [fast, mulDigit], by simp [fast, mulDigit]⟩
    simpa [fast, num] using mulDigit_val x y
  | succ k ih =>
    have hh : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have la0 : (a.take (2 ^ k)).length = 2 ^ k := by simp [ha, pow_succ]
    have lb0 : (b.take (2 ^ k)).length = 2 ^ k := by simp [hb, pow_succ]
    have la1 : (a.drop (2 ^ k)).length = 2 ^ k := by simp [ha, pow_succ]; omega
    have lb1 : (b.drop (2 ^ k)).length = 2 ^ k := by simp [hb, pow_succ]; omega
    have ea := num_split a (2 ^ k) (by omega)
    have eb := num_split b (2 ^ k) (by omega)
    have hab : num a * num b < B ^ (4 * 2 ^ k) := by
      rw [show 4 * 2 ^ k = 2 ^ (k + 1) + 2 ^ (k + 1) by ring, pow_add]
      exact Nat.mul_lt_mul'' (num_lt' ha) (num_lt' hb)
    have b01 := Nat.mul_lt_mul'' (num_lt' la0) (num_lt' lb1)
    have b10 := Nat.mul_lt_mul'' (num_lt' la1) (num_lt' lb0)
    rw [← pow_add, ← two_mul] at b01 b10
    -- the three products and the two differences
    obtain ⟨p1, p2, p3, p4⟩ := ih _ _ la0 lb0
    obtain ⟨t1, t2, t3, t4⟩ := ih _ _ la1 lb1
    obtain ⟨u1, u2, u3, u4, u5⟩ := absDiff_spec _ _ (la1.trans la0.symm)
    obtain ⟨v1, v2, v3, v4, v5⟩ := absDiff_spec _ _ (lb1.trans lb0.symm)
    obtain ⟨d1, d2, d3, d4⟩ := ih _ _ (u3.trans la1) (v3.trans lb1)
    rw [la1] at u5
    rw [lb1] at v5
    simp only [fast, bind_val, bind_mults, bind_adds]
    generalize absDiff (a.drop (2 ^ k)) (a.take (2 ^ k)) = u at *
    generalize absDiff (b.drop (2 ^ k)) (b.take (2 ^ k)) = v at *
    generalize fast k (a.take (2 ^ k)) (b.take (2 ^ k)) = P at *
    generalize fast k (a.drop (2 ^ k)) (b.drop (2 ^ k)) = T at *
    generalize fast k u.val.2 v.val.2 = D at *
    generalize num (a.take (2 ^ k)) = a₀ at *
    generalize num (a.drop (2 ^ k)) = a₁ at *
    generalize num (b.take (2 ^ k)) = b₀ at *
    generalize num (b.drop (2 ^ k)) = b₁ at *
    have hm := middle a₀ a₁ b₀ b₁ (num D.val) (by rw [d1]; push_cast; rw [u2, v2])
    have e := three_products a₀ a₁ b₀ b₁ (B ^ 2 ^ k)
    rw [← ea, ← eb, ← p1, ← t1] at e
    rw [← u1, ← v1, ← p1, ← t1] at hm
    obtain ⟨f1, f2, f3, f4⟩ := finish_spec (2 ^ k) (a₀ * b₁ + a₁ * b₀) hh
      (sameSign u.val.1 v.val.1) P.val T.val D.val p2 t2 d2 hm (by omega) (e ▸ hab)
    generalize finish (2 ^ k) (sameSign u.val.1 v.val.1) P.val T.val D.val = W at *
    refine ⟨f1.trans e.symm, by rw [f2]; ring, by rw [p3, t3, u4, v4, d3, f3]; ring, ?_⟩
    rw [pow_succ 2, pow_succ 3]
    omega

/-- The method for every `n`: fill up with zeros to `2^k ≥ n` digits with the smallest such
`k`, and copy the `2n` lowest digits of the product; the others are zeros. -/
def multiply (n : ℕ) (a b : List (Fin B)) : Counted (List (Fin B)) := do
  let k := Nat.clog 2 n
  let r ← fast k (a ++ List.replicate (2 ^ k - n) 0) (b ++ List.replicate (2 ^ k - n) 0)
  pure (r.take (2 * n))

/-- comb.algorithms.long-multiplication, comb.algorithms.long-multiplication.proof.
Let `B ≥ 2` and let `a`, `b` have at most `n ≥ 1` digits. (a) The method from school finds the
digits of `a b` with `n^2` multiplications of digits and at most `3n^2 - 1` steps in all.
(b) For `n = 2^k` the method with differences of halves finds them with `3^k` multiplications
and at most `(23·3^k - 22·2^k - 1)/2` other steps. (c) For every `n ≥ 1` fewer than
`38 n^(log₂ 3)` steps are enough, and `log₂ 3 < 1.59`. -/
theorem long_multiplication (B : ℕ) [B.AtLeastTwo] :
    (∀ n a b : ℕ, 1 ≤ n → a < B ^ n → b < B ^ n →
      let run := school (digits B n a) (digits B n b)
      run.val = digits B (2 * n) (a * b) ∧ run.mults = n ^ 2 ∧
        run.mults + run.adds ≤ 3 * n ^ 2 - 1) ∧
    (∀ k a b : ℕ, a < B ^ 2 ^ k → b < B ^ 2 ^ k →
      let run := fast k (digits B (2 ^ k) a) (digits B (2 ^ k) b)
      run.val = digits B (2 * 2 ^ k) (a * b) ∧ run.mults = 3 ^ k ∧
        (run.adds : ℚ) ≤ (23 * 3 ^ k - 22 * 2 ^ k - 1) / 2) ∧
    (∀ n a b : ℕ, 1 ≤ n → a < B ^ n → b < B ^ n →
      let run := multiply n (digits B n a) (digits B n b)
      run.val = digits B (2 * n) (a * b) ∧
        ((run.mults + run.adds : ℕ) : ℝ) < 38 * (n : ℝ) ^ Real.logb 2 3) ∧
    Real.logb 2 3 < 1.59 := by
  refine ⟨fun n a b hn ha hb => ?_, fun k a b ha hb => ?_, fun n a b hn ha hb => ?_, log_bound⟩
  · obtain ⟨h1, h2, h3, h4⟩ := school_spec n hn _ _ (length_digits (B := B) n a)
      (length_digits (B := B) n b)
    rw [num_digits ha, num_digits hb] at h1
    refine ⟨by rw [← h1, ← h2]; exact eq_digits _, h3, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine h4.le.trans (Nat.le_sub_one_of_lt ?_)
    rw [Nat.add_sub_cancel]; nlinarith
  · obtain ⟨h1, h2, h3, h4⟩ := fast_spec k _ _ (length_digits (B := B) _ a)
      (length_digits (B := B) _ b)
    rw [num_digits ha, num_digits hb] at h1
    refine ⟨by rw [← h1, ← h2]; exact eq_digits _, h3, ?_⟩
    have h5 : (2 * (fast k (digits B (2 ^ k) a) (digits B (2 ^ k) b)).adds + 22 * 2 ^ k + 1 : ℚ)
      ≤ 23 * 3 ^ k := by exact_mod_cast h4
    linarith
  · -- Step 5: `n ≤ 2^k < 2n`, and `3^k < 3 n^(log₂ 3)`
    obtain ⟨c1, -⟩ := choice hn
    have e := pow_bound hn
    have pad (x : ℕ) (hx : x < B ^ n) :
        num (digits B n x ++ List.replicate (2 ^ Nat.clog 2 n - n) 0) = x := by
      rw [num_append, num_zeros, mul_zero, add_zero, num_digits hx]
    obtain ⟨h1, h2, h3, h4⟩ := fast_spec (Nat.clog 2 n)
      (digits B n a ++ List.replicate (2 ^ Nat.clog 2 n - n) 0)
      (digits B n b ++ List.replicate (2 ^ Nat.clog 2 n - n) 0)
      (by simp [length_digits]; omega) (by simp [length_digits]; omega)
    rw [pad a ha, pad b hb] at h1
    simp only [multiply, bind_val, bind_mults, bind_adds, pure_val, pure_mults, pure_adds]
    generalize fast (Nat.clog 2 n) (digits B n a ++ List.replicate (2 ^ Nat.clog 2 n - n) 0)
      (digits B n b ++ List.replicate (2 ^ Nat.clog 2 n - n) 0) = K at *
    constructor
    · rw [eq_digits K.val, h1, h2, digits_take (by omega)]
    · have h7 : 2 * (K.mults + 0 + (K.adds + 0)) ≤ 25 * 3 ^ Nat.clog 2 n := by omega
      have h8 : (2 : ℝ) * ((K.mults + 0 + (K.adds + 0) : ℕ) : ℝ) ≤ 25 * 3 ^ Nat.clog 2 n := by
        exact_mod_cast h7
      have h9 : (0 : ℝ) < (n : ℝ) ^ Real.logb 2 3 := by positivity
      linarith

/-- The last remark: for `2^k` digits the bound in (b) for all steps is smaller than the bound
in (a) exactly for `k = 0` and for `k ≥ 5`; for 32 digits the bounds are 2685 and 3071. -/
theorem compare_bounds :
    (∀ k : ℕ, (3 ^ k + (23 * 3 ^ k - 22 * 2 ^ k - 1) / 2 : ℚ) < 3 * (2 ^ k) ^ 2 - 1 ↔
      k = 0 ∨ 5 ≤ k) ∧
    (3 ^ 5 + (23 * 3 ^ 5 - 22 * 2 ^ 5 - 1) / 2 : ℚ) = 2685 ∧ (3 * (2 ^ 5) ^ 2 - 1 : ℚ) = 3071 := by
  refine ⟨fun k => ?_, by norm_num, by norm_num⟩
  by_cases hk : 5 ≤ k
  · simp only [hk, or_true, iff_true]
    have h : (25 * 3 ^ k + 1 : ℚ) < 6 * (2 ^ k) ^ 2 := by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k _ ih => rw [pow_succ 3, pow_succ 2]; nlinarith [pow_pos (by norm_num : (0 : ℚ) < 3) k]
    linarith [pow_pos (by norm_num : (0 : ℚ) < 2) k]
  · have : k < 5 := by omega
    interval_cases k <;> norm_num

/-- The example `1234 · 5678 = 7006652` of the remarks, run with the method. -/
example : num (fast 2 (digits 10 4 1234) (digits 10 4 5678)).val = 7006652 := by decide +kernel

end Arche.Lessons.Next.N13Multiplication.LongMultiplication
