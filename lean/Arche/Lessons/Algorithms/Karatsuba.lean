import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace Arche.Lessons.Algorithms.Karatsuba

open Polynomial

/-! ### The model: a result together with the numbers of operations -/

/-- A result together with the number of multiplications and the number of additions and
subtractions that were made to find it. -/
structure Counted (α : Type*) where
  val : α
  mults : ℕ
  adds : ℕ

/-- One step after the other: the numbers of operations are added. -/
instance : Monad Counted where
  pure a := ⟨a, 0, 0⟩
  bind x f := ⟨(f x.val).val, x.mults + (f x.val).mults, x.adds + (f x.val).adds⟩

section Laws
variable {α β : Type} (a : α) (x : Counted α) (f : α → Counted β)
@[simp] lemma pure_val : (pure a : Counted α).val = a := rfl
@[simp] lemma pure_mults : (pure a : Counted α).mults = 0 := rfl
@[simp] lemma pure_adds : (pure a : Counted α).adds = 0 := rfl
@[simp] lemma bind_val : (x >>= f).val = (f x.val).val := rfl
@[simp] lemma bind_mults : (x >>= f).mults = x.mults + (f x.val).mults := rfl
@[simp] lemma bind_adds : (x >>= f).adds = x.adds + (f x.val).adds := rfl
end Laws

variable {R : Type} [CommRing R]

/-- The three operations that cost something. -/
def mulOp (a b : R) : Counted R := ⟨a * b, 1, 0⟩
def addOp (a b : R) : Counted R := ⟨a + b, 0, 1⟩
def subOp (a b : R) : Counted R := ⟨a - b, 0, 1⟩

/-- Apply one operation to two lists of coefficients, place by place. -/
def zipOp (op : R → R → Counted R) : List R → List R → Counted (List R)
  | a :: l, b :: m => do
    let c ← op a b
    let r ← zipOp op l m
    pure (c :: r)
  | _, _ => pure []

/-- The end of a round, for halves of length `h`: from the products `P, T, Q` find the
middle term `M = Q - P - T` and add it to `P + X^(2h) T` at the powers
`X^h, …, X^(3h-2)`; the coefficient of `X^(2h-1)` is only copied. -/
def combine (h : ℕ) (P T Q : List R) : Counted (List R) := do
  let U ← zipOp subOp Q P
  let M ← zipOp subOp U T
  let L ← zipOp addOp (P.drop h) (M.take (h - 1))
  let H ← zipOp addOp (T.take (h - 1)) (M.drop h)
  pure (P.take h ++ (L ++ ((M.drop (h - 1)).take 1 ++ (H ++ T.drop (h - 1)))))

/-- The method for `2^k` coefficients, lowest coefficient first. With `h = 2^(k-1)`:
three products `P, T, Q` of halves, where `Q` is the product of the two sums. -/
def karatsuba : ℕ → List R → List R → Counted (List R)
  | 0, a :: _, b :: _ => do
    let c ← mulOp a b
    pure [c]
  | 0, _, _ => pure []
  | k + 1, f, g => do
    let h := 2 ^ k
    let P ← karatsuba k (f.take h) (g.take h)
    let T ← karatsuba k (f.drop h) (g.drop h)
    let s ← zipOp addOp (f.take h) (f.drop h)
    let t ← zipOp addOp (g.take h) (g.drop h)
    let Q ← karatsuba k s t
    combine h P T Q

/-! ### Lists of coefficients and polynomials -/

/-- The polynomial with the given coefficients, lowest first. -/
noncomputable def poly : List R → R[X]
  | [] => 0
  | a :: l => C a + X * poly l

lemma poly_append (l m : List R) : poly (l ++ m) = poly l + X ^ l.length * poly m := by
  induction l with
  | nil => simp [poly]
  | cons a l ih => simp only [List.cons_append, poly, ih, List.length_cons]; ring

lemma poly_split (l : List R) (h : ℕ) (hl : h ≤ l.length) :
    poly l = poly (l.take h) + X ^ h * poly (l.drop h) := by
  conv_lhs => rw [← List.take_append_drop h l, poly_append, List.length_take_of_le hl]

lemma zip_add (l m : List R) (h : l.length = m.length) :
    poly (zipOp addOp l m).val = poly l + poly m ∧
    (zipOp addOp l m).val.length = l.length ∧
    (zipOp addOp l m).mults = 0 ∧ (zipOp addOp l m).adds = l.length := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [zipOp, poly]
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      obtain ⟨h1, h2, h3, h4⟩ := ih m (by simpa using h)
      refine ⟨?_, by simp [zipOp, h2], by simp [zipOp, addOp, h3],
        by simp [zipOp, addOp, h4, add_comm]⟩
      simp only [zipOp, bind_val, pure_val, poly, h1, addOp, map_add]; ring

lemma zip_sub (l m : List R) (h : l.length = m.length) :
    poly (zipOp subOp l m).val = poly l - poly m ∧
    (zipOp subOp l m).val.length = l.length ∧
    (zipOp subOp l m).mults = 0 ∧ (zipOp subOp l m).adds = l.length := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [zipOp, poly]
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      obtain ⟨h1, h2, h3, h4⟩ := ih m (by simpa using h)
      refine ⟨?_, by simp [zipOp, h2], by simp [zipOp, subOp, h3],
        by simp [zipOp, subOp, h4, add_comm]⟩
      simp only [zipOp, bind_val, pure_val, poly, h1, subOp, map_sub]; ring

/-! ### The proof -/

/-- Step 1: the product from three products of halves. -/
lemma three_products (f₀ f₁ g₀ g₁ : R[X]) (h : ℕ) :
    (f₀ + X ^ h * f₁) * (g₀ + X ^ h * g₁) =
      f₀ * g₀ + X ^ h * ((f₀ + f₁) * (g₀ + g₁) - f₀ * g₀ - f₁ * g₁) +
        X ^ (2 * h) * (f₁ * g₁) := by
  ring

/-- Putting `P + X^h M + X^(2h) T` together from the pieces, for `h = j + 1`. -/
lemma assemble (P M T L H : List R) (j : ℕ) (hP : P.length = 2 * j + 1)
    (hM : M.length = 2 * j + 1) (hT : T.length = 2 * j + 1)
    (hL : poly L = poly (P.drop (j + 1)) + poly (M.take j)) (lL : L.length = j)
    (hH : poly H = poly (T.take j) + poly (M.drop (j + 1))) (lH : H.length = j) :
    poly (P.take (j + 1) ++ (L ++ ((M.drop j).take 1 ++ (H ++ T.drop j)))) =
      poly P + X ^ (j + 1) * poly M + X ^ (2 * (j + 1)) * poly T := by
  have l1 : (P.take (j + 1)).length = j + 1 := by simp; omega
  have l2 : ((M.drop j).take 1).length = 1 := by simp; omega
  rw [poly_append, poly_append, poly_append, poly_append, l1, l2, lL, lH, hL, hH,
    poly_split P (j + 1) (by omega), poly_split T j (by omega), poly_split M j (by omega),
    poly_split (M.drop j) 1 (by simp; omega), List.drop_drop]
  ring

/-- Step 2, the end of a round: `Q - P - T` costs `2(2h-1)` subtractions, and adding it
costs `2h - 2` additions, here with `h = j + 1`. -/
lemma combine_spec (P T Q : List R) (j : ℕ) (hP : P.length = 2 * j + 1)
    (hT : T.length = 2 * j + 1) (hQ : Q.length = 2 * j + 1) :
    poly (combine (j + 1) P T Q).val = poly P + X ^ (j + 1) * (poly Q - poly P - poly T) +
      X ^ (2 * (j + 1)) * poly T ∧
    (combine (j + 1) P T Q).val.length = 4 * j + 3 ∧
    (combine (j + 1) P T Q).mults = 0 ∧
    (combine (j + 1) P T Q).adds = 2 * (2 * j + 1) + 2 * j := by
  simp only [combine, bind_val, bind_mults, bind_adds, pure_val, pure_mults, pure_adds,
    Nat.add_sub_cancel]
  obtain ⟨u1, u2, u3, u4⟩ := zip_sub Q P (by omega)
  generalize zipOp subOp Q P = U at *
  obtain ⟨m1, m2, m3, m4⟩ := zip_sub U.val T (by omega)
  generalize zipOp subOp U.val T = M at *
  obtain ⟨a1, a2, a3, a4⟩ := zip_add (P.drop (j + 1)) (M.val.take j)
    (by rw [List.length_drop, List.length_take]; omega)
  obtain ⟨b1, b2, b3, b4⟩ := zip_add (T.take j) (M.val.drop (j + 1))
    (by rw [List.length_drop, List.length_take]; omega)
  generalize zipOp addOp (P.drop (j + 1)) (M.val.take j) = L at *
  generalize zipOp addOp (T.take j) (M.val.drop (j + 1)) = H at *
  rw [List.length_drop] at a2 a4
  rw [List.length_take] at b2 b4
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [assemble P M.val T L.val H.val j hP (by omega) hT a1 (by omega) b1 (by omega), m1, u1]
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

/-- Steps 1 to 3 for one length `2^k`: the result has `2·2^k - 1` coefficients, it is the
product, there are `3^k` multiplications, and `6·3^k - 8·2^k + 2` additions and
subtractions. The last number comes from the recursion `α ↦ 3α + 8h - 4` of step 2. -/
lemma karatsuba_spec (k : ℕ) (f g : List R) (hf : f.length = 2 ^ k) (hg : g.length = 2 ^ k) :
    poly (karatsuba k f g).val = poly f * poly g ∧
    (karatsuba k f g).val.length + 1 = 2 * 2 ^ k ∧
    (karatsuba k f g).mults = 3 ^ k ∧
    (karatsuba k f g).adds + 8 * 2 ^ k = 6 * 3 ^ k + 2 := by
  induction k generalizing f g with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hf
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hg
    simp [karatsuba, mulOp, poly]
  | succ k ih =>
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ k = j + 1 := ⟨2 ^ k - 1, by have := Nat.two_pow_pos k; omega⟩
    have lf0 : (f.take (2 ^ k)).length = 2 ^ k := by simp [hf, pow_succ]
    have lg0 : (g.take (2 ^ k)).length = 2 ^ k := by simp [hg, pow_succ]
    have lf1 : (f.drop (2 ^ k)).length = 2 ^ k := by simp [hf, pow_succ]; omega
    have lg1 : (g.drop (2 ^ k)).length = 2 ^ k := by simp [hg, pow_succ]; omega
    have ef := poly_split f (2 ^ k) (by omega)
    have eg := poly_split g (2 ^ k) (by omega)
    -- the three products and the two sums
    obtain ⟨p1, p2, p3, p4⟩ := ih _ _ lf0 lg0
    obtain ⟨t1, t2, t3, t4⟩ := ih _ _ lf1 lg1
    obtain ⟨s1, s2, s3, s4⟩ := zip_add _ _ (lf0.trans lf1.symm)
    obtain ⟨r1, r2, r3, r4⟩ := zip_add _ _ (lg0.trans lg1.symm)
    obtain ⟨q1, q2, q3, q4⟩ := ih _ _ (s2.trans lf0) (r2.trans lg0)
    rw [lf0] at s4
    rw [lg0] at r4
    simp only [karatsuba, bind_val, bind_mults, bind_adds]
    generalize zipOp addOp (f.take (2 ^ k)) (f.drop (2 ^ k)) = s at *
    generalize zipOp addOp (g.take (2 ^ k)) (g.drop (2 ^ k)) = r at *
    generalize karatsuba k (f.take (2 ^ k)) (g.take (2 ^ k)) = P at *
    generalize karatsuba k (f.drop (2 ^ k)) (g.drop (2 ^ k)) = T at *
    generalize karatsuba k s.val r.val = Q at *
    obtain ⟨c1, c2, c3, c4⟩ := combine_spec P.val T.val Q.val j (by omega) (by omega) (by omega)
    rw [← hj] at c1 c2 c3 c4
    generalize combine (2 ^ k) P.val T.val Q.val = W at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c1, ef, eg, three_products, q1, s1, r1, p1, t1]
    · rw [c2, pow_succ]; omega
    · rw [p3, t3, s3, r3, q3, c3]; ring
    · rw [pow_succ 2, pow_succ 3]
      omega

/-- The `n` coefficients of a polynomial of degree less than `n`, lowest first. -/
def coeffs (n : ℕ) (p : R[X]) : List R := (List.range n).map p.coeff

lemma coeff_poly (l : List R) (i : ℕ) : (poly l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [poly]
  | cons a l ih => cases i <;> simp [poly, coeff_C, ih]

lemma poly_coeffs {n : ℕ} {p : R[X]} (hp : p.degree < n) : poly (coeffs n p) = p := by
  ext i
  rw [coeff_poly, coeffs]
  by_cases hi : i < n
  · simp [List.getD, hi]
  · rw [coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.1 hi))]
    simp [List.getD, hi]

lemma eq_coeffs (l : List R) : l = coeffs l.length (poly l) := by
  refine List.ext_getElem (by simp [coeffs]) fun i h _ => ?_
  simp [coeffs, coeff_poly, List.getD, h]

/-- The method for every `n`: add coefficients `0` until there are `2^k ≥ n` of them, with
the smallest such `k`, and read off the first `2n - 1` coefficients of the product. -/
def multiply (n : ℕ) (f g : List R) : Counted (List R) := do
  let k := Nat.clog 2 n
  let r ← karatsuba k (f ++ List.replicate (2 ^ k - n) 0) (g ++ List.replicate (2 ^ k - n) 0)
  pure (r.take (2 * n - 1))

lemma poly_zeros (m : ℕ) : poly (List.replicate m (0 : R)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, poly, ih]

/-- `n ≤ 2^k < 2n` for the chosen `k`. -/
lemma choice {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ Nat.clog 2 n ∧ 2 ^ Nat.clog 2 n < 2 * n := by
  refine ⟨Nat.le_pow_clog (by norm_num) n, ?_⟩
  obtain rfl | h := hn.eq_or_lt
  · simp
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have h2 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 n = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
    rw [hj] at h1 ⊢
    rw [pow_succ]
    simp at h1
    omega

/-- `3^k = (2^k)^(log₂ 3)`. -/
lemma three_pow (k : ℕ) : (3 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ Real.logb 2 3 := by
  rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul
    (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]

lemma lt_of_powers {a b x : ℝ} (n m : ℕ) (hb : 0 < b) (h : a ^ n < b ^ m)
    (e : x * n = m) : a < b ^ x := by
  rw [← Real.rpow_natCast b m, ← e, Real.rpow_mul_natCast hb.le] at h
  exact lt_of_pow_lt_pow_left₀ n (by positivity) h

/-- `log₂ 3 < 1.59`, because `3^100 < 2^159`. -/
lemma log_bound : Real.logb 2 3 < 1.59 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  apply lt_of_powers 100 159 (by norm_num) ?_ (by norm_num)
  norm_num

/-- Step 4: `3^k ≤ 3 n^(log₂ 3)`. -/
lemma pow_bound {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) ^ Nat.clog 2 n < 3 * (n : ℝ) ^ Real.logb 2 3 := by
  have hlog : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  calc (3 : ℝ) ^ Nat.clog 2 n = ((2 : ℝ) ^ Nat.clog 2 n) ^ Real.logb 2 3 := three_pow _
    _ < (2 * (n : ℝ)) ^ Real.logb 2 3 :=
      Real.rpow_lt_rpow (by positivity) (by exact_mod_cast (choice hn).2) hlog
    _ = 3 * (n : ℝ) ^ Real.logb 2 3 := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

lemma coeffs_take (m n : ℕ) (p : R[X]) (h : m ≤ n) : (coeffs n p).take m = coeffs m p := by
  rw [coeffs, coeffs, ← List.map_take, List.take_range, min_eq_left h]

/-- comb.algorithms.karatsuba.proof. (a) For `n = 2^k` the method finds the `2n - 1`
coefficients of `f g` with exactly `3^k` multiplications and `6·3^k - 8·2^k + 2` additions
and subtractions. (b) For every `n ≥ 1` the method with added zeros finds them with at most
`21 n^(log₂ 3)` operations, and `log₂ 3 < 1.59`. -/
theorem karatsuba_count :
    (∀ (k : ℕ) (f g : R[X]), f.degree < (2 ^ k : ℕ) → g.degree < (2 ^ k : ℕ) →
      let run := karatsuba k (coeffs (2 ^ k) f) (coeffs (2 ^ k) g)
      run.val = coeffs (2 * 2 ^ k - 1) (f * g) ∧ run.mults = 3 ^ k ∧
        (run.adds : ℤ) = 6 * 3 ^ k - 8 * 2 ^ k + 2) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ f g : R[X], f.degree < n → g.degree < n →
      let run := multiply n (coeffs n f) (coeffs n g)
      run.val = coeffs (2 * n - 1) (f * g) ∧
        ((run.mults + run.adds : ℕ) : ℝ) ≤ 21 * (n : ℝ) ^ Real.logb 2 3) ∧
    Real.logb 2 3 < 1.59 := by
  refine ⟨fun k f g hf hg => ?_, fun n hn f g hf hg => ?_, log_bound⟩
  · obtain ⟨h1, h2, h3, h4⟩ := karatsuba_spec k (coeffs (2 ^ k) f) (coeffs (2 ^ k) g)
      (by simp [coeffs]) (by simp [coeffs])
    refine ⟨?_, h3, by zify at h4; linarith⟩
    rw [poly_coeffs hf, poly_coeffs hg] at h1
    rw [eq_coeffs (karatsuba k (coeffs (2 ^ k) f) (coeffs (2 ^ k) g)).val, h1]
    congr 1
    omega
  · obtain ⟨c1, c2⟩ := choice hn
    have e := pow_bound hn
    have pad (p : R[X]) (hp : p.degree < n) :
        poly (coeffs n p ++ List.replicate (2 ^ Nat.clog 2 n - n) 0) = p := by
      rw [poly_append, poly_zeros, mul_zero, add_zero, poly_coeffs hp]
    obtain ⟨h1, h2, h3, h4⟩ := karatsuba_spec (Nat.clog 2 n)
      (coeffs n f ++ List.replicate (2 ^ Nat.clog 2 n - n) 0)
      (coeffs n g ++ List.replicate (2 ^ Nat.clog 2 n - n) 0)
      (by simp [coeffs]; omega) (by simp [coeffs]; omega)
    rw [pad f hf, pad g hg] at h1
    simp only [multiply, bind_val, bind_mults, bind_adds, pure_val, pure_mults, pure_adds]
    generalize karatsuba (Nat.clog 2 n)
      (coeffs n f ++ List.replicate (2 ^ Nat.clog 2 n - n) 0)
      (coeffs n g ++ List.replicate (2 ^ Nat.clog 2 n - n) 0) = K at *
    constructor
    · rw [eq_coeffs K.val, h1, coeffs_take _ _ _ (by omega)]
    · have h7 : K.mults + 0 + (K.adds + 0) ≤ 7 * 3 ^ Nat.clog 2 n := by
        have := Nat.two_pow_pos (Nat.clog 2 n)
        omega
      calc ((K.mults + 0 + (K.adds + 0) : ℕ) : ℝ) ≤ 7 * 3 ^ Nat.clog 2 n := by
            exact_mod_cast h7
        _ ≤ 21 * (n : ℝ) ^ Real.logb 2 3 := by linarith

end Arche.Lessons.Algorithms.Karatsuba
