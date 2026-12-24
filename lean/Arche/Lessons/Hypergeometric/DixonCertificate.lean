import Arche.Lessons.Hypergeometric.SharedB

namespace Arche.Lessons.Hypergeometric.DixonCertificate
open Finset SharedB

/-- The term of the sum. -/
private def F (b c a : ℕ) (k : ℤ) : ℚ :=
  (-1)^k * B (a+b) (a+k) * B (b+c) (b+k) * B (c+a) (c+k)

/-- The second function. -/
private def G (b c a : ℕ) (k : ℤ) : ℚ :=
  -((-1)^k / 2) * (b+k) * B (a+b) (a+k) * B (b+c) (b+k) * B (c+a) (c+k-1)

/-- The common factor of Step 1. -/
private def H (b c a : ℕ) (k : ℤ) : ℚ :=
  (-1)^k * (a+b).factorial * (b+c).factorial * (c+a).factorial *
    (ifac (a+1+k) * ifac (a+1-k) * ifac (b+k) * ifac (b-k) * ifac (c+k) * ifac (c-k))

private lemma upA (a : ℕ) (k : ℤ) : ifac (a+k) = (a+1+k) * ifac (a+1+k) := by
  rw [ifac_succ, show (a:ℤ)+k+1 = a+1+k by ring]; push_cast; ring

private lemma downA (a : ℕ) (k : ℤ) : ifac (a-k) = (a+1-k) * ifac (a+1-k) := by
  rw [ifac_succ, show (a:ℤ)-k+1 = a+1-k by ring]; push_cast; ring

private lemma down (b : ℕ) (k : ℤ) : ifac (b-k-1) = (b-k) * ifac (b-k) := by
  rw [ifac_succ, show (b:ℤ)-k-1+1 = b-k by ring]; push_cast; ring

private lemma up (b : ℕ) (k : ℤ) : (b+k+1) * ifac (b+k+1) = ifac (b+k) := by
  rw [ifac_succ (b+k)]; push_cast; ring

/-- Step 1, the term for `a`. -/
private lemma termA (b c a : ℕ) (k : ℤ) : F b c a k = (a+1+k) * (a+1-k) * H b c a k := by
  rw [F, H, B_eq (a+b) (l := b-k) (by push_cast; ring), B_eq (b+c) (l := c-k) (by push_cast; ring),
    B_eq (c+a) (l := a-k) (by push_cast; ring), upA a k, downA a k]
  ring

/-- Step 1, the term for `a+1`. -/
private lemma termNext (b c a : ℕ) (k : ℤ) :
    F b c (a+1) k = (a+b+1) * (a+c+1) * H b c a k := by
  rw [F, H, B_eq (a+1+b) (l := b-k) (by push_cast; ring), B_eq (b+c) (l := c-k) (by push_cast; ring),
    B_eq (c+(a+1)) (l := a+1-k) (by push_cast; ring), show a+1+b = a+b+1 by ring,
    ← Nat.add_assoc c, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

/-- Step 1, the function `G` at the place `k`. -/
private lemma here (b c a : ℕ) (k : ℤ) :
    G b c a k = -(1/2) * (a+1+k) * (b+k) * (c+k) * H b c a k := by
  have e : ifac ((c:ℤ)+k-1) = (c+k) * ifac (c+k) := by
    rw [ifac_succ, sub_add_cancel]; push_cast; ring
  rw [G, H, B_eq (a+b) (l := b-k) (by push_cast; ring), B_eq (b+c) (l := c-k) (by push_cast; ring),
    B_eq (c+a) (l := a+1-k) (by push_cast; ring), upA a k, e]
  ring

/-- Step 1, the function `G` at the place `k+1`. -/
private lemma there (b c a : ℕ) (k : ℤ) :
    G b c a (k+1) = 1/2 * (a+1-k) * (b-k) * (c-k) * H b c a k := by
  rw [G, H, B_eq (a+b) (l := b-k-1) (by push_cast; ring),
    B_eq (b+c) (l := c-k-1) (by push_cast; ring),
    B_eq (c+a) (l := a-k) (by push_cast; ring), down b k, down c k, downA a k,
    show (a:ℤ)+(k+1) = a+1+k by ring, show (c:ℤ)+(k+1)-1 = c+k by ring,
    show (b:ℤ)+(k+1) = b+k+1 by ring, zpow_add_one₀ (by norm_num)]
  push_cast
  linear_combination ((-1)^k / 2 * (a+b).factorial * (b+c).factorial * (c+a).factorial *
    ifac (a+1+k) * (b-k) * ifac (b-k) * (c-k) * ifac (c-k) * ifac (c+k) *
    (a+1-k) * ifac (a+1-k) : ℚ) * up b k

/-- Step 2. The recurrence for the terms. -/
private lemma recurrence (b c a : ℕ) (k : ℤ) :
    (a+1) * F b c (a+1) k - (a+b+c+1) * F b c a k = G b c a (k+1) - G b c a k := by
  have poly (s b c k : ℚ) : s*(s+b)*(s+c) - (s+b+c)*(s^2-k^2) =
      1/2 * ((s-k)*(b-k)*(c-k) + (s+k)*(b+k)*(c+k)) := by ring
  rw [termNext, termA, there, here]
  linear_combination H b c a k * poly (a+1) b c k

/-- Step 3. For `a = 0` only `k = 0` remains. -/
private lemma start (b c : ℕ) : ∑ᶠ k : ℤ, F b c 0 k = (b+c).choose b := by
  rw [finsum_eq_single _ 0]
  · have := B_natCast b 0
    simp only [Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one] at this
    simp [F, this]
  · intro k hk
    rcases lt_or_gt_of_ne hk with h | h
    · simp [F, B_neg h]
    · rw [F, B_large (n := c+0) (by push_cast; omega), mul_zero]

private lemma supportF (b c a : ℕ) : (Function.support (F b c a)).Finite := by
  apply (Set.finite_Icc (-(a:ℤ)) b).subset
  intro k hk
  by_contra h
  apply hk
  have : (a:ℤ)+k < 0 ∨ (a+b:ℕ) < (a:ℤ)+k := by simp only [Set.mem_Icc] at h; omega
  rcases this with h | h
  · simp [F, B_neg h]
  · simp [F, B_large h]

private lemma supportG (b c a : ℕ) : (Function.support (G b c a)).Finite := by
  apply (Set.finite_Icc (-(a:ℤ)) b).subset
  intro k hk
  by_contra h
  apply hk
  have : (a:ℤ)+k < 0 ∨ (a+b:ℕ) < (a:ℤ)+k := by simp only [Set.mem_Icc] at h; omega
  rcases this with h | h
  · simp [G, B_neg h]
  · simp [G, B_large h]

/-- Step 4. Sum the recurrence over all `k`; the right side gives 0. -/
private lemma summed (b c a : ℕ) :
    (a+1) * ∑ᶠ k, F b c (a+1) k = (a+b+c+1) * ∑ᶠ k, F b c a k := by
  have shift : ∑ᶠ k, G b c a (k+1) = ∑ᶠ k, G b c a k :=
    finsum_comp_equiv (Equiv.addRight (1:ℤ))
  have supp : (Function.support fun k => G b c a (k+1)).Finite :=
    (supportG b c a).preimage (add_left_injective (1:ℤ)).injOn
  have s1 : (Function.support fun k => (a+1:ℚ) * F b c (a+1) k).Finite :=
    (supportF b c (a+1)).subset (Function.support_mul_subset_right _ _)
  have s2 : (Function.support fun k => (a+b+c+1:ℚ) * F b c a k).Finite :=
    (supportF b c a).subset (Function.support_mul_subset_right _ _)
  have := finsum_congr (recurrence b c a)
  rw [finsum_sub_distrib s1 s2, finsum_sub_distrib supp (supportG b c a), shift, sub_self,
    ← mul_finsum, ← mul_finsum] at this
  linarith

private lemma fact (k : ℕ) : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero

/-- Step 4. Both sides satisfy the same recurrence and agree for `a = 0`. -/
private lemma identity (a b c : ℕ) :
    ∑ᶠ k : ℤ, F b c a k = (a+b+c).factorial / (a.factorial * b.factorial * c.factorial) := by
  induction a with
  | zero =>
    rw [start, Nat.cast_choose ℚ (Nat.le_add_right b c), Nat.add_sub_cancel_left]
    simp
  | succ a ih =>
    have ha : (a+1:ℚ) ≠ 0 := by positivity
    have := fact a; have := fact b; have := fact c
    apply mul_left_cancel₀ ha
    rw [summed, ih, show a+1+b+c = a+b+c+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp

/-- comb.hypergeometric.dixon.proof-by-a-certificate. The identity with the sum over all
integers `k`, and the special case of the cubes. -/
theorem dixon (a b c n : ℕ) :
    (∑ᶠ k : ℤ, (-1:ℚ)^k * B (a+b) (a+k) * B (b+c) (b+k) * B (c+a) (c+k) =
      (a+b+c).factorial / (a.factorial * b.factorial * c.factorial)) ∧
    ∑ k ∈ Icc (-(n:ℤ)) n, (-1:ℚ)^k * ((2*n).choose (n+k).toNat : ℚ)^3 =
      (3*n).factorial / (n.factorial : ℚ)^3 := by
  refine ⟨identity a b c, ?_⟩
  rw [cubes (fun a b c => identity a b c), show n+n+n = 3*n by ring]
  ring

end Arche.Lessons.Hypergeometric.DixonCertificate
