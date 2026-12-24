import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

/-!
# Certificates of primality are short

Certifies `nt.computation.pratt-size.proof`.
-/

namespace Arche.Lessons.Computation.PrattSize

/-- A finite tree with a number at each vertex. -/
inductive Tree where
  | node : ℕ → List Tree → Tree

/-- The number of vertices: the root and the vertices of the trees under it. -/
def Tree.size : Tree → ℕ
  | .node _ l => 1 + (l.map Tree.size).sum

/-- The certificate tree of `p`. For `p ≤ 2` it is one vertex marked `p`. For `p > 2` its root is
marked `p`, and under it stand the trees of the prime factors of `p - 1` with multiplicity. -/
def certificateTree (p : ℕ) : Tree :=
  if 2 < p then
    .node p ((p - 1).primeFactorsList.attach.map fun q => certificateTree q.1)
  else .node p []
termination_by p
decreasing_by
  have := Nat.le_of_mem_primeFactorsList q.2
  omega

/-- The number `N(p)` of vertices of the certificate tree. -/
def vertices (p : ℕ) : ℕ := (certificateTree p).size

lemma vertices_two : vertices 2 = 1 := by
  rw [vertices, certificateTree]
  simp [Tree.size]

/-- The recursion for `N(p)` over the prime factors of `p - 1` with multiplicity. -/
lemma vertices_rec {p : ℕ} (hp : 2 < p) :
    vertices p = 1 + ((p - 1).primeFactorsList.map vertices).sum := by
  rw [vertices, certificateTree, ite_eq_left hp, Tree.size, List.map_map]
  congr 2
  exact List.attach_map_val (l := (p - 1).primeFactorsList) (f := vertices)

/-- The logarithm turns the product of a list of primes into a sum, and the constant `-1` is
counted once for each member of the list. -/
lemma sum_bound (l : List ℕ) (hl : ∀ q ∈ l, q.Prime ∧ (vertices q : ℝ) ≤ 2 * Real.logb 2 q - 1) :
    ((l.map vertices).sum : ℝ) ≤ 2 * Real.logb 2 (l.prod : ℕ) - l.length := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have hq := hl q (by simp)
    have ih' := ih fun r hr => hl r (by simp [hr])
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.1.ne_zero
    have hl0 : ((l.prod : ℕ) : ℝ) ≠ 0 := by
      have : l.prod ≠ 0 := List.prod_ne_zero fun h0 =>
        Nat.not_prime_zero (hl 0 (by simp [h0])).1
      exact_mod_cast this
    have hlog : Real.logb 2 ((q :: l).prod : ℕ) = Real.logb 2 q + Real.logb 2 (l.prod : ℕ) := by
      rw [List.prod_cons, Nat.cast_mul, Real.logb_mul hq0 hl0]
    rw [hlog, List.map_cons, List.sum_cons, List.length_cons]
    push_cast at ih' ⊢
    linarith [hq.2]

/-- Step 1, the prime 2. -/
lemma boundTwo : (vertices 2 : ℝ) ≤ 2 * Real.logb 2 (2 : ℕ) - 1 := by
  rw [vertices_two]
  norm_num

/-- Step 1, the prime 3: the bound says `2 ^ 3 ≤ 3 ^ 2`. -/
lemma boundThree : (vertices 3 : ℝ) ≤ 2 * Real.logb 2 (3 : ℕ) - 1 := by
  have h3 : vertices 3 = 2 := by
    rw [vertices_rec (by norm_num)]
    simp [Nat.primeFactorsList_prime Nat.prime_two, vertices_two]
  have h : (3 : ℝ) ≤ 2 * Real.logb 2 3 := by
    calc (3 : ℝ) = Real.logb 2 (2 ^ 3) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (3 ^ 2) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 2 * Real.logb 2 3 := by rw [Real.logb_pow]; norm_num
  rw [h3]
  push_cast
  linarith

/-- For a prime `p ≥ 5` the number `p - 1` is even and greater than 2, so it has at least two
prime factors. -/
lemma twoFactors {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : 2 ≤ (p - 1).primeFactorsList.length := by
  have hprod : (p - 1).primeFactorsList.prod = p - 1 := Nat.prod_primeFactorsList (by omega)
  have h2 : 2 ∣ p - 1 := by
    have := hp.eq_two_or_odd
    omega
  have hmem : 2 ∈ (p - 1).primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega)).2 ⟨Nat.prime_two, h2⟩
  match hL : (p - 1).primeFactorsList with
  | [] => simp [hL] at hmem
  | [q] =>
    rw [hL] at hmem hprod
    simp at hmem hprod
    omega
  | _ :: _ :: _ => simp

/-- Step 2: the induction step for `p ≥ 5`. -/
lemma boundLarge {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ih : ∀ q < p, q.Prime → (vertices q : ℝ) ≤ 2 * Real.logb 2 q - 1) :
    (vertices p : ℝ) ≤ 2 * Real.logb 2 p - 1 := by
  have hsum := sum_bound (p - 1).primeFactorsList fun q hq =>
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    ⟨hqp, ih q (by have := Nat.le_of_mem_primeFactorsList hq; omega) hqp⟩
  rw [Nat.prod_primeFactorsList (by omega)] at hsum
  have hk : (2 : ℝ) ≤ (p - 1).primeFactorsList.length := by exact_mod_cast twoFactors hp h5
  have hmono : Real.logb 2 ((p - 1 : ℕ) : ℝ) ≤ Real.logb 2 p :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < p - 1 by omega))
      (by exact_mod_cast Nat.sub_le p 1)
  rw [vertices_rec (by omega)]
  push_cast at hsum ⊢
  linarith

/-- Certifies `nt.computation.pratt-size.proof`: the certificate tree of a prime `p` has at most
`2 log₂ p - 1` vertices. -/
theorem prattSize (p : ℕ) (hp : p.Prime) :
    ((certificateTree p).size : ℝ) ≤ 2 * Real.logb 2 p - 1 := by
  change (vertices p : ℝ) ≤ _
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases Nat.lt_or_ge p 5 with h | h
    · have h2 := hp.two_le
      interval_cases p
      · exact boundTwo
      · exact boundThree
      · exact absurd hp (by norm_num)
    · exact boundLarge hp h ih

end Arche.Lessons.Computation.PrattSize
