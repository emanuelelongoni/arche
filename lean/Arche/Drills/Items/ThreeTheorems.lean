import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ThreeTheorems

/-!
Certificates for the drills of
`library/drills/dev.ring.interpolation.crt.three-theorems.yaml`.

`p.eval a` is the value of the polynomial `p` at `a`, and `aeval T p` is the operator `p(T)`.
`LinearMap.eqLocus S T` is the space of all `v` with `S v = T v`.
-/

open Polynomial Module

/-! ### One line, two problems -/

/-- Drill `dev.ring.interpolation.crt.three-theorems/number-from-one-line`. For each row the number
given is the only integer from `0` to `34` with the two remainders. The rest is the explanation:
`15` and `-14` are `1` in one place and `0` in the other, so `r · (-14) + s · 15` leaves the same
remainder as `r` by `5` and as `s` by `7`, for all integers `r` and `s`, and the three sums are `-41`,
`45` and `33`. -/
theorem number_from_one_line :
    ((∀ n : ℤ, (0 ≤ n ∧ n ≤ 34 ∧ n % 5 = 4 ∧ n % 7 = 1) ↔ n = 29) ∧
      (∀ n : ℤ, (0 ≤ n ∧ n ≤ 34 ∧ n % 5 = 0 ∧ n % 7 = 3) ↔ n = 10) ∧
      (∀ n : ℤ, (0 ≤ n ∧ n ≤ 34 ∧ n % 5 = 3 ∧ n % 7 = 5) ↔ n = 33)) ∧
    ((1 : ℤ) = 3 * 5 - 2 * 7 ∧ (15 : ℤ) % 7 = 1 ∧ (15 : ℤ) % 5 = 0 ∧ (-14 : ℤ) % 5 = 1 ∧
      (-14 : ℤ) % 7 = 0) ∧
    (∀ r s : ℤ, (r * (-14) + s * 15) % 5 = r % 5 ∧ (r * (-14) + s * 15) % 7 = s % 7) ∧
    ((4 * (-14) + 1 * 15 : ℤ) = -41 ∧ (-41 + 2 * 35 : ℤ) = 29 ∧ (0 * (-14) + 3 * 15 : ℤ) = 45 ∧
      (45 - 35 : ℤ) = 10 ∧ (3 * (-14) + 5 * 15 : ℤ) = 33) := by
  refine ⟨⟨fun n => ?_, fun n => ?_, fun n => ?_⟩, by norm_num, fun r s => ⟨?_, ?_⟩, by norm_num⟩ <;>
    omega

/-- Drill `dev.ring.interpolation.crt.three-theorems/polynomial-from-one-line`. A rule that gives a
polynomial for each pair `r`, `s` of rational numbers is right if the polynomial always has the value
`r` at `5` and `s` at `7`. Option 0 is right and the options 1, 2 and 3 are not. The rest is the given
line, the values of its two terms, and the values at `5` that the notes state for the other options. -/
theorem polynomial_from_one_line :
    let Right : (ℚ → ℚ → ℚ[X]) → Prop := fun p => ∀ r s, (p r s).eval 5 = r ∧ (p r s).eval 7 = s
    (Right (fun r s => -C (r / 2) * (X - C 7) + C (s / 2) * (X - C 5)) ∧
      ¬ Right (fun r s => C (r / 2) * (X - C 5) - C (s / 2) * (X - C 7)) ∧
      ¬ Right (fun r s => C (r / 2) * (X - C 7) + C (s / 2) * (X - C 5)) ∧
      ¬ Right (fun r s => C r * (X - C 5) + C s * (X - C 7))) ∧
    ((1 : ℚ[X]) = C (1 / 2) * (X - C 5) - C (1 / 2) * (X - C 7)) ∧
    ((-C (1 / 2) * (X - C 7) : ℚ[X]).eval 5 = 1 ∧ (-C (1 / 2) * (X - C 7) : ℚ[X]).eval 7 = 0 ∧
      (C (1 / 2) * (X - C 5) : ℚ[X]).eval 7 = 1 ∧ (C (1 / 2) * (X - C 5) : ℚ[X]).eval 5 = 0) ∧
    (∀ r s : ℚ, (C (r / 2) * (X - C 5) - C (s / 2) * (X - C 7) : ℚ[X]).eval 5 = s ∧
      (C (r / 2) * (X - C 7) + C (s / 2) * (X - C 5) : ℚ[X]).eval 5 = -r ∧
      (C r * (X - C 5) + C s * (X - C 7) : ℚ[X]).eval 5 = -2 * s) := by
  intro Right
  refine ⟨⟨fun r s => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩,
    fun r s => ⟨?_, ?_, ?_⟩⟩
  · simp; ring
  · simp; ring
  · have := (h 1 0).1; norm_num at this
  · have := (h 1 0).1; norm_num at this
  · have := (h 1 0).1; norm_num at this
  · rw [← mul_sub, sub_sub_sub_cancel_left, ← C_sub, ← C_mul, ← C_1]; norm_num
  all_goals simp
  all_goals ring

/-- Drill `dev.ring.interpolation.crt.three-theorems/any-ring-one-line`. `R` is any ring, commutative
or not, and `x` is `r` modulo `I` if `x - r` lies in `I`. The ideals may even be left ideals, so
two-sided ideals are included. Option 0 is right for all `r` and `s`. Each other option is wrong for
some `r` and `s`, in every ring and for all such ideals, except when both ideals are the whole ring, where
every element is right. Modulo `I` the element `a` is `0` and `b` is `1`, modulo `J` the other way
round, and `ra + sb` is `s` modulo `I`. The last part is an example with proper ideals: `1 = 15 - 14`
in the integers. -/
theorem any_ring_one_line :
    (∀ (R : Type*) [Ring R] (I J : Ideal R) (a b : R), a ∈ I → b ∈ J → 1 = a + b →
      (∀ r s : R, r * b + s * a - r ∈ I ∧ r * b + s * a - s ∈ J) ∧
      (¬ (I = ⊤ ∧ J = ⊤) →
        (¬ ∀ r s : R, r * a + s * b - r ∈ I ∧ r * a + s * b - s ∈ J) ∧
        (¬ ∀ r s : R, r * s - r ∈ I ∧ r * s - s ∈ J) ∧
        (¬ ∀ r s : R, r + s - r ∈ I ∧ r + s - s ∈ J)) ∧
      (b - 1 ∈ I ∧ a - 1 ∈ J) ∧ (∀ r s : R, r * a + s * b - s ∈ I)) ∧
    (∃ (I J : Ideal ℤ) (a b : ℤ), a ∈ I ∧ b ∈ J ∧ 1 = a + b ∧ I ≠ ⊤ ∧ J ≠ ⊤) := by
  constructor
  · intro R _ I J a b ha hb hab
    have hbI : b - 1 ∈ I := by
      have : b - 1 = -a := by rw [hab]; abel
      rw [this]; exact I.neg_mem ha
    have haJ : a - 1 ∈ J := by
      have : a - 1 = -b := by rw [hab]; abel
      rw [this]; exact J.neg_mem hb
    have top : ∀ K : Ideal R, (1 : R) ∈ K → K = ⊤ := fun K h => (Ideal.eq_top_iff_one K).2 h
    refine ⟨fun r s => ⟨?_, ?_⟩, fun hne => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨hbI, haJ⟩,
      fun r s => ?_⟩
    · have : r * b + s * a - r = r * (b - 1) + s * a := by noncomm_ring
      rw [this]; exact I.add_mem (I.mul_mem_left _ hbI) (I.mul_mem_left _ ha)
    · have : r * b + s * a - s = r * b + s * (a - 1) := by noncomm_ring
      rw [this]; exact J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_left _ haJ)
    · refine hne ⟨top I ?_, top J ?_⟩
      · have := I.sub_mem ha (h 1 0).1
        simpa using this
      · have := J.sub_mem (h 1 0).2 haJ
        simpa using this
    · refine hne ⟨top I ?_, top J ?_⟩
      · simpa using (h 1 0).1
      · simpa using (h 0 1).2
    · refine hne ⟨top I ?_, top J ?_⟩
      · simpa using (h 0 1).1
      · simpa using (h 1 0).2
    · have : r * a + s * b - s = r * a + s * (b - 1) := by noncomm_ring
      rw [this]; exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hbI)
  · refine ⟨Ideal.span {5}, Ideal.span {7}, 15, -14, ?_, ?_, by norm_num, ?_, ?_⟩
    · rw [Ideal.mem_span_singleton]; norm_num
    · rw [Ideal.mem_span_singleton]; norm_num
    · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]; norm_num
    · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]; norm_num

/-! ### Through given points -/

/-- Drill `dev.ring.interpolation.crt.three-theorems/one-at-one`, over every field in which `2 ≠ 0`, in
particular over the rational and the real numbers. Option 0 has the value `1` at `1` and `0` at `0` and at
`2`, and no other option has. The rest are the values that the explanation and the notes name:
`x(x - 2)` is `0`, `0` and `-1` at `0`, `2` and `1`; `(x - 1)(x - 2)` is `0` at `1`; `½x(x - 1)` is `0`
at `1` and `1` at `2`; and minus `x(x - 2)` is `x(2 - x)`. -/
theorem one_at_one (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    let Good : K[X] → Prop := fun p => p.eval 1 = 1 ∧ p.eval 0 = 0 ∧ p.eval 2 = 0
    (Good (X * (C 2 - X)) ∧ ¬ Good (X * (X - C 2)) ∧ ¬ Good ((X - C 1) * (X - C 2)) ∧
      ¬ Good (C (1 / 2) * X * (X - C 1))) ∧
    ((X * (X - C 2) : K[X]).eval 0 = 0 ∧ (X * (X - C 2) : K[X]).eval 2 = 0 ∧
      (X * (X - C 2) : K[X]).eval 1 = -1) ∧
    ((X - C 1) * (X - C 2) : K[X]).eval 1 = 0 ∧
    ((C (1 / 2) * X * (X - C 1) : K[X]).eval 1 = 0 ∧
      (C (1 / 2) * X * (X - C 1) : K[X]).eval 2 = 1) ∧
    (-(X * (X - C 2)) : K[X]) = X * (C 2 - X) := by
  intro Good
  have e1 : (X * (X - C 2) : K[X]).eval 1 = -1 := by simp; norm_num
  have e2 : ((X - C 1) * (X - C 2) : K[X]).eval 1 = 0 := by simp
  have e3 : (C (1 / 2) * X * (X - C 1) : K[X]).eval 1 = 0 := by simp
  refine ⟨⟨⟨?_, by simp, by simp⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨by simp, by simp, e1⟩,
    e2, ⟨e3, ?_⟩, by ring⟩
  · simp; norm_num
  · have h1 := h.1
    rw [e1] at h1
    exact h2 (by linear_combination -h1)
  · exact zero_ne_one (e2.symm.trans h.1)
  · exact zero_ne_one (e3.symm.trans h.1)
  · simp only [eval_mul, eval_C, eval_X, eval_sub]
    field_simp
    norm_num

/-- Let `p₀` be a polynomial over a field of degree at most the number of points in `s`. The
polynomials of such degree with the same values as `p₀` at the points of `s` are `p₀ + cM`, where `c` is a
constant and `M` is the product of all `x - a` with `a` in `s`. -/
theorem solutions_eq_range {K : Type*} [Field K] (s : Finset K) (p₀ : K[X])
    (h₀ : p₀.degree < (s.card + 1 : ℕ)) :
    {p : K[X] | p.degree < (s.card + 1 : ℕ) ∧ ∀ a ∈ s, p.eval a = p₀.eval a} =
      Set.range fun c : K => p₀ + C c * ∏ a ∈ s, (X - C a) := by
  have hM : (∏ a ∈ s, (X - C a)).Monic := monic_prod_X_sub_C _ _
  have hdM : (∏ a ∈ s, (X - C a)).natDegree = s.card := by
    rw [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C a]; simp
  ext p
  constructor
  · rintro ⟨hd, hv⟩
    have hdvd : ∏ a ∈ s, (X - C a) ∣ p - p₀ := by
      refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) fun a ha => ?_
      · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit
      · rw [dvd_iff_isRoot, IsRoot, eval_sub, hv a ha, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q.natDegree = 0 := by
      by_cases h : q = 0
      · simp [h]
      have h1 : (p - p₀).natDegree < s.card + 1 := by
        rw [natDegree_lt_iff_degree_lt]
        · exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hd h₀)
        · rw [hq]; exact mul_ne_zero hM.ne_zero h
      rw [hq, natDegree_mul hM.ne_zero h, hdM] at h1
      omega
    refine ⟨q.coeff 0, ?_⟩
    change p₀ + C (q.coeff 0) * _ = p
    rw [← eq_C_of_natDegree_eq_zero hq0, mul_comm, ← hq, add_sub_cancel]
  · rintro ⟨c, rfl⟩
    constructor
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt h₀ ?_)
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      refine lt_of_le_of_lt (add_le_add_left degree_C_le _) ?_
      rw [zero_add, degree_eq_natDegree hM.ne_zero, hdM]
      exact_mod_cast Nat.lt_succ_self _
    · intro a ha
      have : (∏ b ∈ s, (X - C b)).eval a = 0 := by
        rw [eval_prod]; exact Finset.prod_eq_zero ha (by simp)
      simp [this]

/-- So there are as many of them as elements of the field. -/
theorem card_solutions {K : Type*} [Field K] (s : Finset K) (p₀ : K[X])
    (h₀ : p₀.degree < (s.card + 1 : ℕ)) :
    {p : K[X] | p.degree < (s.card + 1 : ℕ) ∧ ∀ a ∈ s, p.eval a = p₀.eval a}.ncard = Nat.card K := by
  rw [solutions_eq_range s p₀ h₀, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ]
  intro c d h
  have hM : (∏ a ∈ s, (X - C a)) ≠ 0 := (monic_prod_X_sub_C _ _).ne_zero
  exact C_injective (mul_right_cancel₀ hM (add_left_cancel h))

/-- Drill `dev.ring.interpolation.crt.three-theorems/how-many-polynomials`. The four numbers of
polynomials over `ℤ/5` are `1`, `5`, `5` and `0`; the polynomial `0` has a degree less than every number
here. The rest is the explanation. The one solution of the first row is `p = 1 + x + x²`. The solutions of
the second row are `p + c x(x - 1)(x - 2)` and those of the third `p + c x(x - 1)`, with a constant `c`.
In this field `5 = 0`, so `q(5) = q(0)` for every polynomial `q`. -/
theorem how_many_polynomials :
    ({p : (ZMod 5)[X] | p.degree < 3 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3 ∧ p.eval 2 = 2}.ncard = 1 ∧
      {p : (ZMod 5)[X] | p.degree < 4 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3 ∧ p.eval 2 = 2}.ncard = 5 ∧
      {p : (ZMod 5)[X] | p.degree < 3 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3}.ncard = 5 ∧
      {p : (ZMod 5)[X] | p.degree < 3 ∧ p.eval 0 = 1 ∧ p.eval 5 = 3}.ncard = 0) ∧
    (∃ p : (ZMod 5)[X], p = 1 + X + X ^ 2 ∧
      {p : (ZMod 5)[X] | p.degree < 3 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3 ∧ p.eval 2 = 2} = {p} ∧
      {p : (ZMod 5)[X] | p.degree < 4 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3 ∧ p.eval 2 = 2} =
        Set.range (fun c : ZMod 5 => p + C c * (X * (X - C 1) * (X - C 2))) ∧
      {p : (ZMod 5)[X] | p.degree < 3 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3} =
        Set.range (fun c : ZMod 5 => p + C c * (X * (X - C 1)))) ∧
    ((5 : ZMod 5) = 0 ∧ ∀ q : (ZMod 5)[X], q.eval 5 = q.eval 0) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have h01 : (0 : ZMod 5) ∉ ({1, 2} : Finset (ZMod 5)) := by decide
  have h12 : (1 : ZMod 5) ∉ ({2} : Finset (ZMod 5)) := by decide
  have h01' : (0 : ZMod 5) ∉ ({1} : Finset (ZMod 5)) := by decide
  have c3 : ({0, 1, 2} : Finset (ZMod 5)).card = 3 := by decide
  have c2 : ({0, 1} : Finset (ZMod 5)).card = 2 := by decide
  have n2 : (1 + 2 + 2 ^ 2 : ZMod 5) = 2 := by decide
  have n13 : (1 : ZMod 5) ≠ 3 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let p : (ZMod 5)[X] := 1 + X + X ^ 2
  have hd : p.degree < 3 := by
    have : p.degree ≤ 2 := by simp only [p]; compute_degree
    exact lt_of_le_of_lt this (by norm_num)
  have hd4 : p.degree < 4 := hd.trans (by norm_num)
  have v0 : p.eval 0 = 1 := by simp [p]
  have v1 : p.eval 1 = 3 := by simp [p]; norm_num
  have v2 : p.eval 2 = 2 := by simp only [p, eval_add, eval_one, eval_X, eval_pow, n2]
  have s1 : {p : (ZMod 5)[X] | p.degree < 3 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3 ∧ p.eval 2 = 2} = {p} := by
    ext q
    constructor
    · rintro ⟨hq, h0, h1, h2⟩
      refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq ({0, 1, 2} : Finset (ZMod 5))
        (by rw [c3]; exact hq) (by rw [c3]; exact hd) ?_
      simp [h0, h1, h2, v0, v1, v2]
    · rintro rfl
      exact ⟨hd, v0, v1, v2⟩
  have e2 : {p : (ZMod 5)[X] | p.degree < 4 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3 ∧ p.eval 2 = 2} =
      {q | q.degree < ((({0, 1, 2} : Finset (ZMod 5)).card + 1 : ℕ) : WithBot ℕ) ∧
        ∀ a ∈ ({0, 1, 2} : Finset (ZMod 5)), q.eval a = p.eval a} := by
    ext q; simp [c3, v0, v1, v2]
  have e3 : {p : (ZMod 5)[X] | p.degree < 3 ∧ p.eval 0 = 1 ∧ p.eval 1 = 3} =
      {q | q.degree < ((({0, 1} : Finset (ZMod 5)).card + 1 : ℕ) : WithBot ℕ) ∧
        ∀ a ∈ ({0, 1} : Finset (ZMod 5)), q.eval a = p.eval a} := by
    ext q; simp [c2, v0, v1]
  have d2 : p.degree < ((({0, 1, 2} : Finset (ZMod 5)).card + 1 : ℕ) : WithBot ℕ) := by
    rw [c3]; exact hd4
  have d3 : p.degree < ((({0, 1} : Finset (ZMod 5)).card + 1 : ℕ) : WithBot ℕ) := by
    rw [c2]; exact hd
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨p, rfl, s1, ?_, ?_⟩, h5, fun q => by rw [h5]⟩
  · rw [s1, Set.ncard_singleton]
  · rw [e2, card_solutions _ _ d2, Nat.card_zmod]
  · rw [e3, card_solutions _ _ d3, Nat.card_zmod]
  · rw [Set.eq_empty_of_forall_notMem (s := {p : (ZMod 5)[X] | _}), Set.ncard_empty]
    rintro q ⟨-, h0, h1⟩
    rw [h5, h0] at h1
    exact n13 h1
  · rw [e2, solutions_eq_range _ _ d2]
    simp [Finset.prod_insert h01, Finset.prod_insert h12, mul_assoc]
  · rw [e3, solutions_eq_range _ _ d3]
    simp [Finset.prod_insert h01']

/-! ### Take a vector apart -/

/-- The map `(a, b, c) ↦ (c, a, b)` of space. -/
def move : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun v := (v.2.2, v.1, v.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Drill `dev.ring.interpolation.crt.three-theorems/mean-and-rest`. There is exactly one way to write
`(1, 5, 9)` as `u + w` with `Cu = u` and the entries of `w` adding up to `0`: `u = (5, 5, 5)` and
`w = (-4, 0, 4)`. So the three numbers are `5`, `-4` and `0`. For every vector `v` the first part is
`⅓(v + Cv + C²v)`, with the mean of the entries of `v` in every place. -/
theorem mean_and_rest :
    (∀ u w : ℝ × ℝ × ℝ, (1, 5, 9) = u + w → move u = u → w.1 + w.2.1 + w.2.2 = 0 →
      u.1 = 5 ∧ w.1 = -4 ∧ w.2.1 = 0) ∧
    (∀ u w : ℝ × ℝ × ℝ, ((1, 5, 9) = u + w ∧ move u = u ∧ w.1 + w.2.1 + w.2.2 = 0) ↔
      u = (5, 5, 5) ∧ w = (-4, 0, 4)) ∧
    (∀ v u w : ℝ × ℝ × ℝ, (v = u + w ∧ move u = u ∧ w.1 + w.2.1 + w.2.2 = 0) ↔
      u = (1 / 3 : ℝ) • (v + move v + move (move v)) ∧ w = v - u) ∧
    (∀ a b c : ℝ, (1 / 3 : ℝ) • ((a, b, c) + move (a, b, c) + move (move (a, b, c))) =
      ((a + b + c) / 3, (a + b + c) / 3, (a + b + c) / 3)) ∧
    ((1 + 5 + 9) / 3 : ℝ) = 5 := by
  have key : ∀ u w : ℝ × ℝ × ℝ, ((1, 5, 9) = u + w ∧ move u = u ∧ w.1 + w.2.1 + w.2.2 = 0) ↔
      u = (5, 5, 5) ∧ w = (-4, 0, 4) := by
    rintro ⟨a, b, c⟩ ⟨x, y, z⟩
    simp only [move, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      norm_num
  refine ⟨fun u w h1 h2 h3 => ?_, key, ?_, ?_, by norm_num⟩
  · obtain ⟨rfl, rfl⟩ := (key u w).1 ⟨h1, h2, h3⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨p, q, r⟩ ⟨a, b, c⟩ ⟨x, y, z⟩
    simp only [move, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, Prod.mk.injEq,
      Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;> linarith
  · intro a b c
    simp only [move, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, Prod.mk.injEq,
      Prod.smul_mk, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The map `(a, b) ↦ (b, a)` of the plane over a field. -/
def exchange (K : Type*) [Field K] : (K × K) →ₗ[K] (K × K) where
  toFun v := (v.2, v.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Drill `dev.ring.interpolation.crt.three-theorems/two-steps-back`, for every operator `T` with
`T² = I` on every real vector space. Each `v` has exactly one expression `u + w` with `Tu = u` and
`Tw = -w`, and there `u = ½(v + Tv)`, option 0, and `w = ½(v - Tv)`.
Option 1 is this `w`, and it is `u` for no vector but `0`. Option 2 is `2u`; it is not changed by `T`, it is
`2v` if `Tv = v`, and it is `u` only if `Tv = -v`. Option 3 is `v`, and it is `u` only if `Tv = v`. For the
exchange of the coordinates of the plane and `v = (1, 0)` all three are different from `u`. The line
`1 = ½(x + 1) - ½(x - 1)` is true. -/
theorem two_steps_back :
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V), (∀ v, T (T v) = v) → ∀ v : V,
      (∀ u w : V, (v = u + w ∧ T u = u ∧ T w = -w) ↔
        u = (1 / 2 : ℝ) • (v + T v) ∧ w = (1 / 2 : ℝ) • (v - T v)) ∧
      ((1 / 2 : ℝ) • (v - T v) = (1 / 2 : ℝ) • (v + T v) ↔ v = 0) ∧
      (v + T v = (1 / 2 : ℝ) • (v + T v) ↔ T v = -v) ∧
      (T (T v) = (1 / 2 : ℝ) • (v + T v) ↔ T v = v) ∧
      (T (v + T v) = v + T v ∧ v + T v = (2 : ℝ) • ((1 / 2 : ℝ) • (v + T v)) ∧
        (T v = v → v + T v = (2 : ℝ) • v))) ∧
    (let T := exchange ℝ
      let v : ℝ × ℝ := (1, 0)
      let u := (1 / 2 : ℝ) • (v + T v)
      (∀ x, T (T x) = x) ∧ (1 / 2 : ℝ) • (v - T v) ≠ u ∧ v + T v ≠ u ∧ T (T v) ≠ u) ∧
    ((1 : ℝ[X]) = C (1 / 2) * (X + 1) - C (1 / 2) * (X - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ T hT v
    refine ⟨fun u w => ⟨?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
      ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_, fun h => ?_⟩
    · rintro ⟨rfl, hu, hw⟩
      rw [map_add, hu, hw]
      constructor <;> module
    · rintro ⟨rfl, rfl⟩
      refine ⟨by module, ?_, ?_⟩
      · rw [map_smul, map_add, hT, add_comm]
      · rw [map_smul, map_sub, hT]; module
    · have h0 : T v = 0 := by linear_combination (norm := module) (-1 : ℝ) • h
      rw [← hT v, h0, map_zero]
    · rintro rfl; simp
    · linear_combination (norm := module) (2 : ℝ) • h
    · rw [h]; simp
    · rw [hT] at h; linear_combination (norm := module) (-2 : ℝ) • h
    · rw [hT, h]; module
    · rw [map_add, hT, add_comm]
    · module
    · rw [h]; module
  · refine ⟨fun x => rfl, ?_, ?_, ?_⟩ <;> norm_num [exchange, Prod.ext_iff]
  · rw [← mul_sub, show (X + 1 - (X - 1) : ℝ[X]) = C 2 by rw [C_ofNat]; ring, ← C_mul, ← C_1]
    norm_num

/-! ### What the polynomial tells -/

/-- The space has a basis of vectors `v` for which `Tv` is a multiple of `v`. -/
def HasEigenbasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) : Prop :=
  ∃ (ι : Type) (b : Basis ι K V), ∀ i, ∃ c : K, T (b i) = c • b i

/-- If a product of different factors `x - a` becomes `0` when `T` is put in, there is such a
basis. -/
theorem hasEigenbasis_of_prod {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) (s : Finset K)
    (h : aeval T (∏ a ∈ s, (X - C a)) = 0) : HasEigenbasis T := by
  classical
  have hspan : Submodule.span K {x | ∃ c : K, T x = c • x} = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : v = 0 := by simpa using LinearMap.congr_fun h v
      rw [this]; exact Submodule.zero_mem _
    have hv : v = ∑ a ∈ s, aeval T (Lagrange.basis s id a) v := by
      rw [← LinearMap.sum_apply, ← map_sum, Lagrange.sum_basis Function.injective_id.injOn hs,
        map_one, one_apply_eq_self]
    rw [hv]
    refine Submodule.sum_mem _ fun a ha => Submodule.subset_span ⟨a, ?_⟩
    have hd : ∏ a ∈ s, (X - C a) ∣ (X - C a) * Lagrange.basis s id a := by
      rw [← Finset.mul_prod_erase s (fun t => X - C t) ha]
      refine mul_dvd_mul_left _ ?_
      simp only [Lagrange.basis, Lagrange.basisDivisor, id_eq, Finset.prod_mul_distrib]
      exact dvd_mul_left _ _
    obtain ⟨q, hq⟩ := hd
    have h0 : aeval T ((X - C a) * Lagrange.basis s id a) v = 0 := by
      rw [hq, map_mul, h, zero_mul, LinearMap.zero_apply]
    rw [map_mul, mul_apply_eq_comp] at h0
    simpa [sub_eq_zero, Module.algebraMap_end_apply] using h0
  obtain ⟨b, hsub, hsp, hli⟩ := exists_linearIndependent K {x : V | ∃ c : K, T x = c • x}
  let B : Basis b K V := Basis.mk hli (by simp [hsp, hspan])
  refine ⟨_, B.reindex (B.indexEquiv (finBasis K V)), fun i => ?_⟩
  simpa [B] using hsub ((B.indexEquiv (finBasis K V)).symm i).2

/-- The quarter turn `(a, b) ↦ (-b, a)` of the plane. -/
def quarter : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (-v.2, v.1)
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

/-- The map `(a, b) ↦ (b, 0)` of the plane. -/
def shift : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (v.2, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

theorem shift_mul_shift : shift * shift = 0 := by ext <;> simp [shift]

theorem shift_ne_zero : shift ≠ 0 := fun h => by
  have := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
  simp [shift] at this

/-- Drill `dev.ring.interpolation.crt.three-theorems/basis-of-eigenvectors`. For the options 0 and 1,
`x² - 3x + 2` and `x³ - x`, every operator `T` with `f(T) = 0` on every real vector space of finite
dimension has a basis of vectors `v` for which `Tv` is a multiple of `v`. For the options 2 and 3,
`x² + 1` and `x²`, this is false. In all it is true for every product of different factors `x - a`, and
the first two polynomials are such products. The quarter turn `J` of the plane satisfies `J² + 1 = 0`, and
no vector but `0` goes to a multiple of itself. The map `(a, b) ↦ (b, 0)` is not `0`, its square is `0`,
and it sends a vector `v ≠ 0` to `cv` only for `c = 0`. -/
theorem basis_of_eigenvectors :
    ((∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V),
        aeval T (X ^ 2 - 3 * X + 2 : ℝ[X]) = 0 → HasEigenbasis T) ∧
      (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V),
        aeval T (X ^ 3 - X : ℝ[X]) = 0 → HasEigenbasis T) ∧
      (¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V),
        aeval T (X ^ 2 + 1 : ℝ[X]) = 0 → HasEigenbasis T) ∧
      (¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V),
        aeval T (X ^ 2 : ℝ[X]) = 0 → HasEigenbasis T)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V)
      (s : Finset ℝ), aeval T (∏ a ∈ s, (X - C a)) = 0 → HasEigenbasis T) ∧
    ((X ^ 2 - 3 * X + 2 : ℝ[X]) = (X - 1) * (X - 2) ∧
      (X ^ 3 - X : ℝ[X]) = X * (X - 1) * (X + 1)) ∧
    (aeval quarter (X ^ 2 + 1 : ℝ[X]) = 0 ∧ ∀ (v : ℝ × ℝ) (c : ℝ), quarter v = c • v → v = 0) ∧
    (aeval shift (X ^ 2 : ℝ[X]) = 0 ∧ shift ≠ 0 ∧
      ∀ (v : ℝ × ℝ) (c : ℝ), v ≠ 0 → shift v = c • v → c = 0) := by
  have hq : aeval quarter (X ^ 2 + 1 : ℝ[X]) = 0 := by
    ext <;> simp [quarter, pow_two]
  have hs : aeval shift (X ^ 2 : ℝ[X]) = 0 := by
    rw [map_pow, aeval_X, pow_two, shift_mul_shift]
  have eq : ∀ (v : ℝ × ℝ) (c : ℝ), quarter v = c • v → v = 0 := by
    rintro ⟨a, b⟩ c h
    obtain ⟨h1, h2⟩ : -b = c * a ∧ a = c * b := by simpa [quarter] using h
    have hb : (c ^ 2 + 1) * b = 0 := by linear_combination -h1 - c * h2
    have hb : b = 0 := (mul_eq_zero.1 hb).resolve_left (by positivity)
    rw [h2, hb, mul_zero]; rfl
  have es : ∀ (v : ℝ × ℝ) (c : ℝ), v ≠ 0 → shift v = c • v → c = 0 := by
    rintro v c hv h
    have h0 : shift (shift v) = 0 := LinearMap.congr_fun shift_mul_shift v
    rw [h, map_smul, h, smul_smul] at h0
    exact mul_self_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hv)
  have f1 : (X ^ 2 - 3 * X + 2 : ℝ[X]) = (X - 1) * (X - 2) := by ring
  have f2 : (X ^ 3 - X : ℝ[X]) = X * (X - 1) * (X + 1) := by ring
  have p1 : ∏ a ∈ ({1, 2} : Finset ℝ), (X - C a) = (X ^ 2 - 3 * X + 2 : ℝ[X]) := by
    rw [f1, Finset.prod_pair (by norm_num), C_1, C_ofNat]
  have p2 : ∏ a ∈ ({0, 1, -1} : Finset ℝ), (X - C a) = (X ^ 3 - X : ℝ[X]) := by
    rw [f2, Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]
    simp [mul_assoc]
  refine ⟨⟨fun V _ _ _ T h => ?_, fun V _ _ _ T h => ?_, fun h => ?_, fun h => ?_⟩,
    fun V _ _ _ T s h => hasEigenbasis_of_prod T s h, ⟨f1, f2⟩, ⟨hq, eq⟩, hs, shift_ne_zero, es⟩
  · exact hasEigenbasis_of_prod T {1, 2} (by rw [p1]; exact h)
  · exact hasEigenbasis_of_prod T {0, 1, -1} (by rw [p2]; exact h)
  · obtain ⟨ι, b, hb⟩ := h _ quarter hq
    obtain ⟨i⟩ := b.index_nonempty
    obtain ⟨c, hc⟩ := hb i
    exact b.ne_zero i (eq _ c hc)
  · obtain ⟨ι, b, hb⟩ := h _ shift hs
    refine shift_ne_zero (b.ext fun i => ?_)
    obtain ⟨c, hc⟩ := hb i
    rw [hc, es _ c (b.ne_zero i) hc, zero_smul, LinearMap.zero_apply]

/-- The quarter turn `(a, b, c) ↦ (-b, a, c)` of space. -/
def turn : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun v := (-v.2.1, v.1, v.2.2)
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

/-- Drill `dev.ring.interpolation.crt.three-theorems/turn-of-space`. The spaces of all `v` with
`Tv = v`, with `T²v = -v` and with `Tv = -v` have the dimensions `1`, `2` and `0`. The first consists of
the vectors `(0, 0, c)`, the second of the vectors `(a, b, 0)`, the third only of `0`. Space is the direct
sum of the first two, and `(x - 1)(x² + 1)` becomes `0` when `T` is put in. -/
theorem turn_of_space :
    let U := LinearMap.eqLocus turn LinearMap.id
    let W := LinearMap.eqLocus (turn ∘ₗ turn) (-LinearMap.id)
    let N := LinearMap.eqLocus turn (-LinearMap.id)
    (finrank ℝ U = 1 ∧ finrank ℝ W = 2 ∧ finrank ℝ N = 0) ∧
    ((∀ v, v ∈ U ↔ turn v = v) ∧ (∀ v, v ∈ W ↔ turn (turn v) = -v) ∧
      (∀ v, v ∈ N ↔ turn v = -v)) ∧
    ((∀ v, v ∈ U ↔ ∃ c : ℝ, v = (0, 0, c)) ∧ (∀ v, v ∈ W ↔ ∃ a b : ℝ, v = (a, b, 0)) ∧
      (∀ v, v ∈ N ↔ v = 0)) ∧
    (∀ a b c : ℝ, turn (turn (a, b, c)) = (-a, -b, c)) ∧
    IsCompl U W ∧
    aeval turn ((X - 1) * (X ^ 2 + 1) : ℝ[X]) = 0 := by
  intro U W N
  have hU : ∀ v, v ∈ U ↔ ∃ c : ℝ, v = (0, 0, c) := by
    rintro ⟨a, b, c⟩
    simp only [U, LinearMap.mem_eqLocus, turn, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨c, by linarith, by linarith, rfl⟩
    · rintro ⟨d, rfl, rfl, rfl⟩; simp
  have hW : ∀ v, v ∈ W ↔ ∃ a b : ℝ, v = (a, b, 0) := by
    rintro ⟨a, b, c⟩
    simp only [W, LinearMap.mem_eqLocus, turn, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      LinearMap.comp_apply, LinearMap.neg_apply, Prod.neg_mk, Prod.mk.injEq, true_and]
    constructor
    · intro h; exact ⟨a, b, rfl, rfl, by linarith⟩
    · rintro ⟨d, e, rfl, rfl, rfl⟩; simp
  have hN : ∀ v, v ∈ N ↔ v = 0 := by
    rintro ⟨a, b, c⟩
    simp only [N, LinearMap.mem_eqLocus, turn, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      LinearMap.neg_apply, Prod.neg_mk, Prod.mk.injEq, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨rfl, rfl, rfl⟩; simp
  have hc : IsCompl U W := by
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
    constructor
    · intro v h1 h2
      obtain ⟨c, rfl⟩ := (hU v).1 h1
      obtain ⟨a, b, h⟩ := (hW _).1 h2
      simp only [Prod.mk.injEq] at h
      rw [h.2.2]; rfl
    · rintro ⟨a, b, c⟩ -
      exact Submodule.mem_sup.2 ⟨(0, 0, c), (hU _).2 ⟨c, rfl⟩, (a, b, 0), (hW _).2 ⟨a, b, rfl⟩,
        by simp⟩
  have dU : finrank ℝ U = 1 := by
    have : U = Submodule.span ℝ {((0, 0, 1) : ℝ × ℝ × ℝ)} := by
      ext v
      rw [hU, Submodule.mem_span_singleton]
      simp [eq_comm]
    rw [this, finrank_span_singleton (by simp)]
  have dV : finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
  refine ⟨⟨dU, ?_, ?_⟩, ⟨fun v => Iff.rfl, fun v => Iff.rfl, fun v => Iff.rfl⟩, ⟨hU, hW, hN⟩,
    fun a b c => rfl, hc, ?_⟩
  · have := Submodule.finrank_add_eq_of_isCompl hc
    omega
  · have : N = ⊥ := by ext v; rw [hN, Submodule.mem_bot]
    rw [this, finrank_bot]
  · ext <;> simp [turn, pow_two]

/-- If `f(T)g(T) = 0` and `1 = af + bg`, each vector is `a(T)f(T)v + b(T)g(T)v`, where `g(T)` sends the
first term to `0` and `f(T)` the second. -/
theorem two_parts {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V)
    (f g a b : K[X]) (h0 : aeval T f * aeval T g = 0) (h1 : 1 = a * f + b * g) (v : V) :
    v = aeval T a (aeval T f v) + aeval T b (aeval T g v) ∧
      aeval T g (aeval T a (aeval T f v)) = 0 ∧ aeval T f (aeval T b (aeval T g v)) = 0 := by
  rw [← map_mul] at h0
  refine ⟨?_, ?_, ?_⟩
  · have := LinearMap.congr_fun (congrArg (aeval T) h1) v
    simpa only [map_one, map_add, map_mul, one_apply_eq_self, LinearMap.add_apply,
      mul_apply_eq_comp] using this
  · rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      show g * a * f = a * (f * g) by ring, map_mul, h0, mul_zero, LinearMap.zero_apply]
  · rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      show f * b * g = b * (f * g) by ring, map_mul, h0, mul_zero, LinearMap.zero_apply]

/-- For an operator `T ≠ 0` with `T² = 0` and `f = g = x`, the kernel is not the whole space, and the
space is not the direct sum of the kernel and itself. -/
theorem square_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V)
    (hT : T ≠ 0) (h2 : T * T = 0) :
    aeval T (X : K[X]) * aeval T (X : K[X]) = 0 ∧ LinearMap.ker (aeval T (X : K[X])) ≠ ⊤ ∧
      ¬ IsCompl (LinearMap.ker (aeval T (X : K[X]))) (LinearMap.ker (aeval T (X : K[X]))) := by
  rw [aeval_X]
  have hk : LinearMap.ker T ≠ ⊤ := fun h => hT (LinearMap.ker_eq_top.1 h)
  exact ⟨h2, hk, fun h => hk (by simpa using h.sup_eq_top)⟩

/-- Drill `dev.ring.interpolation.crt.three-theorems/coprime-or-not`. Option 0: over every field and on
every vector space, of finite dimension or not, `f(T)g(T) = 0` and `1 = af + bg` give the direct sum of the
two kernels. The options 1, 2 and 3 are false over the real numbers: `f ≠ g` is not enough, a finite
dimension is not enough, and so some condition is needed. Then the explanation: every vector is
`a(T)f(T)v + b(T)g(T)v`, where `g(T)` sends the first term to `0` and `f(T)` the second; and over
every field, for every operator `T ≠ 0` with `T² = 0`, the choice `f = g = x` has `f(T)g(T) = 0`, and the
kernel, which is the same for both, is not `V`. There is such an operator on a real plane, and `x` and `2x`
are different and have the same kernel there. -/
theorem coprime_or_not :
    ((∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (f g : K[X]),
        aeval T f * aeval T g = 0 → (∃ a b : K[X], 1 = a * f + b * g) →
          IsCompl (LinearMap.ker (aeval T f)) (LinearMap.ker (aeval T g))) ∧
      (¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) (f g : ℝ[X]),
        aeval T f * aeval T g = 0 → f ≠ g →
          IsCompl (LinearMap.ker (aeval T f)) (LinearMap.ker (aeval T g))) ∧
      (¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) (f g : ℝ[X]),
        aeval T f * aeval T g = 0 → FiniteDimensional ℝ V →
          IsCompl (LinearMap.ker (aeval T f)) (LinearMap.ker (aeval T g))) ∧
      (¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) (f g : ℝ[X]),
        aeval T f * aeval T g = 0 →
          IsCompl (LinearMap.ker (aeval T f)) (LinearMap.ker (aeval T g)))) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (f g a b : K[X]),
      aeval T f * aeval T g = 0 → 1 = a * f + b * g → ∀ v : V,
        v = aeval T a (aeval T f v) + aeval T b (aeval T g v) ∧
        aeval T g (aeval T a (aeval T f v)) = 0 ∧ aeval T f (aeval T b (aeval T g v)) = 0) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V), T ≠ 0 → T * T = 0 →
      aeval T (X : K[X]) * aeval T (X : K[X]) = 0 ∧ LinearMap.ker (aeval T (X : K[X])) ≠ ⊤ ∧
      ¬ IsCompl (LinearMap.ker (aeval T (X : K[X]))) (LinearMap.ker (aeval T (X : K[X])))) ∧
    (shift ≠ 0 ∧ shift * shift = 0 ∧ (X : ℝ[X]) ≠ 2 * X ∧
      LinearMap.ker (aeval shift (2 * X : ℝ[X])) = LinearMap.ker (aeval shift (X : ℝ[X]))) := by
  have hne : (X : ℝ[X]) ≠ 2 * X := fun h => by
    have := congrArg (eval 1) h
    norm_num at this
  have hker : LinearMap.ker (aeval shift (2 * X : ℝ[X])) =
      LinearMap.ker (aeval shift (X : ℝ[X])) := by
    ext v
    simp [LinearMap.mem_ker, two_mul, ← two_smul ℝ]
  obtain ⟨n1, -, n3⟩ := square_zero shift shift_ne_zero shift_mul_shift
  refine ⟨⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun K V _ _ _ T f g a b h0 h1 v => two_parts T f g a b h0 h1 v,
    fun K V _ _ _ T hT h2 => square_zero T hT h2,
    ⟨shift_ne_zero, shift_mul_shift, hne, hker⟩⟩
  · rintro K V _ _ _ T f g h0 ⟨a, b, h1⟩
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
    constructor
    · intro v hf hg
      rw [(two_parts T f g a b h0 h1 v).1, LinearMap.mem_ker.1 hf, LinearMap.mem_ker.1 hg, map_zero,
        map_zero, add_zero]
    · intro v _
      obtain ⟨e, eg, ef⟩ := two_parts T f g a b h0 h1 v
      rw [e, add_comm]
      exact Submodule.add_mem_sup ef eg
  · have := h _ shift X (2 * X) (by rw [mul_comm 2, map_mul, ← mul_assoc, n1, zero_mul]) hne
    rw [hker] at this
    exact n3 this
  · exact n3 (h _ shift X X n1 inferInstance)
  · exact n3 (h _ shift X X n1)

/-! ### When one cannot divide -/

/-- Drill `dev.ring.interpolation.crt.three-theorems/exchange-mod-two`, for every field in which
`1 + 1 = 0`. `U` is the space of all `v` with `Tv = v`, and `W` that of all `v` with `Tv = -v`. Option 0:
`U = W`, of dimension `1`. The options 1, 2 and 3 are false in every such field. In such a field
`-1 = 1`, and no element is a half. Both spaces consist of the vectors `(a, a)`. -/
theorem exchange_mod_two (K : Type*) [Field K] (h2 : (1 + 1 : K) = 0) :
    let T := exchange K
    let U := LinearMap.eqLocus T LinearMap.id
    let W := LinearMap.eqLocus T (-LinearMap.id)
    ((U = W ∧ finrank K U = 1) ∧ ¬ IsCompl U W ∧ ¬ (U = ⊤ ∧ W = ⊥) ∧
      ¬ (finrank K U = 1 ∧ W = ⊥)) ∧
    ((∀ v, v ∈ U ↔ T v = v) ∧ (∀ v, v ∈ W ↔ T v = -v)) ∧
    ((-1 : K) = 1 ∧ (∀ v : K × K, -v = v) ∧ ¬ ∃ h : K, (1 + 1) * h = 1) ∧
    ((∀ v, v ∈ U ↔ ∃ a : K, v = (a, a)) ∧ T (1, 0) ≠ (1, 0)) := by
  intro T U W
  have hneg : ∀ a : K, -a = a := fun a => by linear_combination -a * h2
  have hnegv : ∀ v : K × K, -v = v := fun v => Prod.ext (hneg _) (hneg _)
  have hUW : U = W := by
    ext v
    change T v = v ↔ T v = -v
    rw [hnegv]
  have hU : ∀ v, v ∈ U ↔ ∃ a : K, v = (a, a) := by
    rintro ⟨a, b⟩
    change (b, a) = (a, b) ↔ _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, -⟩; exact ⟨_, rfl, rfl⟩
    · rintro ⟨c, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  have dU : finrank K U = 1 := by
    have : U = Submodule.span K {((1, 1) : K × K)} := by
      ext v
      rw [hU, Submodule.mem_span_singleton]
      simp [eq_comm]
    rw [this, finrank_span_singleton (by simp)]
  have hbot : W ≠ ⊥ := fun h => by
    rw [hUW, h, finrank_bot] at dU
    exact zero_ne_one dU
  refine ⟨⟨⟨hUW, dU⟩, fun h => ?_, fun h => hbot h.2, fun h => hbot h.2⟩,
    ⟨fun v => Iff.rfl, fun v => Iff.rfl⟩, ⟨hneg 1, hnegv, ?_⟩, hU, ?_⟩
  · have := h.inf_eq_bot
    rw [hUW, inf_idem] at this
    exact hbot this
  · rintro ⟨h, hh⟩
    rw [h2, zero_mul] at hh
    exact zero_ne_one hh
  · intro h
    exact zero_ne_one (congrArg Prod.fst h)

/-! ### Under another name -/

/-- Drill `dev.ring.interpolation.crt.three-theorems/always-solvable`. The prescribed last two digits are
`t` and `u`, from `0` to `9`, and the prescribed remainder `r` is one that can occur, from `0` to `14` or
from `0` to `6`.
Option 0 is not always solvable: a number with the last digit `1` is not divisible by `5`, and so does not
leave `0` by `15`. Option 1 always is. Option 2 always is, and so for any two different rational points.
Option 3 is not: a polynomial in `x²` has the same value at `1` and at `-1`.
The last two digits are the remainder modulo `100`, which is coprime to `7` and not to `15`. -/
theorem always_solvable :
    ((¬ ∀ t u r : ℕ, t < 10 → u < 10 → r < 15 →
        ∃ n : ℕ, 0 < n ∧ n / 10 % 10 = t ∧ n % 10 = u ∧ n % 15 = r) ∧
      (∀ t u r : ℕ, t < 10 → u < 10 → r < 7 →
        ∃ n : ℕ, 0 < n ∧ n / 10 % 10 = t ∧ n % 10 = u ∧ n % 7 = r) ∧
      (∀ r s : ℚ, ∃ p : ℚ[X], p.eval 1 = r ∧ p.eval (-1) = s) ∧
      (¬ ∀ r s : ℚ, ∃ q : ℚ[X], (q.comp (X ^ 2)).eval 1 = r ∧ (q.comp (X ^ 2)).eval (-1) = s)) ∧
    (∀ n t u : ℕ, t < 10 → u < 10 → ((n / 10 % 10 = t ∧ n % 10 = u) ↔ n % 100 = 10 * t + u)) ∧
    (Nat.Coprime 100 7 ∧ ¬ Nat.Coprime 100 15 ∧ ∀ n : ℕ, n % 10 = 1 → ¬ 5 ∣ n ∧ ¬ 15 ∣ n) ∧
    (∀ a b r s : ℚ, a ≠ b → ∃ p : ℚ[X], p.eval a = r ∧ p.eval b = s) ∧
    (∀ q : ℚ[X], (q.comp (X ^ 2)).eval 1 = (q.comp (X ^ 2)).eval (-1)) := by
  have two : ∀ a b r s : ℚ, a ≠ b → ∃ p : ℚ[X], p.eval a = r ∧ p.eval b = s := by
    intro a b r s h
    have h' : a - b ≠ 0 := sub_ne_zero.2 h
    refine ⟨C r + C ((s - r) / (b - a)) * (X - C a), by simp, ?_⟩
    have h'' : b - a ≠ 0 := sub_ne_zero.2 h.symm
    simp [div_mul_cancel₀ _ h'']
  have even : ∀ q : ℚ[X], (q.comp (X ^ 2)).eval 1 = (q.comp (X ^ 2)).eval (-1) := by
    intro q; simp [eval_comp]
  refine ⟨⟨fun h => ?_, fun t u r ht hu hr => ?_, fun r s => two 1 (-1) r s (by norm_num),
    fun h => ?_⟩, fun n t u ht hu => by omega, ⟨by norm_num, by norm_num, fun n hn => by omega⟩,
    two, even⟩
  · obtain ⟨n, -, -, h1, h2⟩ := h 0 1 0 (by norm_num) (by norm_num) (by norm_num)
    omega
  · obtain ⟨n, h1, h2⟩ := Nat.chineseRemainder (show Nat.Coprime 100 7 by norm_num) (10 * t + u) r
    unfold Nat.ModEq at h1 h2
    exact ⟨n + 700, by omega, by omega, by omega, by omega⟩
  · obtain ⟨q, h0, h1⟩ := h 0 1
    rw [even, h1] at h0
    exact one_ne_zero h0

end Arche.Drills.Items.ThreeTheorems
