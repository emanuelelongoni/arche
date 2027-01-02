import Arche.Lessons.Next.N3Finite.SharedA
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.Real.Irrational

/-!
# Two square roots modulo 5 and two cubics modulo 2
-/

namespace Arche.Lessons.Next.N3Finite.TwentyFive

open Polynomial IntermediateField Arche.Lessons.Next.N3Finite.SharedA

instance five_prime : Fact (Nat.Prime 5) := ⟨by norm_num⟩

section Squares

/-- `𝔽₅(r)` with `r ^ 2 = 2`. -/
abbrev K : Type := AdjoinRoot (X ^ 2 - 2 : (ZMod 5)[X])

/-- `𝔽₅(s)` with `s ^ 2 = 3`. -/
abbrev K' : Type := AdjoinRoot (X ^ 2 - 3 : (ZMod 5)[X])

/-- The root of `X ^ 2 - 2`. -/
noncomputable abbrev r : K := AdjoinRoot.root _

/-- The root of `X ^ 2 - 3`. -/
noncomputable abbrev s : K' := AdjoinRoot.root _

lemma squares : ∀ x : ZMod 5, x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 := by decide

lemma deg : (X ^ 2 - 2 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!

lemma deg' : (X ^ 2 - 3 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!

lemma irreducible_two : Irreducible (X ^ 2 - 2 : (ZMod 5)[X]) := by
  refine irreducible_of_no_root (by rw [deg]) (by rw [deg]; norm_num) fun x => ?_
  simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
  rcases squares x with h | h | h <;> rw [h] <;> decide

lemma irreducible_three : Irreducible (X ^ 2 - 3 : (ZMod 5)[X]) := by
  refine irreducible_of_no_root (by rw [deg']) (by rw [deg']; norm_num) fun x => ?_
  simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
  rcases squares x with h | h | h <;> rw [h] <;> decide

lemma r_sq : r ^ 2 = 2 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - 2 : (ZMod 5)[X])
  simp only [eval₂_sub, eval₂_X_pow, eval₂_ofNat] at h
  exact sub_eq_zero.mp h

lemma eight_eq : (8 : K) = 3 := by
  have := congrArg (AdjoinRoot.of (X ^ 2 - 2 : (ZMod 5)[X])) (show (8 : ZMod 5) = 3 by decide)
  simpa only [map_ofNat] using this

/-- `(2r) ^ 2 = 4 r ^ 2 = 8 = 3`. -/
lemma root_of_three : (2 * r) ^ 2 = 4 * r ^ 2 ∧ 4 * r ^ 2 = 8 ∧ (8 : K) = 3 :=
  ⟨by ring, by rw [r_sq]; norm_num, eight_eq⟩

lemma double : (2 * r) ^ 2 = 3 := root_of_three.1.trans (root_of_three.2.1.trans root_of_three.2.2)

/-- `a + b s ↦ a + 2 b r` is an isomorphism. -/
lemma same_field : ∃ e : K' ≃+* K, ∀ a b : ZMod 5,
    e (AdjoinRoot.of _ a + AdjoinRoot.of _ b * s) =
      AdjoinRoot.of _ a + 2 * AdjoinRoot.of _ b * r := by
  obtain ⟨e, he, -⟩ := iso irreducible_three irreducible_two (deg'.trans deg.symm) (2 * r) (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_ofNat]; rw [double, sub_self])
  refine ⟨e, fun a b => ?_⟩
  rw [map_add, map_mul, fixes, fixes, he]
  ring

end Squares

section Rational

/-- The elements of `ℚ(√2)` are the `a + b √2`. -/
lemma form (x : ℝ) (hx : x ∈ ℚ⟮√2⟯) : ∃ a b : ℚ, x = a + b * √2 := by
  have two : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have alg : IsAlgebraic ℚ (√2) := ⟨X ^ 2 - C 2, X_pow_sub_C_ne_zero (by norm_num) _, by
    simp [sq, two]⟩
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic alg] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, 1, by rw [Set.mem_singleton_iff.mp hx]; simp⟩
  | algebraMap c => exact ⟨c, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a * c + 2 * b * d, a * d + b * c, by push_cast; linear_combination (b * d : ℝ) * two⟩

lemma no_three (a : ℚ) : a ^ 2 ≠ 3 := fun h => by
  have h' : (3 : ℝ) = (a : ℝ) ^ 2 := by exact_mod_cast h.symm
  refine (Nat.prime_three.irrational_sqrt) ⟨|a|, ?_⟩
  rw [Nat.cast_ofNat, h', Real.sqrt_sq_eq_abs, Rat.cast_abs]

lemma no_six (b : ℚ) : 2 * b ^ 2 ≠ 3 := fun h => by
  have h' : (6 : ℝ) = ((2 * b : ℚ) : ℝ) ^ 2 := by
    have : (2 * b) ^ 2 = 6 := by linear_combination 2 * h
    exact_mod_cast this.symm
  refine (irrational_sqrt_ofNat_iff (n := 6)).mpr ?_ ⟨|2 * b|, ?_⟩
  · rintro ⟨k, hk⟩
    have hk' : 6 = k * k := hk
    have : k < 3 := by nlinarith
    interval_cases k <;> omega
  · rw [show (OfNat.ofNat 6 : ℝ) = 6 from rfl, h', Real.sqrt_sq_eq_abs, Rat.cast_abs]

/-- From `(a + b √2) ^ 2 = 3` one gets `a b = 0`. -/
lemma product_zero (a b : ℚ) (h : ((a : ℝ) + b * √2) ^ 2 = 3) : a * b = 0 := by
  by_contra hab
  have two : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hab' : (2 * a * b : ℝ) ≠ 0 := by
    have : 2 * a * b ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hab
    exact_mod_cast this
  refine irrational_sqrt_two ⟨(3 - a ^ 2 - 2 * b ^ 2) / (2 * a * b), ?_⟩
  push_cast
  rw [div_eq_iff hab']
  linear_combination -h + (b : ℝ) ^ 2 * two

/-- `3` is not a square in `ℚ(√2)`. -/
lemma not_square (x : ℚ⟮√2⟯) : x ^ 2 ≠ 3 := fun h => by
  obtain ⟨a, b, hx⟩ := form x x.2
  have h' : ((a : ℝ) + b * √2) ^ 2 = 3 := by
    rw [← hx]; exact congrArg Subtype.val h
  have two : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases mul_eq_zero.mp (product_zero a b h') with h0 | h0
  · refine no_six b ?_
    rw [h0, Rat.cast_zero, zero_add, mul_pow, two] at h'
    have : (b : ℝ) ^ 2 * 2 = 3 := h'
    have : b ^ 2 * 2 = 3 := by exact_mod_cast this
    linarith
  · refine no_three a ?_
    rw [h0, Rat.cast_zero, zero_mul, add_zero] at h'
    exact_mod_cast h'

lemma not_isomorphic : IsEmpty (ℚ⟮√2⟯ ≃+* ℚ⟮√3⟯) := ⟨fun e => by
  let t : ℚ⟮√3⟯ := ⟨√3, mem_adjoin_simple_self ℚ _⟩
  have ht : t ^ 2 = 3 := Subtype.ext (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  exact not_square (e.symm t) (by rw [← map_pow, ht, map_ofNat])⟩

end Rational

section Eight

lemma degf : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!

lemma degg : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!

lemma no_root : ∀ x : ZMod 2, x ^ 3 + x + 1 ≠ 0 ∧ x ^ 3 + x ^ 2 + 1 ≠ 0 := by decide

lemma irreducible_f : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) :=
  irreducible_of_no_root (by rw [degf]; norm_num) (by rw [degf]) fun x => by
    simpa using (no_root x).1

lemma irreducible_g : Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) :=
  irreducible_of_no_root (by rw [degg]; norm_num) (by rw [degg]) fun x => by
    simpa using (no_root x).2

/-- The calculation with `a + 1`, in every commutative ring with `2 = 0`. -/
lemma shift {A : Type*} [CommRing A] (h2 : (2 : A) = 0) (a : A) (ha : a ^ 3 + a + 1 = 0) :
    (a + 1) ^ 3 + (a + 1) ^ 2 + 1 = (a ^ 3 + a ^ 2 + a + 1) + (a ^ 2 + 1) + 1 ∧
    (a ^ 3 + a ^ 2 + a + 1) + (a ^ 2 + 1) + 1 = a ^ 3 + a + 1 ∧
    (a + 1) ^ 3 + (a + 1) ^ 2 + 1 = 0 := by
  have one : (a + 1) ^ 3 + (a + 1) ^ 2 + 1 = (a ^ 3 + a ^ 2 + a + 1) + (a ^ 2 + 1) + 1 := by
    linear_combination (a ^ 2 + 2 * a) * h2
  have two : (a ^ 3 + a ^ 2 + a + 1) + (a ^ 2 + 1) + 1 = a ^ 3 + a + 1 := by
    linear_combination (a ^ 2 + 1) * h2
  exact ⟨one, two, one.trans (two.trans ha)⟩

lemma two_zero {A : Type*} [Ring A] (φ : ZMod 2 →+* A) : (2 : A) = 0 := by
  have := congrArg φ (show (2 : ZMod 2) = 0 by decide)
  simpa only [map_ofNat, map_zero] using this

lemma root_f : (AdjoinRoot.root (X ^ 3 + X + 1 : (ZMod 2)[X])) ^ 3 + AdjoinRoot.root _ + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 3 + X + 1 : (ZMod 2)[X])
  simpa only [eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] using h

end Eight

/-- `fld.power.eg-twenty-five`. The fields with `25` elements, the contrast with the rational numbers,
and the two cubics modulo `2`. -/
theorem example_twenty_five :
    -- the squares modulo `5` are `0, 1, 4`, and both polynomials are irreducible
    (((Set.range fun x : ZMod 5 => x ^ 2) = {0, 1, 4}) ∧
      Irreducible (X ^ 2 - 2 : (ZMod 5)[X]) ∧ Irreducible (X ^ 2 - 3 : (ZMod 5)[X])) ∧
    -- `𝔽₅(r)` is a field with the `25` elements `a + b r`
    (IsField K ∧ r ^ 2 = 2 ∧ Nat.card K = 25 ∧
      ∀ x : K, ∃! c : ZMod 5 × ZMod 5, x = AdjoinRoot.of _ c.1 + AdjoinRoot.of _ c.2 * r) ∧
    -- `± 2r` are the square roots of `3`
    (((2 * r) ^ 2 = 4 * r ^ 2 ∧ 4 * r ^ 2 = 8 ∧ (8 : K) = 3) ∧ (-(2 * r)) ^ 2 = 3) ∧
    -- `a + b s ↦ a + 2 b r` is an isomorphism
    (s ^ 2 = 3 ∧ ∃ e : K' ≃+* K, ∀ a b : ZMod 5,
      e (AdjoinRoot.of _ a + AdjoinRoot.of _ b * s) =
        AdjoinRoot.of _ a + 2 * AdjoinRoot.of _ b * r) ∧
    -- over the rational numbers this fails
    (IsEmpty (ℚ⟮√2⟯ ≃+* ℚ⟮√3⟯) ∧ (∀ x : ℚ⟮√2⟯, x ^ 2 ≠ 3) ∧
      (∀ a b : ℚ, ((a : ℝ) + b * √2) ^ 2 = 3 → a * b = 0) ∧
      (∀ a : ℚ, a ^ 2 ≠ 3) ∧ ∀ b : ℚ, 2 * b ^ 2 ≠ 3) ∧
    -- modulo `2` both cubics have no root and are irreducible
    ((∀ x : ZMod 2, x ^ 3 + x + 1 ≠ 0 ∧ x ^ 3 + x ^ 2 + 1 ≠ 0) ∧
      Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) ∧ Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])) ∧
    -- in a field with `8` elements, `a + 1` is a root of the second if `a` is a root of the first
    (∀ (L : Type*) [Field L], Nat.card L = 8 → ∀ a : L, a ^ 3 + a + 1 = 0 →
      (a + 1) ^ 3 + (a + 1) ^ 2 + 1 = (a ^ 3 + a ^ 2 + a + 1) + (a ^ 2 + 1) + 1 ∧
      (a ^ 3 + a ^ 2 + a + 1) + (a ^ 2 + 1) + 1 = a ^ 3 + a + 1 ∧
      (a + 1) ^ 3 + (a + 1) ^ 2 + 1 = 0) ∧
    -- both cubics lead to the same field, and it has `8` elements
    (Nat.card (AdjoinRoot (X ^ 3 + X + 1 : (ZMod 2)[X])) = 8 ∧
      Nat.card (AdjoinRoot (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])) = 8 ∧
      ∃ e : AdjoinRoot (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ≃+*
          AdjoinRoot (X ^ 3 + X + 1 : (ZMod 2)[X]),
        e (AdjoinRoot.root _) = AdjoinRoot.root _ + 1) := by
  have : Fact (Irreducible (X ^ 2 - 2 : (ZMod 5)[X])) := ⟨irreducible_two⟩
  refine ⟨⟨?_, irreducible_two, irreducible_three⟩,
    ⟨Field.toIsField K, r_sq, by rw [card irreducible_two, deg]; norm_num, coordinates deg⟩,
    ⟨root_of_three, by rw [neg_sq, double]⟩, ⟨?_, same_field⟩,
    ⟨not_isomorphic, not_square, product_zero, no_three, no_six⟩,
    ⟨no_root, irreducible_f, irreducible_g⟩, fun L _ hL a ha => shift ?_ a ha,
    by rw [card irreducible_f, degf]; norm_num, by rw [card irreducible_g, degg]; norm_num, ?_⟩
  · ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  · have h := AdjoinRoot.eval₂_root (X ^ 2 - 3 : (ZMod 5)[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_ofNat] at h
    exact sub_eq_zero.mp h
  · -- eight times `1` is `0`, so `2 ^ 3 = 0`
    have h : ((Nat.card L : ℕ) : L) = 0 := by
      have := Nat.finite_of_card_ne_zero (hL ▸ (by norm_num : (8 : ℕ) ≠ 0))
      have := Fintype.ofFinite L
      rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
    rw [hL] at h
    exact eq_zero_of_pow_eq_zero (n := 3) (by norm_num; exact_mod_cast h)
  · obtain ⟨e, he, -⟩ := iso irreducible_g irreducible_f (degg.trans degf.symm)
      (AdjoinRoot.root _ + 1) (by
        simp only [eval₂_add, eval₂_X_pow, eval₂_one]
        exact (shift (two_zero (AdjoinRoot.of _)) _ root_f).2.2)
    exact ⟨e, he⟩

end Arche.Lessons.Next.N3Finite.TwentyFive
