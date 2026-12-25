import Arche.Lessons.Counting.Catalan

set_option autoImplicit false

open PowerSeries Finset

namespace Arche.Developments.SameCut.Claim2

/-!
Certificate for the claim `m2` of `dev.comb.paths.objects.same-cut`, stated in the sections
"One equation" and "The first mistake".

`ℚ⟦X⟧` is the ring of power series over the rational numbers. `Ring.choose x k` is the binomial
coefficient `x (x - 1) ⋯ (x - k + 1) / k!`; the certificate says so for `x = 1/2`. `catalan` is
Mathlib's sequence with `catalan 0 = 1` and
`catalan (n + 1) = ∑ catalan i * catalan (n - i)`.
-/

/-- The binomial series `∑ binom(1/2, k) X ^ k`. -/
noncomputable def half : ℚ⟦X⟧ := PowerSeries.mk fun k => Ring.choose (1 / 2 : ℚ) k

/-- A series with a constant term other than `0` is not `0`. -/
lemma ne_zero_of_constant {S : ℚ⟦X⟧} (h : constantCoeff S ≠ 0) : S ≠ 0 := by
  rintro rfl
  exact h (map_zero _)

/-- `S ^ 2 = T ^ 2` gives `(S - T) (S + T) = 0`, and `S + T` begins with `2`. -/
lemma root_unique (S T : ℚ⟦X⟧) (hS : constantCoeff S = 1) (hT : constantCoeff T = 1)
    (h : S ^ 2 = T ^ 2) : S = T := by
  have prod : (S - T) * (S + T) = 0 := by linear_combination h
  have ne : S + T ≠ 0 := ne_zero_of_constant (by rw [map_add, hS, hT]; norm_num)
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right ne)

/-- The series of the Catalan numbers satisfies the equation, by their recursion. -/
lemma catalan_series :
    (PowerSeries.mk fun n => (catalan n : ℚ)) =
      1 + X * (PowerSeries.mk fun n => (catalan n : ℚ)) ^ 2 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add, coeff_succ_X_mul, sq, coeff_mul, coeff_mk, catalan_succ']
    simp [coeff_one]

/-- Two solutions `C`, `D` satisfy `(C - D) (1 - X (C + D)) = 0`. -/
lemma solution_unique (C D : ℚ⟦X⟧) (hC : C = 1 + X * C ^ 2) (hD : D = 1 + X * D ^ 2) :
    C = D := by
  have prod : (C - D) * (1 - X * (C + D)) = 0 := by linear_combination hC - hD
  have ne : 1 - X * (C + D) ≠ 0 := ne_zero_of_constant (by simp)
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right ne)

/-- Completing the square. -/
lemma square (C : ℚ⟦X⟧) (hC : C = 1 + X * C ^ 2) : (1 - 2 * X * C) ^ 2 = 1 - 4 * X := by
  linear_combination (-4 * X) * hC

/-- The square of the binomial series, by Vandermonde's identity at `r = s = 1/2`. -/
lemma half_sq : half ^ 2 = 1 + X := by
  ext n
  rw [sq, coeff_mul]
  simp only [half, coeff_mk]
  rw [← Ring.add_choose_eq n (Commute.all _ _),
    show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, Ring.choose_natCast]
  rcases n with _ | _ | n
  · simp
  · simp [coeff_one]
  · simp [coeff_one, coeff_X, Nat.choose_eq_zero_of_lt (by omega : 1 < n + 1 + 1)]

/-- `binom(1/2, k)` is the product `1/2 (1/2 - 1) ⋯ (1/2 - k + 1)` divided by `k!`. -/
lemma choose_half (k : ℕ) :
    Ring.choose (1 / 2 : ℚ) k = (∏ i ∈ range k, (1 / 2 - (i : ℚ))) / k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have recu := Ring.choose_smul_choose (1 / 2 : ℚ) (Nat.le_succ k)
    rw [Nat.choose_succ_self_right, show k.succ - k = 1 by omega, Ring.choose_one_right,
      nsmul_eq_mul, ih] at recu
    rw [prod_range_succ, Nat.factorial_succ]
    have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
    have h2 : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast at recu ⊢
    rw [Nat.succ_eq_add_one] at recu
    field_simp at recu ⊢
    linear_combination recu

/-- The coefficient of the solution, by comparison with the binomial series at `-4X`. -/
lemma coefficient (C : ℚ⟦X⟧) (hC : C = 1 + X * C ^ 2) (n : ℕ) :
    coeff n C = -(1 / 2) * Ring.choose (1 / 2 : ℚ) (n + 1) * (-4) ^ (n + 1) := by
  have e : 1 - 2 * X * C = Lessons.Counting.Catalan.rootSeries := by
    apply root_unique
    · simp
    · simp [Lessons.Counting.Catalan.rootSeries]
    · rw [square C hC, sq, Lessons.Counting.Catalan.rootSq]
      ring
  have e' := congrArg (coeff (n + 1)) e
  rw [show 1 - 2 * X * C = 1 - X * (C + C) by ring, map_sub, coeff_succ_X_mul, map_add,
    coeff_one, ite_eq_right (Nat.succ_ne_zero n), Lessons.Counting.Catalan.rootSeries,
    coeff_mk] at e'
  linear_combination (-1 / 2 : ℚ) * e'

/-- The quotient of factorials is a difference of two binomial coefficients. -/
lemma difference (n : ℕ) :
    ((2 * n).factorial : ℚ) / (n.factorial * (n + 1).factorial) =
      ((2 * n).choose n : ℚ) - ((2 * n).choose (n + 1) : ℚ) := by
  have a := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at a
  have b := Nat.choose_succ_right_eq (2 * n) n
  rw [show 2 * n - n = n by omega] at b
  have a' : ((2 * n).choose n : ℚ) * n.factorial * n.factorial = (2 * n).factorial := by
    exact_mod_cast a
  have b' : ((2 * n).choose (n + 1) : ℚ) * (n + 1) = (2 * n).choose n * n := by exact_mod_cast b
  have h1 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [← a', Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination b'

/-- The claim `m2`. -/
theorem certificate :
    -- two series with the constant term 1 and the same square are equal
    (∀ S T : ℚ⟦X⟧, constantCoeff S = 1 → constantCoeff T = 1 → S ^ 2 = T ^ 2 → S = T) ∧
    -- there is exactly one series with C = 1 + X C²
    (∃! C : ℚ⟦X⟧, C = 1 + X * C ^ 2) ∧
    -- the meaning of binom(1/2, k), and the square of the binomial series
    (∀ k : ℕ, Ring.choose (1 / 2 : ℚ) k =
      (∏ i ∈ range k, (1 / 2 - (i : ℚ))) / k.factorial) ∧
    (PowerSeries.mk fun k => Ring.choose (1 / 2 : ℚ) k) ^ 2 = 1 + X ∧
    -- for this one series C:
    (∀ C : ℚ⟦X⟧, C = 1 + X * C ^ 2 →
      -- the square is completed
      (1 - 2 * X * C) ^ 2 = 1 - 4 * X ∧
      -- its coefficients are the numbers of the recursion, and have the three closed forms
      ∀ n : ℕ,
        coeff n C = (catalan n : ℚ) ∧
        coeff n C = -(1 / 2) * Ring.choose (1 / 2 : ℚ) (n + 1) * (-4) ^ (n + 1) ∧
        coeff n C = ((2 * n).factorial : ℚ) / (n.factorial * (n + 1).factorial) ∧
        coeff n C = ((2 * n).choose n : ℚ) - ((2 * n).choose (n + 1) : ℚ)) := by
  refine ⟨root_unique, ⟨_, catalan_series, fun D hD => solution_unique D _ hD catalan_series⟩,
    choose_half, half_sq, fun C hC => ⟨square C hC, fun n => ?_⟩⟩
  have fact : coeff n C = ((2 * n).factorial : ℚ) / (n.factorial * (n + 1).factorial) := by
    rw [coefficient C hC n, eq_div_iff (by positivity), ← Lessons.Counting.Catalan.factorials n]
    ring
  refine ⟨?_, coefficient C hC n, fact, fact.trans (difference n)⟩
  rw [solution_unique C _ hC catalan_series, coeff_mk]

end Arche.Developments.SameCut.Claim2
