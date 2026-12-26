import Arche.Lessons.Next.N14Ergodic.Triangle

/-! `x.ana.orbit-means.three-terms.solution`: the rule with three parents. That linearly independent
polynomials give independent coins is step 1 of `Triangle`, which the prose cites. -/

open MeasureTheory ProbabilityTheory Set
open LaurentPolynomial (T)
open scoped ENNReal

noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.ThreeTerms
open Triangle (K V val Coins row High Low)

/-- The rule `c(i,j+1) = c(i-1,j) + c(i,j) + c(i+1,j)`, beginning with the row `x`. -/
def cell (x : ℤ → K) : ℤ → ℕ → K
  | i, 0 => x i
  | i, j + 1 => cell x (i - 1) j + cell x i j + cell x (i + 1) j

/-- `q = u⁻¹ + 1 + u`. -/
def q : V := T (-1) + 1 + T 1

/-- The polynomial `u^i q^j`. -/
def poly (i : ℤ) (j : ℕ) : V := T i * q ^ j

/-! ### Step 1 -/

lemma poly_succ (i : ℤ) (j : ℕ) :
    poly i (j + 1) = poly (i - 1) j + poly i j + poly (i + 1) j := by
  simp only [poly, pow_succ, sub_eq_add_neg i 1, LaurentPolynomial.T_add]
  nth_rewrite 2 [q]
  ring

theorem cell_eq (x : ℤ → K) (i : ℤ) (j : ℕ) : cell x i j = val x (poly i j) := by
  induction j generalizing i with
  | zero => simp [cell, poly, Triangle.val_T]
  | succ j ih => rw [cell, ih, ih, ih, poly_succ, map_add, map_add]

/-! ### Step 2 -/

lemma coeff_q_mul (k : ℤ) (r : V) :
    (q * r).coeff k = r.coeff (k + 1) + r.coeff k + r.coeff (k - 1) := by
  rw [q, add_mul, add_mul, one_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    add_apply, add_apply, Triangle.coeff_T_mul, Triangle.coeff_T_mul, sub_neg_eq_add]

lemma one_coeff (k : ℤ) : (1 : V).coeff k = if k = 0 then 1 else 0 := by
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]

/-- The highest exponent of `u^i q^j` is `i + j`. -/
lemma high (i : ℤ) (j : ℕ) : High (poly i j) (i + j) := by
  have e (j : ℕ) : High (q ^ j) j := by
    induction j with
    | zero => exact ⟨by simp, fun k hk => by simp at hk; simp [one_coeff, hk.ne']⟩
    | succ j ih =>
      rw [pow_succ']
      refine ⟨?_, fun k hk => ?_⟩
      · rw [coeff_q_mul, ih.2 _ (by push_cast; omega), ih.2 _ (by push_cast; omega), add_zero,
          zero_add]
        convert ih.1 using 2; push_cast; ring
      · push_cast at hk
        rw [coeff_q_mul, ih.2 _ (by omega), ih.2 _ (by omega), ih.2 _ (by omega), add_zero,
          add_zero]
  have h := (e j).T_mul i
  rw [add_comm] at h
  exact h

/-- The lowest exponent of `u^i q^j` is `i - j`. -/
lemma low (i : ℤ) (j : ℕ) : Low (poly i j) (i - j) := by
  have e (j : ℕ) : Low (q ^ j) (-j) := by
    induction j with
    | zero => exact ⟨by simp, fun k hk => by simp at hk; simp [one_coeff, hk.ne]⟩
    | succ j ih =>
      rw [pow_succ']
      refine ⟨?_, fun k hk => ?_⟩
      · rw [coeff_q_mul, ih.2 (-((j + 1 : ℕ) : ℤ)) (by push_cast; omega),
          ih.2 (-((j + 1 : ℕ) : ℤ) - 1) (by push_cast; omega), add_zero, add_zero]
        convert ih.1 using 2; push_cast; ring
      · push_cast at hk
        rw [coeff_q_mul, ih.2 _ (by omega), ih.2 _ (by omega), ih.2 _ (by omega), add_zero,
          add_zero]
  have h := (e j).T_mul i
  rw [neg_add_eq_sub] at h
  exact h

lemma poly_ne_zero (i : ℤ) (j : ℕ) : poly i j ≠ 0 := fun h => (high i j).1 (by simp [h])

/-- The two exponents determine `i` and `j`. -/
lemma poly_injective {i k : ℤ} {j l : ℕ} (h : poly i j = poly k l) : i = k ∧ j = l := by
  have h1 := (high i j).unique (h ▸ high k l)
  have h2 := (low i j).unique (h ▸ low k l)
  omega

/-- Over the field with two elements two different members that are not `0` are linearly
independent. -/
lemma pair_independent {r s : V} (hr : r ≠ 0) (hs : s ≠ 0) (h : r ≠ s) :
    LinearIndependent K ![r, s] := by
  have two : CharP V 2 := charP_of_injective_algebraMap (algebraMap K V).injective 2
  have bit : ∀ a : K, a = 0 ∨ a = 1 := by decide
  rw [LinearIndependent.pair_iff]
  intro a b hab
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact absurd (by simpa using hab) hs
  · exact absurd (by simpa using hab) hr
  · exact absurd (CharTwo.add_eq_zero.1 (by simpa using hab)) h

/-! ### Step 3 -/

lemma q_pow (n : ℕ) : q ^ 2 ^ n = T (-2 ^ n) + 1 + T (2 ^ n) := by
  induction n with
  | zero => simp [q]
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, Triangle.sq_add, Triangle.sq_add, one_pow, LaurentPolynomial.T_pow,
      LaurentPolynomial.T_pow]
    congr 3 <;> · push_cast; ring

lemma poly_four (n : ℕ) (i : ℤ) (j : ℕ) :
    poly i (j + 2 ^ n) = poly (i - 2 ^ n) j + poly i j + poly (i + 2 ^ n) j := by
  simp only [poly, pow_add, q_pow, sub_eq_add_neg, LaurentPolynomial.T_add]; ring

/-- The polynomials of one row are linearly independent, because the `u^k` are. -/
lemma row_independent (j : ℕ) : LinearIndependent K fun i => poly i j := by
  have h : LinearIndependent K (fun i : ℤ => (T i : V)) := by
    simpa [Triangle.poly] using Triangle.row_independent 0
  have := Triangle.mul_independent h (m := q ^ j) (by simpa [poly] using poly_ne_zero 0 j)
  simpa only [poly, mul_comm] using this

/-- The four cells of part (c). -/
def four (n : ℕ) (i : ℤ) (j : ℕ) : Fin 4 → ℤ × ℕ :=
  ![(i, j + 2 ^ n), (i - 2 ^ n, j), (i, j), (i + 2 ^ n, j)]

/-- x.ana.orbit-means.three-terms.solution. (a) The polynomial `u^i q^j` with `q = u⁻¹ + 1 + u`
belongs to the cell `(i,j)`. (b) Two different cells are independent. (c) Of the four cells
`(i, j + 2^n)`, `(i - 2^n, j)`, `(i, j)`, `(i + 2^n, j)` the first is always the sum of the others,
any two differ by at least `2^n` in one coordinate, and the chance that all are `0` is `1/8`. For
four independent fair cells it would be `(1/2)^4 = 1/16`. -/
theorem three_terms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → K} (hX : Coins P X) :
    (∀ (x : ℤ → K) (i : ℤ) (j : ℕ), cell x i j = val x (T i * (T (-1) + 1 + T 1) ^ j)) ∧
    (∀ c d : ℤ × ℕ, c ≠ d →
      IndepFun (fun ω => cell (row X ω) c.1 c.2) (fun ω => cell (row X ω) d.1 d.2) P) ∧
    ∀ (n : ℕ) (i : ℤ) (j : ℕ),
      (∀ x : ℤ → K, cell x i (j + 2 ^ n) =
        cell x (i - 2 ^ n) j + cell x i j + cell x (i + 2 ^ n) j) ∧
      (∀ a b, a ≠ b → 2 ^ n ≤ |(four n i j a).1 - (four n i j b).1| ∨
        2 ^ n ≤ |((four n i j a).2 : ℤ) - (four n i j b).2|) ∧
      P {ω | ∀ a, cell (row X ω) (four n i j a).1 (four n i j a).2 = 0} = 1 / 8 ∧
      (1 / 2 : ℝ≥0∞) ^ 4 = 1 / 16 := by
  refine ⟨cell_eq, fun c d hcd => ?_, fun n i j => ?_⟩
  · have hne : poly c.1 c.2 ≠ poly d.1 d.2 := fun h =>
      hcd (Prod.ext (poly_injective h).1 (poly_injective h).2)
    have h := (Triangle.independent hX (pair_independent (poly_ne_zero _ _) (poly_ne_zero _ _)
      hne)).indepFun (i := 0) (j := 1) (by decide)
    simpa only [cell_eq, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have pos : (0 : ℤ) < 2 ^ n := by positivity
  have sum (x : ℤ → K) : cell x i (j + 2 ^ n) =
      cell x (i - 2 ^ n) j + cell x i j + cell x (i + 2 ^ n) j := by
    rw [cell_eq, poly_four, map_add, map_add, ← cell_eq, ← cell_eq, ← cell_eq]
  refine ⟨sum, fun a b hab => ?_, ?_, ?_⟩
  · generalize hN : (2 : ℤ) ^ n = N at pos
    have hN' : ((2 ^ n : ℕ) : ℤ) = N := by push_cast; exact hN
    fin_cases a <;> fin_cases b <;> simp [four, hN, le_abs] at hab ⊢ <;> omega
  · have inj : Function.Injective ![i - 2 ^ n, i, i + 2 ^ n] := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
    have h := Triangle.uniform hX ((row_independent j).comp _ inj) 0
    have e : {ω | ∀ a, cell (row X ω) (four n i j a).1 (four n i j a).2 = 0} =
        {ω | ∀ a, val (row X ω) (((fun i => poly i j) ∘ ![i - 2 ^ n, i, i + 2 ^ n]) a) =
          (0 : Fin 3 → K) a} := by
      ext ω
      simp only [mem_ofPred_eq, Fin.forall_fin_succ, four, ← cell_eq, Function.comp_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply, sum,
        IsEmpty.forall_iff, and_true]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro ⟨h1, h2, h3⟩; exact ⟨by rw [h1, h2, h3, add_zero, add_zero], h1, h2, h3⟩
    rw [e, h, Fintype.card_fin, one_div, one_div, ← ENNReal.inv_pow]
    norm_num
  · rw [one_div, one_div, ← ENNReal.inv_pow]
    norm_num

end Arche.Lessons.Next.N14Ergodic.ThreeTerms
