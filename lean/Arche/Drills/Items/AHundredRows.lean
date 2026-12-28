import Arche.Lessons.Next.N1Cancel.Rectangular
import Arche.Lessons.Next.N1Cancel.SameKernels
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Arche.Drills.Items.AHundredRows

/-!
Certificates for the drills of
`library/drills/dev.ring.cancel.rectangular.a-hundred-rows.yaml`.

Rings are not assumed commutative. Rows and columns are counted from `0` here, so row `1` of a drill
is row `0`. A column is a matrix with one column, and a row is a matrix with one row. The product of
a row and a column is a `1` by `1` matrix, and its entry is the number of which the drills speak.
-/

open Matrix

/-! ### A column times a row -/

/-- The matrix with all entries `1`, with ten rows and ten columns. The drill calls it `J`. -/
def ones (K : Type*) [Field K] : Matrix (Fin 10) (Fin 10) K := of fun _ _ => 1

/-- `J² = 10 J`. -/
theorem ones_sq (K : Type*) [Field K] : ones K * ones K = (10 : K) • ones K := by
  ext i j
  simp [ones, Matrix.mul_apply]

/-- `(1 + 2J)(1 - sJ) = 1 + (2 - s - 20s)J`. -/
theorem try_s (K : Type*) [Field K] (s : K) :
    (1 + (2 : K) • ones K) * (1 - s • ones K) = 1 + (2 - s - 20 * s) • ones K := by
  rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, ones_sq, smul_smul]
  module

/-- `three-and-two`: let `A` have ten rows and ten columns, `3` on the diagonal and `2` everywhere
else, over any field of characteristic `0`. Then `A` is invertible, and `21` times its inverse has
`19` on the diagonal and `-2` everywhere else. The steps of the explanation: `A = 1 + 2J`,
`J² = 10J`, `(1 + 2J)(1 - sJ) = 1 + (2 - s - 20s)J` for every `s`, the bracket is `0` exactly for
`s = 2/21`, and the row with the entries `2` times the column of ones is `20`. -/
theorem three_and_two (K : Type*) [Field K] [CharZero K] (A : Matrix (Fin 10) (Fin 10) K)
    (hA : ∀ i j, A i j = if i = j then 3 else 2) :
    (IsUnit A ∧ ∀ B : Matrix (Fin 10) (Fin 10) K, A * B = 1 ∨ B * A = 1 →
      (∀ i, 21 * B i i = 19) ∧ ∀ i j, i ≠ j → 21 * B i j = -2) ∧
    A = 1 + (2 : K) • ones K ∧ ones K * ones K = (10 : K) • ones K ∧
    (∀ s : K, (1 + (2 : K) • ones K) * (1 - s • ones K) = 1 + (2 - s - 20 * s) • ones K) ∧
    (∀ s : K, 2 - s - 20 * s = 0 ↔ s = 2 / 21) ∧
    ((of fun _ _ => 2 : Matrix (Fin 1) (Fin 10) K) * (of fun _ _ => 1 : Matrix (Fin 10) (Fin 1) K)
      = of fun _ _ => 20) := by
  have hs : ∀ s : K, 2 - s - 20 * s = 0 ↔ s = 2 / 21 := fun s => by
    rw [eq_div_iff (by norm_num)]
    constructor <;> intro h <;> linear_combination -h
  have h1 : A = 1 + (2 : K) • ones K := by
    ext i j
    rw [hA]
    by_cases h : i = j
    · subst h; norm_num [ones]
    · simp [ones, h]
  have h2 : A * (1 - (2 / 21 : K) • ones K) = 1 := by
    rw [h1, try_s, (hs _).2 rfl, zero_smul, add_zero]
  refine ⟨⟨IsUnit.of_mul_eq_one _ h2, fun B hB => ?_⟩, h1, ones_sq K, try_s K, hs, ?_⟩
  · have hB' : B * A = 1 := hB.elim mul_eq_one_comm.1 id
    have : B = 1 - (2 / 21 : K) • ones K := left_inv_eq_right_inv hB' h2
    subst this
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · norm_num [ones]
    · norm_num [ones, h]
  · ext i j
    norm_num [Matrix.mul_apply]

/-- `column-and-row`: for the column `u` with the entries `1, 2, 3` and the row `v = (1, 1, 1)`, over
any field of characteristic `0`: `1 + uv` has the rows of the drill, `vu = 6`, and `1 + uv` is
invertible with the inverse `1 - uv/7`. Seven times the inverse has the rows `6, -1, -1`, then
`-2, 5, -2`, then `-3, -3, 4`; so the three entries asked for are `6`, `-3` and `4`. -/
theorem column_and_row (K : Type*) [Field K] [CharZero K] (u : Matrix (Fin 3) (Fin 1) K)
    (v : Matrix (Fin 1) (Fin 3) K) (hu : u = !![1; 2; 3]) (hv : v = !![1, 1, 1]) :
    1 + u * v = !![2, 1, 1; 2, 3, 2; 3, 3, 4] ∧ v * u = !![6] ∧ IsUnit (1 + u * v) ∧
    ∀ B : Matrix (Fin 3) (Fin 3) K, (1 + u * v) * B = 1 ∨ B * (1 + u * v) = 1 →
      B = 1 - (1 / 7 : K) • (u * v) ∧
      (7 : K) • B = !![6, -1, -1; -2, 5, -2; -3, -3, 4] ∧
      7 * B 0 0 = 6 ∧ 7 * B 2 0 = -3 ∧ 7 * B 2 2 = 4 := by
  have h1 : 1 + u * v = !![2, 1, 1; 2, 3, 2; 3, 3, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hu, hv, Matrix.mul_apply, Matrix.one_apply]
  have h7 : (7 : K) • (1 - (1 / 7 : K) • (u * v)) = !![6, -1, -1; -2, 5, -2; -3, -3, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hu, hv, Matrix.mul_apply, Matrix.one_apply]
  have h2 : (1 + u * v) * (1 - (1 / 7 : K) • (u * v)) = 1 := by
    have e : 1 - (1 / 7 : K) • (u * v) = (1 / 7 : K) • !![6, -1, -1; -2, 5, -2; -3, -3, 4] := by
      rw [← h7, smul_smul]
      norm_num
    rw [h1, e]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  refine ⟨h1, ?_, IsUnit.of_mul_eq_one _ h2, fun B hB => ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    norm_num [hu, hv, Matrix.mul_apply, Fin.sum_univ_three]
  · have hB' : B * (1 + u * v) = 1 := hB.elim mul_eq_one_comm.1 id
    have e : B = 1 - (1 / 7 : K) • (u * v) := left_inv_eq_right_inv hB' h2
    rw [← e] at h7
    refine ⟨e, h7, ?_, ?_, ?_⟩
    · simpa using congrFun (congrFun h7 0) 0
    · simpa using congrFun (congrFun h7 2) 0
    · simpa using congrFun (congrFun h7 2) 2

/-- The real column with the entries `x`, `y`. -/
def column (x y : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![x; y]

/-- The real row with the entries `x`, `y`. -/
def row (x y : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := !![x, y]

/-- The number `vu` for a row `v` and a column `u`. -/
theorem row_mul_column (x y z w : ℝ) : (row x y * column z w) 0 0 = x * z + y * w := by
  simp [row, column, Matrix.mul_apply, Fin.sum_univ_two]

/-- For a column `u` and a row `v` over a field, `1 - uv` is invertible exactly if the number `vu`
is not `1`. -/
theorem invertible_iff {K : Type*} [Field K] {n : ℕ} (u : Matrix (Fin n) (Fin 1) K)
    (v : Matrix (Fin 1) (Fin n) K) : IsUnit (1 - u * v) ↔ 1 - (v * u) 0 0 ≠ 0 := by
  rw [(Arche.Lessons.Next.N1Cancel.Rectangular.rectangular u v).2,
    Matrix.isUnit_iff_isUnit_det, det_unique, isUnit_iff_ne_zero]
  rfl

/-- `which-are-invertible`: over the real numbers `1 - uv` is invertible for the second and the
third pair and not for the first and the fourth. For columns and rows of every length it is
invertible exactly if the number `1 - vu` is not `0`. The numbers `vu` are `1`, `2`, `0` and `1`, and
in the first and in the last case `1 - uv` sends the column `u`, which is not `0`, to `0`. -/
theorem which_are_invertible :
    (¬ IsUnit (1 - column 1 2 * row 3 (-1)) ∧ IsUnit (1 - column 1 1 * row 1 1) ∧
      IsUnit (1 - column 1 0 * row 0 5) ∧ ¬ IsUnit (1 - column 2 1 * row 0 1)) ∧
    (∀ (n : ℕ) (u : Matrix (Fin n) (Fin 1) ℝ) (v : Matrix (Fin 1) (Fin n) ℝ),
      IsUnit (1 - u * v) ↔ 1 - (v * u) 0 0 ≠ 0) ∧
    ((row 3 (-1) * column 1 2) 0 0 = 1 ∧ (row 1 1 * column 1 1) 0 0 = 2 ∧
      (row 0 5 * column 1 0) 0 0 = 0 ∧ (row 0 1 * column 2 1) 0 0 = 1) ∧
    ((1 - column 1 2 * row 3 (-1)) * column 1 2 = 0 ∧
      (1 - column 2 1 * row 0 1) * column 2 1 = 0 ∧ column 1 2 ≠ 0 ∧ column 2 1 ≠ 0) := by
  have kill : ∀ x y z w : ℝ, x * z + y * w = 1 → (1 - column z w * row x y) * column z w = 0 := by
    intro x y z w h
    have h1 : row x y * column z w = 1 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, row_mul_column, h, one_apply_eq]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one, sub_self]
  refine ⟨?_, fun n => invertible_iff, ?_, kill _ _ _ _ (by norm_num), kill _ _ _ _ (by norm_num),
    fun h => one_ne_zero (congrFun (congrFun h 0) 0),
    fun h => one_ne_zero (congrFun (congrFun h 1) 0)⟩
  · simp only [invertible_iff, row_mul_column]
    norm_num
  · simp only [row_mul_column]
    norm_num

/-! ### Both orders -/

section Exchange

variable {R : Type*} [Ring R]

/-- If `u` is the inverse of `1 + ab`, then `1 - bua` is the inverse of `1 + ba`. -/
theorem plus {a b u : R} (hr : (1 + a * b) * u = 1) (hl : u * (1 + a * b) = 1) :
    a * b * u = 1 - u ∧ (1 + b * a) * (1 - b * u * a) = 1 ∧ (1 - b * u * a) * (1 + b * a) = 1 := by
  have h1 : a * b * u = 1 - u := by
    rw [add_mul, one_mul] at hr
    rw [← hr, add_sub_cancel_left]
  have h2 : u * a * b = 1 - u := by
    rw [mul_add, mul_one, ← mul_assoc] at hl
    rw [← hl, add_sub_cancel_left]
  refine ⟨h1, ?_, ?_⟩
  · calc (1 + b * a) * (1 - b * u * a) = 1 + b * a - b * u * a - b * (a * b * u) * a := by
          noncomm_ring
      _ = 1 := by rw [h1]; noncomm_ring
  · calc (1 - b * u * a) * (1 + b * a) = 1 + b * a - b * u * a - b * (u * a * b) * a := by
          noncomm_ring
      _ = 1 := by rw [h2]; noncomm_ring

/-- The same with minus: if `u` is the inverse of `1 - ab`, then `1 + bua` is that of `1 - ba`. -/
theorem minus {a b u : R} (hr : (1 - a * b) * u = 1) (hl : u * (1 - a * b) = 1) :
    (1 - b * a) * (1 + b * u * a) = 1 ∧ (1 + b * u * a) * (1 - b * a) = 1 := by
  have h := plus (a := -a) (b := b) (u := u) (by simpa [sub_eq_add_neg] using hr)
    (by simpa [sub_eq_add_neg] using hl)
  simpa [sub_eq_add_neg] using h.2

/-- `(ba)ⁿ⁺¹ = b (ab)ⁿ a`. -/
theorem pow_exchange (a b : R) (n : ℕ) : (b * a) ^ (n + 1) = b * (a * b) ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ (a * b)]; simp only [mul_assoc]

end Exchange

/-- The `2` by `2` matrix with a single entry `1`, in the first row and the first column. -/
def A₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]

/-- The `2` by `2` matrix with a single entry `1`, in the second row and the first column. -/
def B₁ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]

open Polynomial Arche.Lessons.Next.N1Cancel.OneSided in
/-- `which-pass-over`: in every ring the first, the third and the fourth statement hold for all `a`
and `b`, with the formulas of the explanation: if `u` is the inverse of `1 - ab`, then `1 + bua` is
that of `1 - ba`, and `(ba)ⁿ⁺¹ = b (ab)ⁿ a`. The second fails for `a = D`, the derivative, and
`b = J`, the integral from `0`, in the ring of the linear maps of the real polynomials: `ab = 1`, and
`ba` sends every constant to `0`. The fifth fails for two matrices with a single entry `1`: `ab = 0`
and `ba = b ≠ 0`. -/
theorem which_pass_over :
    (∀ (R : Type*) [Ring R] (a b : R),
      (IsUnit (1 - a * b) → IsUnit (1 - b * a)) ∧
      (IsUnit (1 + a * b) → IsUnit (1 + b * a)) ∧
      ((∃ n : ℕ, (a * b) ^ n = 0) → ∃ n : ℕ, (b * a) ^ n = 0) ∧
      (∀ u, (1 - a * b) * u = 1 → u * (1 - a * b) = 1 →
        (1 - b * a) * (1 + b * u * a) = 1 ∧ (1 + b * u * a) * (1 - b * a) = 1) ∧
      ∀ n : ℕ, (b * a) ^ (n + 1) = b * (a * b) ^ n * a) ∧
    (¬ ∀ (R : Type) [Ring R] (a b : R), IsUnit (a * b) → IsUnit (b * a)) ∧
    ((∀ (f : ℝ[X]) (x : ℝ), (D f).eval x = deriv (fun t => f.eval t) x) ∧
      (∀ (f : ℝ[X]) (x : ℝ), (J f).eval x = ∫ t in (0 : ℝ)..x, f.eval t) ∧
      D * J = 1 ∧ (∀ c : ℝ, (J * D) (C c) = 0) ∧ ¬ IsUnit (J * D)) ∧
    (¬ ∀ (R : Type) [Ring R] (a b : R), a * b = 0 → b * a = 0) ∧
    (A₁ * B₁ = 0 ∧ B₁ * A₁ = B₁ ∧ B₁ ≠ 0) := by
  have m : A₁ * B₁ = 0 ∧ B₁ * A₁ = B₁ ∧ B₁ ≠ 0 := by decide
  refine ⟨fun R _ a b => ⟨?_, ?_, ?_, fun u => minus, pow_exchange a b⟩,
    falseProductUnits.2.1, ⟨calculus.1, J_eval, D_mul_J, fun c => ?_,
      falseProductUnits.1.2.2.2.2⟩, fun h => m.2.2 (m.2.1.symm.trans (h _ A₁ B₁ m.1)), m⟩
  · rintro ⟨⟨_, u, hr, hl⟩, rfl⟩
    exact ⟨⟨_, _, (minus hr hl).1, (minus hr hl).2⟩, rfl⟩
  · rintro ⟨⟨_, u, hr, hl⟩, rfl⟩
    exact ⟨⟨_, _, (plus hr hl).2.1, (plus hr hl).2.2⟩, rfl⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rw [pow_exchange, hn, mul_zero, zero_mul]⟩
  · rw [J_mul_D, eval_C, sub_self]

/-- `formula-with-plus`: in every ring, if `u` is the inverse of `1 + ab` on both sides, then
`1 - bua` is the inverse of `1 + ba` on both sides, and `abu = 1 - u`. None of the other three
formulas always gives an inverse, not even on one side: for the two matrices `a`, `b` with a single
entry `1` that have `ab = 0` and `ba = b`, the inverse of `1 + ab` is `u = 1`, and `1 + bua`,
`1 - aub` and `bua` all fail. -/
theorem formula_with_plus :
    (∀ (R : Type*) [Ring R] (a b u : R), (1 + a * b) * u = 1 → u * (1 + a * b) = 1 →
      a * b * u = 1 - u ∧ (1 + b * a) * (1 - b * u * a) = 1 ∧
        (1 - b * u * a) * (1 + b * a) = 1) ∧
    (∃ (R : Type) (_ : Ring R) (a b u : R), (1 + a * b) * u = 1 ∧ u * (1 + a * b) = 1 ∧
      ((1 + b * a) * (1 + b * u * a) ≠ 1 ∧ (1 + b * u * a) * (1 + b * a) ≠ 1) ∧
      ((1 + b * a) * (1 - a * u * b) ≠ 1 ∧ (1 - a * u * b) * (1 + b * a) ≠ 1) ∧
      ((1 + b * a) * (b * u * a) ≠ 1 ∧ (b * u * a) * (1 + b * a) ≠ 1)) :=
  ⟨fun _ _ _ _ _ => plus, _, inferInstance, A₁, B₁, 1, by decide⟩

/-- The number `l` is an eigenvalue of the square matrix `A`: `A x = l x` for some `x ≠ 0`. -/
def Eigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = l • x

/-- An eigenvector `x` of `ba` with an eigenvalue other than `0` gives the eigenvector `a x` of
`ab`. -/
theorem Eigenvalue.exchange {m n : ℕ} {a : Matrix (Fin m) (Fin n) ℝ} {b : Matrix (Fin n) (Fin m) ℝ}
    {l : ℝ} (hl : l ≠ 0) (h : Eigenvalue (b * a) l) : Eigenvalue (a * b) l := by
  obtain ⟨x, hx, e⟩ := h
  refine ⟨a *ᵥ x, fun h0 => ?_, ?_⟩
  · rw [← mulVec_mulVec, h0, mulVec_zero] at e
    exact (smul_ne_zero hl hx) e.symm
  · rw [mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, e, mulVec_smul]

/-- `two-by-three`: for all real matrices `a` with three rows and two columns and `b` with two rows
and three columns such that `ba` is the diagonal matrix with the entries `5, 7`, the eigenvalues of
`ab` are exactly `0`, `5` and `7`. Such matrices exist. Also proved: for all sizes the eigenvalues
other than `0` are the same for `ab` and `ba`, and a matrix with two rows and three columns sends
some `x ≠ 0` to `0`. -/
theorem two_by_three :
    (∀ (a : Matrix (Fin 3) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin 3) ℝ), b * a = !![5, 0; 0, 7] →
      {l : ℝ | Eigenvalue (a * b) l} = {0, 5, 7}) ∧ (0 : ℝ) < 5 ∧ (5 : ℝ) < 7 ∧
    (∃ (a : Matrix (Fin 3) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin 3) ℝ), b * a = !![5, 0; 0, 7]) ∧
    (∀ (m n : ℕ) (a : Matrix (Fin m) (Fin n) ℝ) (b : Matrix (Fin n) (Fin m) ℝ) (l : ℝ), l ≠ 0 →
      (Eigenvalue (a * b) l ↔ Eigenvalue (b * a) l)) ∧
    (∀ b : Matrix (Fin 2) (Fin 3) ℝ, ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ b *ᵥ x = 0) := by
  have same : ∀ (m n : ℕ) (a : Matrix (Fin m) (Fin n) ℝ) (b : Matrix (Fin n) (Fin m) ℝ) (l : ℝ),
      l ≠ 0 → (Eigenvalue (a * b) l ↔ Eigenvalue (b * a) l) :=
    fun _ _ _ _ _ hl => ⟨Eigenvalue.exchange hl, Eigenvalue.exchange hl⟩
  have kills : ∀ b : Matrix (Fin 2) (Fin 3) ℝ, ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ b *ᵥ x = 0 := by
    intro b
    obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := b.mulVecLin) (by simp))
    exact ⟨x, h0, hx⟩
  refine ⟨fun a b h => Set.ext fun l => ?_, by norm_num, by norm_num,
    ⟨!![5, 0; 0, 7; 0, 0], !![1, 0, 0; 0, 1, 0], ?_⟩, same, kills⟩
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hl : l = 0
    · obtain ⟨x, hx, h0⟩ := kills b
      exact iff_of_true ⟨x, hx, by rw [← mulVec_mulVec, h0, mulVec_zero, hl, zero_smul]⟩ (Or.inl hl)
    · rw [same _ _ a b l hl, h]
      constructor
      · rintro ⟨x, hx, e⟩
        have e0 := congrFun e 0
        have e1 := congrFun e 1
        simp [mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
        by_cases h0 : x 0 = 0
        · have h1 : x 1 ≠ 0 := fun h1 => hx (by ext i; fin_cases i <;> simp [h0, h1])
          exact Or.inr (Or.inr (by tauto))
        · exact Or.inr (Or.inl (by tauto))
      · rintro (h0 | rfl | rfl)
        · exact absurd h0 hl
        · refine ⟨![1, 0], fun h0 => one_ne_zero (congrFun h0 0), ?_⟩
          ext i; fin_cases i <;> simp [mulVec, dotProduct]
        · refine ⟨![0, 1], fun h0 => one_ne_zero (congrFun h0 1), ?_⟩
          ext i; fin_cases i <;> simp [mulVec, dotProduct]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]

section Polynomials

open Polynomial Module.End Arche.Lessons.Next.N1Cancel.OneSided

/-- Multiplication by `x` on the real polynomials. -/
noncomputable def M : Maps := LinearMap.mulLeft ℝ X

theorem DM_apply (f : ℝ[X]) : (D * M) f = derivative (X * f) := rfl

theorem MD_apply (f : ℝ[X]) : (M * D) f = X * derivative f := rfl

theorem DM_coeff (f : ℝ[X]) (n : ℕ) : ((D * M) f).coeff n = (n + 1) * f.coeff n := by
  rw [DM_apply, coeff_derivative, coeff_X_mul, mul_comm]

theorem MD_coeff (f : ℝ[X]) (n : ℕ) : ((M * D) f).coeff n = n * f.coeff n := by
  rw [MD_apply]
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, mul_comm]; push_cast; rfl

/-- `D M` multiplies `x ^ n` by `n + 1`. -/
theorem DM_pow (n : ℕ) : (D * M) (X ^ n : ℝ[X]) = ((n : ℝ) + 1) • X ^ n := by
  ext k
  rw [DM_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_X_pow]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- `M D` multiplies `x ^ n` by `n`. -/
theorem MD_pow (n : ℕ) : (M * D) (X ^ n : ℝ[X]) = (n : ℝ) • X ^ n := by
  ext k
  rw [MD_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_X_pow]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- If a map multiplies the `n`-th coefficient of every polynomial by `c n`, and `x ^ n` by `c n`,
then its eigenvalues are the numbers `c n`. -/
theorem eigenvalues (T : Maps) (c : ℕ → ℝ) (hc : ∀ f n, (T f).coeff n = c n * f.coeff n)
    (hp : ∀ n, T (X ^ n) = c n • X ^ n) (l : ℝ) : HasEigenvalue T l ↔ ∃ n, l = c n := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h.exists_hasEigenvector
    obtain ⟨n, hn⟩ : ∃ n, f.coeff n ≠ 0 := by
      by_contra! h0
      exact hf.2 (AddMonoidAlgebra.ext (Finsupp.ext h0))
    refine ⟨n, mul_right_cancel₀ hn ?_⟩
    rw [← hc, hf.apply_eq_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  · rintro ⟨n, rfl⟩
    exact hasEigenvalue_of_hasEigenvector (x := X ^ n)
      (hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 (hp n), pow_ne_zero n X_ne_zero⟩)

/-- `multiply-and-differentiate`: `DMx⁵ = λx⁵` exactly for `λ = 6`, `MDx⁵ = λx⁵` exactly for `λ = 5`,
and exactly one number, `0`, is an eigenvalue of `MD` and not of `DM`. Also proved: `DM` multiplies
`xⁿ` by `n + 1` and `MD` multiplies it by `n`; the eigenvalues of `DM` are exactly `1, 2, 3, …` and
those of `MD` exactly `0, 1, 2, …`; and for all linear maps `a`, `b` of a real vector space the
eigenvalues of `ab` and `ba` other than `0` are the same. -/
theorem multiply_and_differentiate :
    ((∀ (f : ℝ[X]) (x : ℝ), (D f).eval x = deriv (fun t => f.eval t) x) ∧ ∀ f, M f = X * f) ∧
    (∀ l : ℝ, (D * M) (X ^ 5 : ℝ[X]) = l • X ^ 5 ↔ l = 6) ∧
    (∀ l : ℝ, (M * D) (X ^ 5 : ℝ[X]) = l • X ^ 5 ↔ l = 5) ∧
    ({l | HasEigenvalue (M * D) l ∧ ¬ HasEigenvalue (D * M) l} = {0} ∧
      {l | HasEigenvalue (M * D) l ∧ ¬ HasEigenvalue (D * M) l}.ncard = 1) ∧
    (∀ n : ℕ, (D * M) (X ^ n : ℝ[X]) = ((n : ℝ) + 1) • X ^ n ∧
      (M * D) (X ^ n : ℝ[X]) = (n : ℝ) • X ^ n) ∧
    (∀ l, HasEigenvalue (D * M) l ↔ ∃ n : ℕ, l = n + 1) ∧
    (∀ l, HasEigenvalue (M * D) l ↔ ∃ n : ℕ, l = n) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (a b : Module.End ℝ V) (l : ℝ), l ≠ 0 →
      (HasEigenvalue (a * b) l ↔ HasEigenvalue (b * a) l)) := by
  have e1 := eigenvalues (D * M) (fun n => (n : ℝ) + 1) DM_coeff DM_pow
  have e2 := eigenvalues (M * D) (fun n => (n : ℝ)) MD_coeff MD_pow
  have num : ∀ (T : Maps) (c l : ℝ), T (X ^ 5) = c • X ^ 5 → (T (X ^ 5) = l • X ^ 5 ↔ l = c) := by
    intro T c l h
    rw [h]
    exact ⟨fun h1 => (smul_left_injective ℝ (pow_ne_zero 5 (X_ne_zero (R := ℝ))) h1).symm,
      fun h1 => by rw [h1]⟩
  have set0 : {l | HasEigenvalue (M * D) l ∧ ¬ HasEigenvalue (D * M) l} = {0} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, e1, e2]
    constructor
    · rintro ⟨⟨n, rfl⟩, h⟩
      cases n with
      | zero => exact Nat.cast_zero
      | succ n => exact absurd ⟨n, by push_cast; rfl⟩ h
    · rintro rfl
      refine ⟨⟨0, Nat.cast_zero.symm⟩, fun ⟨n, hn⟩ => ?_⟩
      have : (0 : ℝ) < n + 1 := by positivity
      exact this.ne hn
  refine ⟨⟨calculus.1, fun _ => rfl⟩, fun l => num _ 6 l ?_, fun l => num _ 5 l ?_,
    ⟨set0, by rw [set0, Set.ncard_singleton]⟩, fun n => ⟨DM_pow n, MD_pow n⟩, e1, e2,
    fun V _ _ a b l hl => Arche.Lessons.Next.N1Cancel.SameKernels.same_eigenvalues a b hl⟩
  · rw [DM_pow]; norm_num
  · rw [MD_pow]; norm_num

end Polynomials

end Arche.Drills.Items.AHundredRows
