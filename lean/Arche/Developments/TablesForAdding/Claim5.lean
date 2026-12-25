import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Developments.TablesForAdding.Claim5

open Matrix Polynomial

/-!
Certificate for the claim `m5` of `dev.lin.tensors.rank.tables-for-adding`, stated in the problem
"Why sine needs cosine".
-/

/-- The function `h` of two variables is a sum of `r` products `f k x * g k y`, where the `f k` and
the `g k` are any real functions of one variable. -/
def IsSum {X Y : Type*} (h : X → Y → ℝ) (r : ℕ) : Prop :=
  ∃ (f : Fin r → X → ℝ) (g : Fin r → Y → ℝ), ∀ x y, h x y = ∑ k, f k x * g k y

/-- The table of the values of `h` at chosen points. -/
def table {X Y : Type*} (h : X → Y → ℝ) {m n : ℕ} (x : Fin m → X) (y : Fin n → Y) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => h (x i) (y j)

/-- Each table of a sum of `r` products has at most the rank `r`. -/
theorem IsSum.rank_le {X Y : Type*} {h : X → Y → ℝ} {r : ℕ} (H : IsSum h r) {m n : ℕ}
    (x : Fin m → X) (y : Fin n → Y) : (table h x y).rank ≤ r := by
  obtain ⟨f, g, hfg⟩ := H
  have e : table h x y = (Matrix.of fun i k => f k (x i) : Matrix (Fin m) (Fin r) ℝ) *
      (Matrix.of fun k j => g k (y j) : Matrix (Fin r) (Fin n) ℝ) := by
    ext i j
    simp [table, Matrix.mul_apply, hfg]
  rw [e]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

/-- For different `x i` and different `y j` the table of `(x + y) ^ n` with `n + 1` rows and
columns has the rank `n + 1`. -/
theorem rank_pow (n : ℕ) {x y : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (hy : Function.Injective y) : (table (fun s t : ℝ => (s + t) ^ n) x y).rank = n + 1 := by
  have e : table (fun s t : ℝ => (s + t) ^ n) x y =
      vandermonde x * (diagonal fun k : Fin (n + 1) => (n.choose k : ℝ)) *
        (projVandermonde 1 y)ᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [table, Matrix.of_apply, mul_diagonal, vandermonde_apply, transpose_apply,
      projVandermonde_apply, Pi.one_apply, one_pow, one_mul]
    rw [add_pow, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ((Fin.rev k : Fin (n + 1)) : ℕ) = n - k := by rw [Fin.val_rev]; omega
    rw [this]
    ring
  have hdet : (table (fun s t : ℝ => (s + t) ^ n) x y).det ≠ 0 := by
    rw [e, det_mul, det_mul, det_diagonal, det_transpose, det_projVandermonde]
    refine mul_ne_zero (mul_ne_zero (det_vandermonde_ne_zero_iff.2 hx) ?_) ?_
    · refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
      exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 k.2)).ne'
    · refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
      simpa [sub_eq_zero] using hy.ne hij
  simpa using rank_of_det_ne_zero hdet

/-- For different positive `x i` and different positive `y j` the table of `1 / (x + y)` with `n`
rows and columns has the rank `n`. -/
theorem rank_inv (n : ℕ) {x y : Fin n → Set.Ioi (0 : ℝ)} (hx : Function.Injective x)
    (hy : Function.Injective y) :
    (table (fun s t : Set.Ioi (0 : ℝ) => 1 / ((s : ℝ) + t)) x y).rank = n := by
  have hdet : (table (fun s t : Set.Ioi (0 : ℝ) => 1 / ((s : ℝ) + t)) x y).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hc
    -- the sum of the `c j / (X + y j)`, multiplied by all the `X + y j`
    let p : ℝ[X] := ∑ j, C (c j) * ∏ l ∈ Finset.univ.erase j, (X + C (y l : ℝ))
    have hroot : ∀ i, p.eval (x i : ℝ) = 0 := by
      intro i
      have hi := congrFun hz i
      simp only [mulVec, dotProduct, table, Matrix.of_apply, Pi.zero_apply] at hi
      have hpos : ∀ l, (x i : ℝ) + y l ≠ 0 := fun l => (add_pos (x i).2 (y l).2).ne'
      have : p.eval (x i : ℝ) =
          (∏ l, ((x i : ℝ) + y l)) * ∑ j, 1 / ((x i : ℝ) + y j) * c j := by
        simp only [p, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        field_simp [hpos j]
      rw [this, hi, mul_zero]
    have hp : p = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [p]
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
        (Subtype.val_injective.comp hx) hroot ?_
      rw [Fintype.card_fin]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := n - 1) _ _ fun j _ => ?_)
        (Nat.sub_lt hn one_pos)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      simp [Finset.card_erase_of_mem]
    funext j
    have hj : p.eval (-(y j : ℝ)) = 0 := by rw [hp, eval_zero]
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X] at hj
    rw [Finset.sum_eq_single j] at hj
    · refine (mul_eq_zero.1 hj).resolve_right (Finset.prod_ne_zero_iff.2 fun l hl => ?_)
      intro h
      apply (Finset.mem_erase.1 hl).1
      apply hy
      apply Subtype.ext
      linarith
    · intro i _ hij
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
        (neg_add_cancel _), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  simpa using rank_of_det_ne_zero hdet

/-- The claim `m5`. -/
theorem certificate :
    -- each table of a sum of `r` products has at most the rank `r`
    (∀ (X Y : Type*) (h : X → Y → ℝ) (r : ℕ), IsSum h r →
      ∀ (m n : ℕ) (x : Fin m → X) (y : Fin n → Y), (table h x y).rank ≤ r) ∧
    -- `sin (x + y)` is a sum of two products and not of fewer
    (IsSum (fun x y : ℝ => Real.sin (x + y)) 2 ∧
      ∀ r < 2, ¬ IsSum (fun x y : ℝ => Real.sin (x + y)) r) ∧
    -- `(x + y) ^ n` is a sum of `n + 1` products and not of fewer
    (∀ n : ℕ, IsSum (fun x y : ℝ => (x + y) ^ n) (n + 1) ∧
      ∀ r < n + 1, ¬ IsSum (fun x y : ℝ => (x + y) ^ n) r) ∧
    -- `1 / (x + y)` on the positive numbers is not a finite sum of products
    (∀ r : ℕ, ¬ IsSum (fun x y : Set.Ioi (0 : ℝ) => 1 / ((x : ℝ) + y)) r) := by
  refine ⟨fun X Y h r H m n x y => H.rank_le x y, ⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩, ?_⟩
  · refine ⟨![Real.sin, Real.cos], ![Real.cos, Real.sin], fun x y => ?_⟩
    simp [Fin.sum_univ_two, Real.sin_add]
  · intro r hr H
    have h1 := H.rank_le ![0, Real.pi / 2] ![0, Real.pi / 2]
    have hdet : (table (fun x y : ℝ => Real.sin (x + y)) ![0, Real.pi / 2]
        ![0, Real.pi / 2]).det ≠ 0 := by
      simp [table, det_fin_two]
    rw [rank_of_det_ne_zero hdet, Fintype.card_fin] at h1
    omega
  · refine ⟨fun k x => n.choose k * x ^ (k : ℕ), fun k y => y ^ (n - k), fun x y => ?_⟩
    change (x + y) ^ n = _
    rw [add_pow, Finset.sum_range]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro r hr H
    have hi : Function.Injective fun i : Fin (n + 1) => ((i : ℕ) : ℝ) :=
      Nat.cast_injective.comp Fin.val_injective
    have h1 := H.rank_le (fun i : Fin (n + 1) => ((i : ℕ) : ℝ))
      (fun i : Fin (n + 1) => ((i : ℕ) : ℝ))
    rw [rank_pow n hi hi] at h1
    omega
  · intro r H
    let x : Fin (r + 1) → Set.Ioi (0 : ℝ) :=
      fun i => ⟨(i : ℕ) + 1, Set.mem_Ioi.2 (by positivity)⟩
    have hi : Function.Injective x := by
      intro i j hij
      have := congrArg Subtype.val hij
      simp only [x, add_left_inj, Nat.cast_inj] at this
      exact Fin.ext this
    have h1 := H.rank_le x x
    rw [rank_inv (r + 1) hi hi] at h1
    omega

end Arche.Developments.TablesForAdding.Claim5
