import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Developments.ThousandRows.Claim5

open Matrix

/-!
Certificate for the claim `m5` of `dev.lin.rank.rows.thousand-rows`, from the problem
"Functions of two variables".
-/

/-- `f(x, y)` is a sum of `k` products `g_l(x) h_l(y)`. -/
def IsSum {X Y K : Type*} [Field K] (f : X → Y → K) (k : ℕ) : Prop :=
  ∃ (g : Fin k → X → K) (h : Fin k → Y → K), ∀ x y, f x y = ∑ l, g l x * h l y

section general

variable {X Y K : Type*} [Field K] {f : X → Y → K} {k : ℕ}

/-- A sum of `k` products gives only matrices of rank at most `k`. -/
theorem IsSum.rank_le (hf : IsSum f k) {m n : ℕ} (x : Fin m → X) (y : Fin n → Y) :
    (Matrix.of fun i j => f (x i) (y j)).rank ≤ k := by
  obtain ⟨g, h, e⟩ := hf
  have : (Matrix.of fun i j => f (x i) (y j)) =
      (Matrix.of fun i l => g l (x i)) * (Matrix.of fun l j => h l (y j)) := by
    ext i j
    simp [Matrix.mul_apply, e]
  rw [this]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

/-- One may add products that are 0. -/
theorem IsSum.succ (hf : IsSum f k) : IsSum f (k + 1) := by
  obtain ⟨g, h, e⟩ := hf
  exact ⟨Fin.cons 0 g, Fin.cons 0 h, fun x y => by simp [Fin.sum_univ_succ, e]⟩

/-- One may add products that are 0. -/
theorem IsSum.mono (hf : IsSum f k) {k' : ℕ} (h : k ≤ k') : IsSum f k' := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.succ

/-- If some square matrix of values with `N` rows is invertible, then `N` products are needed. -/
theorem IsSum.le_of_isUnit (hf : IsSum f k) {N : ℕ} (x : Fin N → X) (y : Fin N → Y)
    (hu : IsUnit (Matrix.of fun i j => f (x i) (y j))) : N ≤ k := by
  have h := hf.rank_le x y
  rwa [rank_of_isUnit _ hu, Fintype.card_fin] at h

end general

/-- `cos (x - y)` is a sum of two products. -/
theorem cos_two : IsSum (fun x y : ℝ => Real.cos (x - y)) 2 :=
  ⟨![Real.cos, Real.sin], ![Real.cos, Real.sin], fun x y => by
    simp [Fin.sum_univ_two, Real.cos_sub]⟩

/-- `cos (x - y)` needs two products. -/
theorem cos_le {k : ℕ} (h : IsSum (fun x y : ℝ => Real.cos (x - y)) k) : 2 ≤ k := by
  refine h.le_of_isUnit ![0, Real.pi / 2] ![0, Real.pi / 2] ?_
  rw [isUnit_iff_isUnit_det, det_fin_two]
  simp

/-- `(x + y) ^ n` is a sum of `n + 1` products. -/
theorem pow_succ_sum (n : ℕ) : IsSum (fun x y : ℝ => (x + y) ^ n) (n + 1) :=
  ⟨fun l x => x ^ (l : ℕ), fun l y => y ^ (n - l) * (n.choose l), fun x y => by
    simp only [add_pow, Finset.sum_range, mul_assoc]⟩

/-- `(x + y) ^ n` needs `n + 1` products. -/
theorem pow_le {n k : ℕ} (h : IsSum (fun x y : ℝ => (x + y) ^ n) k) : n + 1 ≤ k := by
  let v : Fin (n + 1) → ℝ := fun i => ((i : ℕ) : ℝ)
  have hv : Function.Injective v := fun i j e => Fin.ext (Nat.cast_injective (R := ℝ) e)
  have hV : IsUnit (vandermonde v) :=
    (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2 hv))
  refine h.le_of_isUnit v v ?_
  have e : (Matrix.of fun i j => (v i + v j) ^ n) =
      vandermonde v * Matrix.diagonal (fun l : Fin (n + 1) => (n.choose l : ℝ)) *
        (vandermonde v)ᵀ.submatrix Fin.revPerm (Equiv.refl _) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.mul_diagonal, vandermonde_apply,
      Matrix.submatrix_apply, Matrix.transpose_apply, Fin.revPerm_apply, Equiv.refl_apply,
      add_pow, Finset.sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : (Fin.rev l : ℕ) = n - l := by rw [Fin.val_rev]; omega
    rw [this]
    ring
  rw [e]
  refine (hV.mul ?_).mul ((isUnit_submatrix_equiv _ _).2 ((isUnit_transpose _).2 hV))
  rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  exact Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.lt_succ_iff.1 l.2)).ne'

/-- `max x y` is not a finite sum of products. -/
theorem max_not (k : ℕ) : ¬ IsSum (fun x y : ℝ => max x y) k := by
  rintro ⟨g, h, e⟩
  -- the differences of neighbouring rows are again a sum of `k` products
  have hd : IsSum (fun x y : ℝ => max (x + 1) y - max x y) k :=
    ⟨fun l x => g l (x + 1) - g l x, h, fun x y => by
      simp only [e, sub_mul, Finset.sum_sub_distrib]⟩
  let v : Fin (k + 1) → ℝ := fun i => ((i : ℕ) : ℝ)
  have := hd.le_of_isUnit v v ?_
  · omega
  rw [isUnit_iff_isUnit_det, det_of_isLowerTriangular]
  · simp
  · intro i j hij
    have hij' : (i : ℕ) + 1 ≤ j := hij
    have h1 : v i + 1 ≤ v j := by
      change ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ)
      exact_mod_cast hij'
    have h2 : v i ≤ v j := by linarith
    simp [max_eq_right h1, max_eq_right h2]

/-- The claim `m5`. -/
theorem certificate :
    -- a sum of `k` products gives only matrices of rank at most `k`, over every field
    (∀ {X Y K : Type*} [Field K] (f : X → Y → K) (k : ℕ), IsSum f k →
      ∀ (m n : ℕ) (x : Fin m → X) (y : Fin n → Y),
        (Matrix.of fun i j => f (x i) (y j)).rank ≤ k) ∧
    -- `cos (x - y)` is a sum of two products and not one product
    (IsSum (fun x y : ℝ => Real.cos (x - y)) 2 ∧
      ¬ ∃ g h : ℝ → ℝ, ∀ x y, Real.cos (x - y) = g x * h y) ∧
    -- `(x + y) ^ n` is a sum of `n + 1` products, and not of `n` or fewer
    (∀ n : ℕ, IsSum (fun x y : ℝ => (x + y) ^ n) (n + 1) ∧
      ∀ k ≤ n, ¬ IsSum (fun x y : ℝ => (x + y) ^ n) k) ∧
    -- `max x y` is not a sum of finitely many products
    (∀ k : ℕ, ¬ IsSum (fun x y : ℝ => max x y) k) := by
  refine ⟨fun f k hf m n x y => hf.rank_le x y, ⟨cos_two, ?_⟩,
    fun n => ⟨pow_succ_sum n, fun k hk h => ?_⟩, max_not⟩
  · rintro ⟨g, h, e⟩
    have := cos_le (k := 1) ⟨fun _ => g, fun _ => h, fun x y => by simp [e]⟩
    omega
  · have := pow_le h
    omega

end Arche.Developments.ThousandRows.Claim5
