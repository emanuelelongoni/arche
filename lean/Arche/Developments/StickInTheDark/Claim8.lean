import Arche.Lessons.First.W5Operators.RowSums

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.operators.dual-norm.stick-in-the-dark`, stated in the note
"Rows and columns".

`maxNorm` and `sumNorm` are the largest size of an entry and the sum of the sizes, `rowSum A i` and
`colSum A j` the sums of the sizes in a row and in a column, and `opNorm N N' T` is the least upper
bound of `N' (T x)` for `N x ≤ 1`. They come from the certificates of `ana.operators.eg-row-sums` and
`ana.operators.bounded`.
-/

open Arche.Lessons.First.W5Operators.Continuous (Serves Bounded opNorm opNorm_eq)
open Arche.Lessons.First.W5Operators.RowSums

variable {m n : ℕ}

/-- The functional with the coefficients `a`. -/
def functional (a : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, a j * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.mul_sum, mul_left_comm]

theorem functional_apply (a x : Fin n → ℝ) : functional a x = ∑ j, a j * x j := rfl

theorem abs_le_sum (a x : Fin n → ℝ) : |functional a x| ≤ ∑ j, |a j| * |x j| :=
  calc |functional a x| ≤ ∑ j, |a j * x j| := by
        rw [functional_apply]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |a j| * |x j| := Finset.sum_congr rfl fun j _ => abs_mul _ _

/-- For the largest size of an entry the norm of a functional is the sum of the sizes of its
coefficients. It is reached at signs. -/
theorem norm_for_max [NeZero n] (a : Fin n → ℝ) :
    Serves maxNorm (fun r : ℝ => |r|) (functional a) (∑ j, |a j|) ∧
      opNorm maxNorm (fun r : ℝ => |r|) (functional a) = ∑ j, |a j| := by
  have s : Serves maxNorm (fun r : ℝ => |r|) (functional a) (∑ j, |a j|) := by
    refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x => (abs_le_sum a x).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_maxNorm x j) (abs_nonneg _)
  have sign (j : Fin n) : ∃ u : ℝ, |u| ≤ 1 ∧ a j * u = |a j| := by
    rcases abs_choice (a j) with h | h
    · exact ⟨1, by simp, by rw [h, mul_one]⟩
    · exact ⟨-1, by simp, by rw [h, mul_neg_one]⟩
  choose x hx hax using sign
  refine ⟨s, opNorm_eq maxNorm_isNorm s (x := x) (maxNorm_le hx) ?_⟩
  simp only [functional_apply, hax]
  exact abs_of_nonneg s.1

/-- For the sum of the sizes the norm of a functional is the largest size of a coefficient. It is
reached at a vector with a single entry `1`. -/
theorem norm_for_sum [NeZero n] (a : Fin n → ℝ) :
    Serves sumNorm (fun r : ℝ => |r|) (functional a) (maxNorm a) ∧
      opNorm sumNorm (fun r : ℝ => |r|) (functional a) = maxNorm a := by
  have s : Serves sumNorm (fun r : ℝ => |r|) (functional a) (maxNorm a) := by
    refine ⟨maxNorm_isNorm.nonneg a, fun x => (abs_le_sum a x).trans ?_⟩
    rw [sumNorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_maxNorm a j) (abs_nonneg _)
  obtain ⟨j, hj⟩ := (maxNorm_isGreatest a).1
  have hj : |a j| = maxNorm a := hj
  refine ⟨s, opNorm_eq sumNorm_isNorm s (x := Pi.single j 1) (le_of_eq ?_) ?_⟩
  · rw [sumNorm, Finset.sum_eq_single j (fun k _ h => by simp [h]) (by simp)]
    simp
  · rw [← hj]
    simp [functional_apply, Pi.single_apply]

/-- The claim `m8`, for `m, n ≥ 1`. -/
theorem certificate [NeZero m] [NeZero n] :
    -- the first length is the largest size of an entry
    (∀ x : Fin n → ℝ, IsGreatest (Set.range fun j => |x j|) (maxNorm x)) ∧
    -- every functional has coefficients, in exactly one way
    (∀ φ : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∃! a : Fin n → ℝ, ∀ x, φ x = ∑ j, a j * x j) ∧
    -- the norms of the functional with the coefficients `a`: each length gives the other one
    (∀ a : Fin n → ℝ,
      opNorm maxNorm (fun r : ℝ => |r|) (functional a) = ∑ j, |a j| ∧
      opNorm sumNorm (fun r : ℝ => |r|) (functional a) = maxNorm a) ∧
    -- the norms of a matrix with `m` rows and `n` columns: the largest row sum and the largest
    -- column sum
    (∀ A : Matrix (Fin m) (Fin n) ℝ,
      IsGreatest (Set.range fun i => ∑ j, |A i j|) (opNorm maxNorm maxNorm A.mulVecLin) ∧
      IsGreatest (Set.range fun j => ∑ i, |A i j|) (opNorm sumNorm sumNorm A.mulVecLin)) ∧
    -- backwards the functional with the coefficients `b` gets the coefficients `Aᵀ b`, and `A` has
    -- for the one length the norm that its transpose has for the other
    ∀ A : Matrix (Fin m) (Fin n) ℝ,
      (∀ (b : Fin m → ℝ) (x : Fin n → ℝ),
        functional b (A.mulVecLin x) = functional (A.transpose.mulVecLin b) x) ∧
      opNorm maxNorm maxNorm A.mulVecLin = opNorm sumNorm sumNorm A.transpose.mulVecLin := by
  refine ⟨maxNorm_isGreatest, fun φ => ?_, fun a => ⟨(norm_for_max a).2, (norm_for_sum a).2⟩,
    fun A => ⟨(rowSums A).1.2, (rowSums A).2.1.2⟩, fun A => ⟨fun b x => ?_, ?_⟩⟩
  · refine ⟨fun j => φ (Pi.single j 1), fun x => ?_, fun a ha => funext fun j => ?_⟩
    · conv_lhs => rw [pi_eq_sum_univ' x]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    · rw [ha]
      simp [Pi.single_apply]
  · change b ⬝ᵥ A.mulVec x = A.transpose.mulVec b ⬝ᵥ x
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  · exact (rowSums A).1.2.unique (rowSums A.transpose).2.1.2

end Arche.Developments.StickInTheDark.Claim8
