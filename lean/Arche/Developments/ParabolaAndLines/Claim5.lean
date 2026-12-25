import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace Arche.Developments.ParabolaAndLines.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.nearest.steps.parabola-and-lines`, stated in the problem
"A distance made of determinants".
-/

open Matrix

section General

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- `G(v_1, ..., v_k)`: the determinant of the table of all products. The entry in the row `i` and
the column `j` is the product `⟨v j, v i⟩` of the page, which is linear in the first place. Mathlib's
`inner` is linear in the second place, so there it is written `inner 𝕜 (v i) (v j)`. -/
noncomputable def G (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {k : ℕ} (v : Fin k → V) : 𝕜 :=
  (Matrix.of fun i j => inner 𝕜 (v i) (v j)).det

/-- The distance of `x` from the subspace `U`: the greatest lower bound of all distances from
points of `U`. -/
noncomputable def distance (U : Submodule 𝕜 V) (x : V) : ℝ := Metric.infDist x (U : Set V)

/-- The formula. It holds also if the vectors are not independent. -/
theorem G_snoc {k : ℕ} (v : Fin k → V) (x : V) :
    G 𝕜 (Fin.snoc v x : Fin (k + 1) → V) =
      G 𝕜 v * ((distance (Submodule.span 𝕜 (Set.range v)) x ^ 2 : ℝ) : 𝕜) := by
  let U := Submodule.span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  let w : Fin (k + 1) → V := Fin.snoc v x
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 := Matrix.of fun i j => inner 𝕜 (w i) (w j)
  -- the table with the products with `y` in the last column
  let N : V → Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
    fun y => M.updateCol (Fin.last k) fun i => inner 𝕜 (w i) y
  have hM : N x = M := by
    ext i j
    by_cases hj : j = Fin.last k
    · subst hj
      simp [N, M, w]
    · simp [N, hj]
  have hadd : ∀ y z, (N (y + z)).det = (N y).det + (N z).det := fun y z => by
    simp only [N, inner_add_right]
    exact det_updateCol_add _ _ _ _
  have hsmul : ∀ (a : 𝕜) y, (N (a • y)).det = a * (N y).det := fun a y => by
    simp only [N, inner_smul_right]
    exact det_updateCol_smul _ _ _ _
  have hU : ∀ y ∈ U, (N y).det = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      refine det_zero_of_column_eq (Fin.castSucc_lt_last j).ne fun i => ?_
      simp [N, M, w, (Fin.castSucc_lt_last j).ne]
    | zero => simpa using hsmul 0 0
    | add y z _ _ hy hz => rw [hadd, hy, hz, add_zero]
    | smul a y _ hy => rw [hsmul, hy, mul_zero]
  let p := U.starProjection x
  have hp : p ∈ U := U.starProjection_apply_mem x
  have hr : ∀ u ∈ U, inner 𝕜 u (x - p) = 0 := fun u hu =>
    inner_eq_zero_symm.1 (U.starProjection_inner_eq_zero x u hu)
  have hd : inner 𝕜 x (x - p) = ((distance U x ^ 2 : ℝ) : 𝕜) := by
    have h1 : inner 𝕜 x (x - p) = inner 𝕜 (x - p) (x - p) := by
      rw [inner_sub_left x p, hr p hp, sub_zero]
    rw [h1, inner_self_eq_norm_sq_to_K, distance, ← U.dist_starProjection_eq_infDist, dist_eq_norm]
    push_cast
    rfl
  have hlast : (N (x - p)).det = ((distance U x ^ 2 : ℝ) : 𝕜) * G 𝕜 v := by
    rw [det_succ_column _ (Fin.last k), Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
    · have h2 : (N (x - p)).submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
          Matrix.of fun i j => inner 𝕜 (v i) (v j) := by
        ext i j
        simp [N, M, w, (Fin.castSucc_lt_last j).ne]
      rw [h2]
      simp only [N, updateCol_self, w, Fin.snoc_last, hd, G]
      rw [Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    · intro i _
      have h3 : N (x - p) i.castSucc (Fin.last k) = 0 := by
        simp only [N, updateCol_self, w, Fin.snoc_castSucc]
        exact hr _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [h3, mul_zero, zero_mul]
  change M.det = _
  rw [← hM, ← add_sub_cancel p x, hadd, hU p hp, zero_add, add_sub_cancel p x, hlast, mul_comm]

end General

/-- The claim `m5`. -/
theorem certificate :
    -- the formula, and the determinant by which one divides is not `0`
    (∀ (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (k : ℕ)
      (v : Fin k → V) (x : V), LinearIndependent 𝕜 v →
      G 𝕜 v ≠ 0 ∧
      G 𝕜 (Fin.snoc v x : Fin (k + 1) → V) =
        G 𝕜 v * ((distance (Submodule.span 𝕜 (Set.range v)) x ^ 2 : ℝ) : 𝕜)) ∧
    -- the example
    distance (Submodule.span ℝ {!₂[1, 1, 0], !₂[0, 1, 1]})
      (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = 1 / √3 := by
  refine ⟨fun 𝕜 V _ _ _ k v x h => ⟨det_gram_ne_zero_iff_linearIndependent.2 h, G_snoc v x⟩, ?_⟩
  have h := G_snoc (𝕜 := ℝ) ![(!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 1]] !₂[1, 0, 0]
  rw [range_cons_cons_empty] at h
  have h2 : G ℝ ![(!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 1]] = 3 := by
    simp [G, det_fin_two, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have h3 : G ℝ (Fin.snoc ![(!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 1]] !₂[1, 0, 0] :
      Fin 3 → EuclideanSpace ℝ (Fin 3)) = 1 := by
    have e : (Fin.snoc ![(!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 1]] !₂[1, 0, 0] :
        Fin 3 → EuclideanSpace ℝ (Fin 3)) = ![!₂[1, 1, 0], !₂[0, 1, 1], !₂[1, 0, 0]] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    simp [G, det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  rw [h2, h3] at h
  have h4 : distance (Submodule.span ℝ {!₂[1, 1, 0], !₂[0, 1, 1]})
      (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ^ 2 = 1 / 3 := by
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    linarith
  have h5 : 0 ≤ distance (Submodule.span ℝ {!₂[1, 1, 0], !₂[0, 1, 1]})
      (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := Metric.infDist_nonneg
  rw [← Real.sqrt_sq h5, h4, Real.sqrt_div zero_le_one,
    Real.sqrt_one]

end Arche.Developments.ParabolaAndLines.Claim5
