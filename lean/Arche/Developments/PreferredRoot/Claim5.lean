import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order

set_option autoImplicit false

namespace Arche.Developments.PreferredRoot.Claim5

open scoped MatrixOrder ComplexOrder

/-!
Certificate for the claim `m5` of `dev.lin.spectral.root.the-preferred-root`, stated in the problem
"A cloud of points and its shape". A positive operator is Mathlib's `LinearMap.IsPositive`: it is
self-adjoint and its form has no negative value.
-/

/-- The space `R^n` with its usual inner product. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n m : ℕ}

/-- The operator of the cloud: `C v = (1/m) ∑ ⟨v, x_i⟩ x_i`. -/
noncomputable def cloud (x : Fin m → V n) : V n →ₗ[ℝ] V n where
  toFun v := (1 / m : ℝ) • ∑ i, inner ℝ v (x i) • x i
  map_add' v w := by simp only [inner_add_left, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' a v := by
    simp only [real_inner_smul_left, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

/-- The defining formula. -/
theorem cloud_apply (x : Fin m → V n) (v : V n) :
    cloud x v = (1 / m : ℝ) • ∑ i, inner ℝ v (x i) • x i := rfl

/-- The form of `C` with two vectors. -/
theorem inner_cloud (x : Fin m → V n) (v w : V n) :
    inner ℝ (cloud x v) w = (1 / m : ℝ) * ∑ i, inner ℝ v (x i) * inner ℝ (x i) w := by
  simp only [cloud_apply, real_inner_smul_left, sum_inner]

/-- The form of `C` is the average of the squares. -/
theorem inner_cloud_self (x : Fin m → V n) (v : V n) :
    inner ℝ (cloud x v) v = (1 / m : ℝ) * ∑ i, inner ℝ (x i) v ^ 2 := by
  rw [inner_cloud]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (x i) v, sq]

/-- `C` is positive. -/
theorem cloud_pos (x : Fin m → V n) : (cloud x).IsPositive := by
  refine (LinearMap.isPositive_iff _).2 ⟨fun v w => ?_, fun v => ?_⟩
  · rw [real_inner_comm (cloud x w) v, inner_cloud, inner_cloud]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm (x i) v, real_inner_comm (x i) w, mul_comm]
  · rw [inner_cloud_self]
    positivity

/-- `C v = 0` exactly if `v` is perpendicular to all points. -/
theorem cloud_eq_zero_iff (hm : 1 ≤ m) (x : Fin m → V n) (v : V n) :
    cloud x v = 0 ↔ ∀ i, inner ℝ (x i) v = 0 := by
  constructor
  · intro h
    have h1 := inner_cloud_self x v
    have hm' : (0 : ℝ) < 1 / m := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    rw [h, inner_zero_left, eq_comm, mul_eq_zero, or_iff_right hm'.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h1
    exact fun i => pow_eq_zero_iff two_ne_zero |>.1 (h1 i (Finset.mem_univ i))
  · intro h
    rw [cloud_apply, Finset.sum_eq_zero, smul_zero]
    intro i _
    rw [real_inner_comm, h i, zero_smul]

/-- `C` is invertible exactly if the points span the space. -/
theorem isUnit_cloud_iff (hm : 1 ≤ m) (x : Fin m → V n) :
    IsUnit (cloud x) ↔ Submodule.span ℝ (Set.range x) = ⊤ := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, ← Submodule.orthogonal_eq_bot_iff]
  suffices h : LinearMap.ker (cloud x) = (Submodule.span ℝ (Set.range x))ᗮ by rw [h]
  ext v
  rw [LinearMap.mem_ker, cloud_eq_zero_iff hm, Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨i, rfl⟩ := hu; exact h i
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul a b _ hb => rw [real_inner_smul_left, hb, mul_zero]
  · exact fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩)

/-- A positive operator on `R^n` has exactly one positive root. -/
theorem existsUnique_root {T : V n →ₗ[ℝ] V n} (hT : T.IsPositive) :
    ∃! R : V n →ₗ[ℝ] V n, R.IsPositive ∧ R * R = T := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let F := LinearMap.toMatrixOrthonormal b
  have hF : ∀ S : V n →ₗ[ℝ] V n, S.IsPositive ↔ 0 ≤ F S := fun S => by
    rw [Matrix.nonneg_iff_posSemidef]
    exact (LinearMap.posSemidef_toMatrix_iff b).symm
  have hT' := (hF T).1 hT
  have hinj : Function.Injective F := EquivLike.injective F
  refine ⟨F.symm (CFC.sqrt (F T)), ⟨(hF _).2 ?_, hinj ?_⟩, ?_⟩
  · rw [F.apply_symm_apply]
    exact CFC.sqrt_nonneg _
  · rw [map_mul, F.apply_symm_apply, CFC.sqrt_mul_sqrt_self _ hT']
  · rintro R ⟨hR, h⟩
    refine hinj ?_
    rw [F.apply_symm_apply]
    exact (CFC.sqrt_unique (by rw [← map_mul, h]) ((hF R).1 hR)).symm

/-- After the change by `W`, the inverse of a positive root of `C`, the operator of the cloud is
the identity. -/
theorem whitened (x : Fin m → V n) {R W : V n →ₗ[ℝ] V n} (hR : R.IsPositive)
    (hRC : R * R = cloud x) (hWR : W * R = 1) (hRW : R * W = 1) (v : V n) :
    (1 / m : ℝ) • ∑ i, inner ℝ v (W (x i)) • W (x i) = v := by
  have h1 : ∀ u, W (R u) = u := fun u => LinearMap.congr_fun hWR u
  have h2 : ∀ u, R (W u) = u := fun u => LinearMap.congr_fun hRW u
  have hW : ∀ u w, inner ℝ u (W w) = inner ℝ (W u) w := fun u w => by
    conv_lhs => rw [← h2 u]
    rw [hR.isSymmetric, h2]
  have h3 : (1 / m : ℝ) • ∑ i, inner ℝ v (W (x i)) • W (x i) = W (cloud x (W v)) := by
    simp only [cloud_apply, map_smul, map_sum, hW]
  rw [h3, ← hRC]
  change W (R (R (W v))) = v
  rw [h1, h2]

/-- The claim `m5`. -/
theorem certificate {n m : ℕ} (hm : 1 ≤ m) (x : Fin m → V n) :
    -- the operator, its form, and that it is positive
    (∀ v, cloud x v = (1 / m : ℝ) • ∑ i, inner ℝ v (x i) • x i) ∧
    (∀ v, inner ℝ (cloud x v) v = (1 / m : ℝ) * ∑ i, inner ℝ (x i) v ^ 2) ∧
    (cloud x).IsPositive ∧
    -- it is invertible exactly if the points span the space
    (IsUnit (cloud x) ↔ Submodule.span ℝ (Set.range x) = ⊤) ∧
    -- it has exactly one positive root
    (∃! R : V n →ₗ[ℝ] V n, R.IsPositive ∧ R * R = cloud x) ∧
    -- if it is invertible, the positive root `R` has an inverse, and with this inverse `W` the
    -- new cloud has the identity as its operator
    (IsUnit (cloud x) → ∀ R : V n →ₗ[ℝ] V n, R.IsPositive → R * R = cloud x →
      IsUnit R ∧ ∀ W : V n →ₗ[ℝ] V n, W * R = 1 → R * W = 1 →
        ∀ v, (1 / m : ℝ) • ∑ i, inner ℝ v (W (x i)) • W (x i) = v) := by
  refine ⟨cloud_apply x, inner_cloud_self x, cloud_pos x, isUnit_cloud_iff hm x,
    existsUnique_root (cloud_pos x), fun hC R hR hRC => ⟨?_, fun W h1 h2 => ?_⟩⟩
  · rw [← hRC] at hC
    exact ((Commute.refl R).isUnit_mul_iff.1 hC).1
  · exact whitened x hR hRC h1 h2

end Arche.Developments.PreferredRoot.Claim5
