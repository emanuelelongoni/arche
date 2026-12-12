import Mathlib
import Arche.Lessons.Linear.EulerRotation
import Arche.Lessons.Linear.ReflectionsGenerate

namespace Arche.Lessons.Linear.EulerByReflections

open Matrix Module WithLp EulerRotation ReflectionsGenerate
open scoped RealInnerProductSpace

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "V" => Fin 3 → ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "SO" => specialOrthogonalGroup (Fin 3) ℝ

/-- grp.linear.euler-rotation-theorem.proof-two-reflections-share-a-line.
Auxiliary bridge between matrix coordinates and Euclidean isometries. -/
private theorem bridge (A : M) (ha : A ∈ SO) :
    ∃ B : E ≃ₗᵢ[ℝ] E, LinearMap.det B.toLinearMap = 1 ∧
      ∀ x : E, ofLp (B x) = A *ᵥ ofLp x := by
  have left := (mem_orthogonalGroup_iff' _ _).mp ha.1
  have right := (mem_orthogonalGroup_iff _ _).mp ha.1
  let f : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap (toLpLin 2 2 A) (toLpLin 2 2 Aᵀ)
    (by rw [← toLpLin_mul_same, right, toLpLin_one])
    (by rw [← toLpLin_mul_same, left, toLpLin_one])
  have norm (x : E) : ‖f x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change (A *ᵥ ofLp x) ⬝ᵥ (A *ᵥ ofLp x) = _
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, left, one_mulVec]
  let B : E ≃ₗᵢ[ℝ] E := ⟨f, norm⟩
  refine ⟨B, ?_, fun _ => rfl⟩
  exact (LinearMap.det_toLpLin 2 A).trans ha.2

/-- grp.linear.euler-rotation-theorem.proof-two-reflections-share-a-line.
Two mirrors have a common fixed direction, even when they coincide. -/
theorem eulerByReflections (A : M) (ha : A ∈ SO) :
    (∃ u : V, u ⬝ᵥ u = 1 ∧ A *ᵥ u = u) ∧
    ∀ u : V, u ⬝ᵥ u = 1 → A *ᵥ u = u → RotationFacts A u := by
  obtain ⟨B, detB, coords⟩ := bridge A ha
  have dim : finrank ℝ E = 3 := by simp
  -- two-mirrors
  obtain ⟨a, b, ha', hb', factors⟩ := twoReflections B dim detB
  -- common-line (core)
  have common : ∃ u : V, u ⬝ᵥ u = 1 ∧ A *ᵥ u = u := by
    let T : E →ₗ[ℝ] (Fin 2 → ℝ) := tests ![a, b]
    have hr : finrank ℝ (LinearMap.range T) ≤ 2 := by
      simpa using (LinearMap.range T).finrank_le
    have := T.finrank_range_add_finrank_ker
    have pos : 0 < finrank ℝ (LinearMap.ker T) := by omega
    let := nontrivial_of_finrank_pos pos
    obtain ⟨y, hy⟩ := exists_ne (0 : LinearMap.ker T)
    let x : E := y
    have hx : x ≠ 0 := fun h => hy (Subtype.ext h)
    have eq : T x = 0 := y.property
    have sa := ((mirrorFacts a ha').2.1 x).mpr (congrFun eq 0)
    have sb := ((mirrorFacts b hb').2.1 x).mpr (congrFun eq 1)
    have fix : B x = x := by
      rw [factors]
      exact (congrArg (mirror a) sb).trans sa
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hx]
    have he : B u = u := by unfold u; rw [map_smul, fix]
    refine ⟨ofLp u, ?_, by rw [← coords, he]⟩
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hu, one_pow] using real_inner_self_eq_norm_sq u
  -- normal-form
  exact ⟨common, rotation A ha⟩

end Arche.Lessons.Linear.EulerByReflections
