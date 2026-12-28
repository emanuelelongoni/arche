import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Products

open Finset
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Form (n : ℕ) := LinearMap.BilinForm ℝ (Space n)

variable {n : ℕ} {G : Type*} [Group G] [Fintype G]

def ProductLaw (B : Form n) : Prop :=
  (∀ v w, B v w = B w v) ∧ ∀ v, v ≠ 0 → 0 < B v v

private theorem usual : ProductLaw (n := n) (innerₗ (Space n)) :=
  ⟨fun v w => real_inner_comm w v, fun _ h => real_inner_self_pos.mpr h⟩

/-- All strictly positive weights preserve symmetry and positive definiteness. -/
theorem positive {ι : Type*} [Fintype ι] [Nonempty ι] (B : ι → Form n)
    (hB : ∀ i, ProductLaw (B i)) (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    ProductLaw (∑ i, c i • B i) := by
  constructor
  · intro v w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_congr rfl fun i _ => congrArg (fun x : ℝ => c i • x) ((hB i).1 v w)
  · intro v hv
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact sum_pos (fun i _ => mul_pos (hc i) ((hB i).2 v hv)) univ_nonempty

private theorem invariant (a : G →* (Space n ≃ₗ[ℝ] Space n)) :
    ∃ B : Form n, ProductLaw B ∧
      (∀ v w, B v w = (Fintype.card G : ℝ)⁻¹ * ∑ g, inner ℝ (a g v) (a g w)) ∧
      ∀ h v w, B (a h v) (a h w) = B v w := by
  let W : G → Form n := fun g =>
    LinearMap.BilinForm.comp (innerₗ (Space n)) (a g).toLinearMap (a g).toLinearMap
  have good (g : G) : ProductLaw (W g) :=
    ⟨fun v w => usual.1 (a g v) (a g w), fun v hv =>
      usual.2 (a g v) ((a g).map_ne_zero_iff.mpr hv)⟩
  let B : Form n := ∑ g, (Fintype.card G : ℝ)⁻¹ • W g
  have avg (v w : Space n) : B v w = (Fintype.card G : ℝ)⁻¹ * ∑ g, inner ℝ (a g v) (a g w) := by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    rfl
  refine ⟨B, positive W good _ (by intro; positivity), avg, ?_⟩
  intro h v w
  rw [avg, avg]
  congr 1
  simpa only [Equiv.coe_mulRight, map_mul, mul_apply_eq_comp] using
    Equiv.sum_comp (Equiv.mulRight h) (fun g => inner ℝ (a g v) (a g w))

/-- The invariant form is the normalized sum. Weights 2 and −1 applied
to B and 3B show why unrestricted affine combinations fail. -/
theorem certificate (n : ℕ) :
    (∀ a : G →* (Space n ≃ₗ[ℝ] Space n), ∃ B : Form n, ProductLaw B ∧
      (∀ v w, B v w = (Fintype.card G : ℝ)⁻¹ * ∑ g, inner ℝ (a g v) (a g w)) ∧
      ∀ h v w, B (a h v) (a h w) = B v w) ∧
    (1 ≤ n → ∃ B : Form n, ProductLaw B ∧ ProductLaw ((3 : ℝ) • B) ∧
      (2 : ℝ) + (-1) = 1 ∧
      (2 : ℝ) • B + (-1 : ℝ) • ((3 : ℝ) • B) = -B ∧
      ¬ ProductLaw ((2 : ℝ) • B + (-1 : ℝ) • ((3 : ℝ) • B))) := by
  refine ⟨invariant, ?_⟩
  intro hn
  let B : Form n := innerₗ (Space n)
  have e : (2 : ℝ) • B + (-1 : ℝ) • ((3 : ℝ) • B) = -B := by module
  refine ⟨B, usual, ?_, by norm_num, e, ?_⟩
  · constructor
    · intro v w
      simp only [LinearMap.smul_apply, usual.1 v w, B]
    · intro v hv
      exact mul_pos (by norm_num : (0 : ℝ) < 3) (usual.2 v hv)
  · rw [e]
    let i : Fin n := ⟨0,hn⟩
    let v := EuclideanSpace.single i (1 : ℝ)
    have hv : v ≠ 0 := by simp [v]
    intro bad
    exact (neg_neg_of_pos (usual.2 v hv)).not_gt (bad.2 v hv)

end
end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Products
