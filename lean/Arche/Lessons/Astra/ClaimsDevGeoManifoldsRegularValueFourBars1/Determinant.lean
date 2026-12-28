import Mathlib
import Arche.Lessons.Manifolds.Orthogonal

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Determinant

open scoped Manifold ContDiff Matrix
open Arche.Lessons.Manifolds.Submanifolds Arche.Lessons.Manifolds.RegularValue
open Arche.Lessons.Manifolds.Orthogonal (Mat m finrank_mat)
open Polynomial
noncomputable section

variable {n : ℕ}

def d (A : Mat n) : ℝ := (m A).det
def level (n : ℕ) : Set (Mat n) := {A | (m A).det = 1}
def unit (n : ℕ) : Mat n := (1 : Matrix (Fin n) (Fin n) ℝ)

lemma smooth : ContDiff ℝ ∞ (d (n := n)) := by
  let L (i j : Fin n) : Mat n →ₗ[ℝ] ℝ :=
    { toFun := fun A => m A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  unfold d
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ?_
  have hp : ContDiff ℝ ∞ (fun A : Mat n => ∏ i, m A (σ i) i) :=
    contDiff_prod fun i _ => (L (σ i) i).toContinuousLinearMap.contDiff
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa only [h,one_smul] using hp
  · simpa [h] using hp.neg

lemma line (A H : Mat n) :
    HasDerivAt (fun t : ℝ => d (A + t • H)) (fderiv ℝ d A H) 0 := by
  have hc : HasDerivAt (fun t : ℝ => A + t • H) ((1 : ℝ) • H) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add A
  rw [one_smul] at hc
  exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => A + t • H) (l := d) 0
    (by simpa using (smooth.differentiable (by simp) A).hasFDerivAt) hc

lemma radial (A : Mat n) (h : d A = 1) : fderiv ℝ d A A = n := by
  have e : (fun t : ℝ => d (A + t • A)) = fun t => (1 + t)^n := by
    funext t
    change (m A + t • m A).det = _
    rw [show m A + t • m A = (1 + t) • m A by rw [add_smul,one_smul],
      Matrix.det_smul,Fintype.card_fin]
    rw [show (m A).det = 1 from h,mul_one]
  have h₁ := line A A
  rw [e] at h₁
  simpa using h₁.unique (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow n)

lemma trace (H : Mat n) : fderiv ℝ d (unit n) H = (m H).trace := by
  let p := (1 + (X : ℝ[X]) • (m H).map C).det
  have e : (fun t : ℝ => d (unit n + t • H)) = fun t => p.eval t := by
    funext t
    change (1 + t • m H).det = _
    unfold p
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h] <;> ring
  have h := line (unit n) H
  rw [e] at h
  exact (h.unique (p.hasDerivAt 0)).trans (Matrix.derivative_det_one_add_X_smul (m H))

lemma regular (hn : 2 ≤ n) : IsRegularValue 𝓘(ℝ, Mat n) 𝓘(ℝ, ℝ) (d (n := n)) 1 := by
  intro A h (r : ℝ)
  refine ⟨(r / n) • A, ?_⟩
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ d A ((r / n) • A) = r
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [map_smul,radial A h,smul_eq_mul,div_mul_cancel₀ _ hn0]

lemma noncompact (hn : 2 ≤ n) : ¬ IsCompact (level n) := by
  intro h
  obtain ⟨R,b⟩ := h.isBounded.exists_norm_le
  let r := |R| + 1
  have hr : 0 < r := by unfold r; positivity
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  have ne : i ≠ j := by simp [i,j]
  let a := fun k : Fin n => (if k = i then r else 1) * (if k = j then r⁻¹ else 1)
  let A : Mat n := Matrix.diagonal a
  have mem : A ∈ level n := by
    change (Matrix.diagonal a).det = 1
    rw [Matrix.det_diagonal]
    unfold a
    rw [Finset.prod_mul_distrib]
    simp [hr.ne']
  have hb := b A mem
  have x := (Matrix.norm_le_iff (A := m A) ((norm_nonneg A).trans hb)).mp hb i i
  change ‖Matrix.diagonal a i i‖ ≤ R at x
  simp [a,ne,Real.norm_eq_abs,abs_of_pos hr] at x
  unfold r at x
  linarith [le_abs_self R]

theorem certificate (n : ℕ) (hn : 2 ≤ n) :
    unit n ∈ level n ∧
    IsSubmanifold 𝓘(ℝ, Mat n) (n^2 - 1) 1 (level n) ∧ ¬ IsCompact (level n) ∧
    TangentVectors 𝓘(ℝ, Mat n) (level n) (unit n) = {H : Mat n | (m H).trace = 0} := by
  have u : unit n ∈ d ⁻¹' {1} := Matrix.det_one
  have hf : ContMDiff 𝓘(ℝ, Mat n) 𝓘(ℝ, ℝ) ∞ d := smooth.contMDiff
  obtain ⟨_,sub,_,tan⟩ := regularValue hf (regular hn) ⟨_,u⟩
  rw [finrank_mat,Module.finrank_self,← sq] at sub
  refine ⟨u,sub,noncompact hn,?_⟩
  rw [show level n = d ⁻¹' {1} by rfl,tan _ u]
  refine Set.ext fun (H : Mat n) => ?_
  change @Eq ℝ (mfderiv 𝓘(ℝ, Mat n) 𝓘(ℝ, ℝ) d (unit n) H) 0 ↔ (m H).trace = 0
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ d (unit n) H = 0 ↔ (m H).trace = 0
  rw [trace]

end
end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Determinant
