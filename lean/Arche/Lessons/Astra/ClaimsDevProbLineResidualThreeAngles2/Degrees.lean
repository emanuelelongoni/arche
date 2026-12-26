import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Degrees

open MeasureTheory Module Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma formula {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ε : Ω → ι → ℝ) (v : ℝ)
    (hint : ∀ i j, Integrable (fun ω => ε ω i * ε ω j) μ)
    (hcov : ∀ i j, (∫ ω, ε ω i * ε ω j ∂μ) = if i = j then v else 0)
    (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    (∫ ω, ε ω ⬝ᵥ Q (ε ω) ∂μ) = LinearMap.trace ℝ _ Q * v := by
  let A := LinearMap.toMatrix' Q
  have he (ω : Ω) : ε ω ⬝ᵥ Q (ε ω) =
      ∑ i, ∑ j, A i j * (ε ω i * ε ω j) := by
    have hh : Q (ε ω) = A *ᵥ ε ω := by simp [A]
    rw [hh]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul (A i j))]
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι), LinearMap.toMatrix_eq_toMatrix',
    Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hint i j).const_mul (A i j))]
  simp [integral_const_mul, hcov, A]

/-- The expected RSS divided by d, for all orthogonal fits onto W. With centered
errors the covariance hypothesis is precisely the matrix of second moments. -/
def Unbiased (W : Submodule ℝ (ι → ℝ)) (d : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : Ω → ι → ℝ) (v : ℝ),
    (∀ i j, Integrable (fun ω => ε ω i * ε ω j) μ) →
    (∀ i j, (∫ ω, ε ω i * ε ω j ∂μ) = if i = j then v else 0) →
    ∀ (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)), LinearMap.IsProj W P →
    (∀ z, P z ⬝ᵥ (z - P z) = 0) →
    ∀ m ∈ W, (∫ ω, (∑ i, ((m + ε ω) i - P (m + ε ω) i)^2) / (d : ℝ) ∂μ) = v

def Answer {B : Type} [AddCommGroup B] [Module ℝ B]
    (X : B →ₗ[ℝ] (ι → ℝ)) (r d : ℕ) : Prop :=
  finrank ℝ (LinearMap.range X) = r ∧ Fintype.card ι - r = d ∧
    Unbiased (LinearMap.range X) d

private lemma answer {B : Type} [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    (X : B →ₗ[ℝ] (ι → ℝ)) (r d : ℕ) (hinj : Function.Injective X)
    (hr : finrank ℝ B = r) (hd : Fintype.card ι - r = d) (hp : 0 < d) :
    Answer X r d := by
  have rk := (LinearMap.finrank_range_of_inj hinj).trans hr
  refine ⟨rk, hd, ?_⟩
  intro Ω _ μ _ ε v hint hcov P hP hort m hm
  have eq (z : ι → ℝ) : (∑ i, ((m + z) i - P (m + z) i)^2) =
      z ⬝ᵥ (LinearMap.id - P) z := by
    change (∑ i, ((m + z - P (m + z)) i)^2) = z ⬝ᵥ (z - P z)
    rw [map_add, hP.map_id m hm, add_sub_add_left_eq_sub]
    simp_rw [sq]
    change (z - P z) ⬝ᵥ (z - P z) = _
    rw [sub_dotProduct, hort, sub_zero]
  simp_rw [eq]
  rw [integral_div, formula μ ε v hint hcov, map_sub, LinearMap.trace_id, hP.trace, rk,
    Module.finrank_pi, ← hd, Nat.cast_sub (show r ≤ Fintype.card ι by omega)]
  have h : (0 : ℝ) < Fintype.card ι - (r : ℝ) := sub_pos.mpr (by exact_mod_cast
    (show r < Fintype.card ι by omega))
  field_simp
