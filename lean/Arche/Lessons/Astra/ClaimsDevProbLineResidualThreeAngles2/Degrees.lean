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
      z ⬝ᵥ ((LinearMap.id - P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) z) := by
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

def repeated : ℝ →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def line (x : Fin 10 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 10 → ℝ) where
  toFun u i := u 0 + u 1 * x i
  map_add' u v := by ext; simp; ring
  map_smul' a u := by ext; simp; ring

def groups : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 × Fin 4 → ℝ) where
  toFun u i := u i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def parabola (x : Fin 6 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun u i := u 0 + u 1 * x i + u 2 * x i ^ 2
  map_add' u v := by ext; simp; ring
  map_smul' a u := by ext; simp; ring

theorem degrees_of_freedom (x : Fin 10 → ℝ) (hx : ∃ i j, x i ≠ x j)
    (y : Fin 6 → ℝ) (hy : Function.Injective y) :
    Answer repeated 1 7 ∧ Answer (line x) 2 8 ∧
    Answer groups 3 9 ∧ Answer (parabola y) 3 3 := by
  refine ⟨answer _ _ _ ?_ (by simp) (by simp) (by decide),
    answer _ _ _ ?_ (by simp) (by simp) (by decide),
    answer _ _ _ ?_ (by simp) (by simp) (by decide),
    answer _ _ _ ?_ (by simp) (by simp) (by decide)⟩
  · intro a b h
    exact congrFun h 0
  · obtain ⟨i, j, hne⟩ := hx
    intro a b h
    have e (k) : a 0 + a 1 * x k = b 0 + b 1 * x k := congrFun h k
    have hd : (a 1 - b 1) * (x i - x j) = 0 := by linarith [e i, e j]
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hne))
    have h0 := e i
    rw [h1] at h0
    funext k
    fin_cases k
    · exact add_right_cancel h0
    · exact h1
  · intro a b h
    funext i
    exact congrFun h (i, 0)
  · intro a b h
    have e (i) : a 0 + a 1 * y i + a 2 * y i ^ 2 =
        b 0 + b 1 * y i + b 2 * y i ^ 2 := congrFun h i
    have step (i : Fin 6) (hi : i ≠ 0) :
        a 1 - b 1 + (a 2 - b 2) * (y i + y 0) = 0 := by
      apply (mul_eq_zero.mp (show (a 1 - b 1 + (a 2 - b 2) * (y i + y 0)) *
        (y i - y 0) = 0 by linarith [e i, e 0])).resolve_right
      exact sub_ne_zero.mpr (hy.ne hi)
    have h10 := step 1 (by decide)
    have h20 := step 2 (by decide)
    have hd : (a 2 - b 2) * (y 1 - y 2) = 0 := by linarith
    have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right
      (sub_ne_zero.mpr (hy.ne (by decide))))
    rw [h2, sub_self, zero_mul, add_zero] at h10
    have h1 := sub_eq_zero.mp h10
    have h0 := e 0
    rw [h1, h2] at h0
    funext k
    fin_cases k
    · exact add_right_cancel (add_right_cancel h0)
    · exact h1
    · exact h2

end
end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Degrees
