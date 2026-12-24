import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

open Matrix ComplexConjugate
open scoped TensorProduct ComplexOrder
namespace Arche.Lessons.Examples.Qubit
noncomputable section

/-! ### One qubit -/

abbrev Op := Matrix (Fin 2) (Fin 2) ℂ

def X : Op := !![0, 1; 1, 0]
def Y : Op := !![0, -Complex.I; Complex.I, 0]
def Z : Op := !![1, 0; 0, -1]

/-- A state: positive (semidefinite, hence self-adjoint) with trace 1. -/
def IsState (ρ : Op) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A pure state: `v v*` with a unit vector `v`. -/
def IsPure (ρ : Op) : Prop := ∃ v : Fin 2 → ℂ, star v ⬝ᵥ v = 1 ∧ ρ = vecMulVec v (star v)

/-- The matrix with the coordinates `x, y, z`. -/
def bloch (x y z : ℝ) : Op := (1/2 : ℂ) • (1 + (x : ℂ) • X + (y : ℂ) • Y + (z : ℂ) • Z)

lemma bloch_eq (x y z : ℝ) :
    bloch x y z = !![(1+(z:ℂ))/2, (x-y*Complex.I)/2; (x+y*Complex.I)/2, (1-(z:ℂ))/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bloch, X, Y, Z] <;> ring

lemma bloch_herm (x y z : ℝ) : (bloch x y z).IsHermitian := by
  rw [bloch_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

lemma bloch_trace (x y z : ℝ) : (bloch x y z).trace = 1 := by
  rw [bloch_eq, trace_fin_two_of]; ring

lemma bloch_det (x y z : ℝ) : (bloch x y z).det = ((1/4*(1-x^2-y^2-z^2) : ℝ) : ℂ) := by
  rw [bloch_eq, det_fin_two_of]
  push_cast
  linear_combination ((y : ℂ)^2/4) * Complex.I_sq

/-- Each self-adjoint matrix of trace 1 has this form. -/
lemma exists_bloch {ρ : Op} (h : ρ.IsHermitian) (t : ρ.trace = 1) :
    ∃ x y z : ℝ, ρ = bloch x y z := by
  have r0 : ((ρ 0 0).re : ℂ) = ρ 0 0 := Complex.conj_eq_iff_re.mp (h.apply 0 0)
  have r1 : ((ρ 1 1).re : ℂ) = ρ 1 1 := Complex.conj_eq_iff_re.mp (h.apply 1 1)
  have off : ρ 0 1 = conj (ρ 1 0) := (h.apply 0 1).symm
  rw [trace_fin_two] at t
  refine ⟨2*(ρ 1 0).re, 2*(ρ 1 0).im, (ρ 0 0).re-(ρ 1 1).re, ?_⟩
  rw [bloch_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [r0, r1]; linear_combination (1/2 : ℂ) * t
  · simp only [Fin.zero_eta, Fin.mk_one, off]
    refine (Complex.ext ?_ ?_ : _ = _) <;> simp
    ring
  · refine (Complex.ext ?_ ?_ : _ = _) <;> simp
  · simp [r0, r1]; linear_combination (1/2 : ℂ) * t

lemma bloch_inj {x y z x' y' z' : ℝ} (h : bloch x y z = bloch x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  rw [bloch_eq, bloch_eq] at h
  have a := congrArg Complex.re (congrFun (congrFun h 0) 0)
  have b := congrArg Complex.re (congrFun (congrFun h 1) 0)
  have c := congrArg Complex.im (congrFun (congrFun h 1) 0)
  simp at a b c
  exact ⟨b, c, a⟩

/-- The eigenvalues have the sum 1 and the product `det ρ`. -/
lemma eigen (x y z : ℝ) :
    (bloch_herm x y z).eigenvalues 0 + (bloch_herm x y z).eigenvalues 1 = 1 ∧
    (bloch_herm x y z).eigenvalues 0 * (bloch_herm x y z).eigenvalues 1 =
      1/4*(1-x^2-y^2-z^2) := by
  have t := (bloch_herm x y z).trace_eq_sum_eigenvalues
  have d := (bloch_herm x y z).det_eq_prod_eigenvalues
  rw [bloch_trace, Fin.sum_univ_two] at t
  rw [bloch_det, Fin.prod_univ_two] at d
  constructor
  · have := congrArg Complex.re t
    simpa using this.symm
  · have := congrArg Complex.re d
    norm_num [← Complex.ofReal_mul] at this
    norm_num
    linarith

/-- So both are `≥ 0` exactly if the determinant is. -/
lemma state_iff (x y z : ℝ) : IsState (bloch x y z) ↔ x^2+y^2+z^2 ≤ 1 := by
  obtain ⟨s, p⟩ := eigen x y z
  rw [IsState, and_iff_left (bloch_trace x y z),
    (bloch_herm x y z).posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h
    have := mul_nonneg (h 0) (h 1)
    change 0 ≤ (bloch_herm x y z).eigenvalues 0 * (bloch_herm x y z).eigenvalues 1 at this
    linarith
  · intro h i
    have q : 0 ≤ (bloch_herm x y z).eigenvalues 0 * (bloch_herm x y z).eigenvalues 1 := by
      linarith
    fin_cases i
    · change 0 ≤ (bloch_herm x y z).eigenvalues 0
      by_contra! n
      nlinarith
    · change 0 ≤ (bloch_herm x y z).eigenvalues 1
      by_contra! n
      nlinarith

/-- `v v*` has the determinant 0. If the determinant is 0, the eigenvalues are 1 and 0, and `ρ` is
`v v*` for the unit eigenvector `v` to 1. -/
lemma pure_iff (x y z : ℝ) : IsPure (bloch x y z) ↔ x^2+y^2+z^2 = 1 := by
  constructor
  · rintro ⟨v, _, e⟩
    have d := bloch_det x y z
    rw [e, det_fin_two] at d
    have : ((1/4*(1-x^2-y^2-z^2) : ℝ) : ℂ) = 0 := by
      rw [← d]; simp only [vecMulVec_apply]; ring
    have := Complex.ofReal_eq_zero.mp this
    linarith
  · intro h
    obtain ⟨s, p⟩ := eigen x y z
    let H := bloch_herm x y z
    obtain ⟨k, l, hkl, one, zero⟩ : ∃ k l : Fin 2, (∀ f : Fin 2 → ℂ, ∑ i, f i = f k + f l) ∧
        H.eigenvalues k = 1 ∧ H.eigenvalues l = 0 := by
      have : H.eigenvalues 0 * H.eigenvalues 1 = 0 := by rw [p]; linarith
      rcases mul_eq_zero.mp this with g | g
      · exact ⟨1, 0, fun f => by rw [Fin.sum_univ_two, add_comm], by linarith, g⟩
      · exact ⟨0, 1, fun f => Fin.sum_univ_two f, by linarith, g⟩
    refine ⟨fun i => (H.eigenvectorUnitary : Op) i k, ?_, ?_⟩
    · have := congrFun (congrFun (mem_unitaryGroup_iff'.mp H.eigenvectorUnitary.2) k) k
      rw [Matrix.mul_apply] at this
      simpa only [star_apply, dotProduct, Pi.star_apply, one_apply_eq] using this
    · have := H.spectral_theorem
      conv_lhs => rw [this]
      ext i j
      rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, hkl]
      simp [mul_diagonal, one, zero, vecMulVec_apply, star_apply]

/-! ### Two qubits -/

abbrev H := EuclideanSpace ℂ (Fin 2)

/-- The basis `e₀, e₁`. -/
def e (i : Fin 2) : H := EuclideanSpace.single i 1

/-- The operator `v v*`, that is `w ↦ ⟨v, w⟩ v`. -/
def ket {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v : V) : V →ₗ[ℂ] V :=
  (innerₛₗ ℂ v).smulRight v

/-- The Bell state. -/
def Φ : H ⊗[ℂ] H := (1/(√2 : ℂ)) • (e 0 ⊗ₜ e 0 + e 1 ⊗ₜ e 1)

/-- The measurement of both parts in the basis: `Eᵢ ⊗ Eⱼ` with `Eᵢ = eᵢ eᵢ*`. -/
def both (i j : Fin 2) : H ⊗[ℂ] H →ₗ[ℂ] H ⊗[ℂ] H := TensorProduct.map (ket (e i)) (ket (e j))

lemma inner_e (i : Fin 2) (v : H) : inner ℂ (e i) v = v i := by
  simp [e, EuclideanSpace.inner_single_left]

lemma coord (i j : Fin 2) (v w : H) : inner ℂ (e i ⊗ₜ[ℂ] e j) (v ⊗ₜ[ℂ] w) = v i * w j := by
  rw [TensorProduct.inner_tmul, inner_e, inner_e]

lemma coord_bell (i j : Fin 2) :
    inner ℂ (e i ⊗ₜ[ℂ] e j) Φ = if i = j then 1/(√2 : ℂ) else 0 := by
  rw [Φ]
  refine (inner_smul_right (𝕜 := ℂ) (e i ⊗ₜ[ℂ] e j) _ _).trans ?_
  rw [inner_add_right, coord, coord]
  fin_cases i <;> fin_cases j <;> simp [e]

lemma both_eq (i j : Fin 2) : both i j = ket (e i ⊗ₜ[ℂ] e j) := by
  refine TensorProduct.ext' fun v w => ?_
  simp only [both, ket, TensorProduct.map_tmul, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
    TensorProduct.inner_tmul]
  exact TensorProduct.smul_tmul_smul _ _ _ _

lemma trace_ket {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (v : V) (A : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V (ket v ∘ₗ A) = inner ℂ v (A v) := by
  have : ket v ∘ₗ A = ((innerₛₗ ℂ v) ∘ₗ A).smulRight v := by ext w; simp [ket]
  rw [this, LinearMap.trace_smulRight]; simp

lemma half : (1/(√2 : ℂ)) * (1/(√2 : ℂ)) = 1/2 := by
  rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma prob (i j : Fin 2) :
    LinearMap.trace ℂ _ (ket Φ ∘ₗ both i j) = if i = j then 1/2 else 0 := by
  rw [trace_ket, both_eq]
  simp only [ket, LinearMap.smulRight_apply, innerₛₗ_apply_apply, inner_smul_right]
  rw [← inner_conj_symm Φ, coord_bell]
  split_ifs
  · rw [map_div₀, map_one, Complex.conj_ofReal, half]
  · simp

lemma norm_bell : ‖Φ‖ = 1 := by
  have : inner ℂ Φ Φ = (1 : ℂ) := by
    refine (inner_smul_left (𝕜 := ℂ) (e 0 ⊗ₜ e 0 + e 1 ⊗ₜ e 1) Φ _).trans ?_
    rw [inner_add_left, coord_bell, coord_bell, map_div₀, map_one,
      Complex.conj_ofReal, ite_eq_left rfl, ite_eq_left rfl]
    linear_combination 2 * half
  have e := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) Φ).symm.trans this
  have : ‖Φ‖^2 = 1 := Complex.ofReal_injective (by push_cast; exact e)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg Φ) two_ne_zero).mp this

/-- With the coordinates `v₀w₀·v₁w₁ = v₀w₁·v₁w₀`. -/
lemma not_product (v w : H) : Φ ≠ v ⊗ₜ[ℂ] w := by
  intro h
  have c (i j : Fin 2) := (coord i j v w).symm.trans (h ▸ coord_bell i j)
  have eq : (v 0 * w 0) * (v 1 * w 1) = (v 0 * w 1) * (v 1 * w 0) := by ring
  rw [c, c, c, c] at eq
  simp only [ite_true, ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),
    ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), half] at eq
  norm_num at eq

/-- `v v*` is positive: its quadratic form at `u` is `|⟨v, u⟩|²`. -/
lemma ket_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v : V) :
    (ket v).IsPositive := by
  constructor
  · intro x y
    simp only [ket, LinearMap.smulRight_apply, innerₛₗ_apply_apply, inner_smul_left,
      inner_smul_right, inner_conj_symm]
    ring
  · intro x
    simp only [ket, LinearMap.smulRight_apply, innerₛₗ_apply_apply, inner_smul_left]
    rw [← Complex.normSq_eq_conj_mul_self]
    exact Complex.normSq_nonneg _

/-- ana.quantum.eg-qubit. The matrices of trace 1, the ball and the sphere; the Bell state, the
measurement of both parts (positive operators with the sum 1), its probabilities, and that the
Bell state is not a product. -/
theorem qubit :
    (∀ ρ : Op, ρ.IsHermitian ∧ ρ.trace = 1 ↔ ∃ x y z : ℝ, ρ = bloch x y z) ∧
    (∀ x y z x' y' z' : ℝ, bloch x y z = bloch x' y' z' → x = x' ∧ y = y' ∧ z = z') ∧
    (∀ x y z : ℝ, (bloch x y z).det = ((1/4*(1-x^2-y^2-z^2) : ℝ) : ℂ)) ∧
    (∀ x y z : ℝ, IsState (bloch x y z) ↔ x^2+y^2+z^2 ≤ 1) ∧
    (∀ x y z : ℝ, IsPure (bloch x y z) ↔ x^2+y^2+z^2 = 1) ∧
    ‖Φ‖ = 1 ∧ (∑ i, ∑ j, both i j = 1) ∧
    (∀ i j, (both i j).IsPositive) ∧
    (∀ i j, LinearMap.trace ℂ _ (ket Φ ∘ₗ both i j) = if i = j then 1/2 else 0) ∧
    (LinearMap.trace ℂ _ (ket Φ ∘ₗ both 0 0) + LinearMap.trace ℂ _ (ket Φ ∘ₗ both 1 1) = 1) ∧
    (∀ v w : H, Φ ≠ v ⊗ₜ[ℂ] w) := by
  refine ⟨fun ρ => ⟨fun h => exists_bloch h.1 h.2, ?_⟩, fun _ _ _ _ _ _ => bloch_inj, bloch_det,
    state_iff, pure_iff, norm_bell, ?_,
    fun i j => both_eq i j ▸ ket_pos _, prob, ?_, not_product⟩
  · rintro ⟨x, y, z, rfl⟩
    exact ⟨bloch_herm x y z, bloch_trace x y z⟩
  · have id (v : H) : v 0 • e 0 + v 1 • e 1 = v := by
      ext i; fin_cases i <;> simp [e]
    refine TensorProduct.ext' fun v w => ?_
    conv_rhs => rw [← id v, ← id w]
    simp only [Fin.sum_univ_two, both, ket, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.smulRight_apply, innerₛₗ_apply_apply, inner_e, one_apply_eq_self,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  · rw [prob, prob]; norm_num

end
end Arche.Lessons.Examples.Qubit
