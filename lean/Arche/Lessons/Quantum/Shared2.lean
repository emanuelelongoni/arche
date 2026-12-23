import Arche.Lessons.Quantum.Shared

/-! The operator that exchanges two factors, and its eigenvalue `-1`: used by ana.quantum.kraus.proof
and ana.quantum.peres.proof. The measurement in the standard basis: used by
ana.quantum.deutsch-jozsa.proof and ana.quantum.grover.proof. -/

open Matrix
open scoped Kronecker ComplexOrder
open Arche.Lessons.Quantum.Shared

noncomputable section
namespace Arche.Lessons.Quantum.Shared2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `J = ∑ e_ji ⊗ e_ij`. -/
def exchange (ι : Type*) [Fintype ι] [DecidableEq ι] : Op (ι × ι) :=
  ∑ i : ι, ∑ j : ι, single j i (1 : ℂ) ⊗ₖ single i j (1 : ℂ)

theorem exchange_apply (p q : ι × ι) :
    exchange ι p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [exchange, Matrix.sum_apply, kroneckerMap_apply, single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single c, Finset.sum_eq_single a]
  · by_cases h : a = d <;> by_cases h' : b = c <;> simp [h, h', eq_comm]
  · intro j _ hj
    simp [hj]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- `J` exchanges the coordinates. -/
theorem exchange_mulVec (x : ι × ι → ℂ) (p : ι × ι) : (exchange ι *ᵥ x) p = x (p.2, p.1) := by
  simp only [mulVec, dotProduct, exchange_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · simp
  · rintro ⟨c, d⟩ _ h
    refine ite_eq_right ?_
    rintro ⟨h1, h2⟩
    exact h (by simp_all)
  · simp

/-- `J (v ⊗ w) = w ⊗ v`. -/
theorem exchange_tmul (v w : ι → ℂ) : exchange ι *ᵥ tmul v w = tmul w v := by
  ext p
  rw [exchange_mulVec]
  exact mul_comm _ _

/-- `e₁ ⊗ e₂ - e₂ ⊗ e₁`. -/
def anti : Fin 2 × Fin 2 → ℂ :=
  tmul (Pi.single 0 1) (Pi.single 1 1) - tmul (Pi.single 1 1) (Pi.single 0 1)

theorem anti_ne : anti ≠ 0 := by
  intro h
  have := congrFun h (0, 1)
  simp [anti, tmul] at this

/-- `J` has the eigenvalue `-1`. -/
theorem exchange_anti : exchange (Fin 2) *ᵥ anti = -anti := by
  rw [anti, mulVec_sub, exchange_tmul, exchange_tmul, neg_sub]

omit [DecidableEq ι] in
/-- An operator with a negative eigenvalue is not positive. -/
theorem not_pos {A : Op ι} {x : ι → ℂ} (hx : x ≠ 0) {c : ℝ} (hc : c < 0)
    (h : A *ᵥ x = (c : ℂ) • x) : ¬ A.PosSemidef := by
  intro hA
  have h1 := hA.dotProduct_mulVec_nonneg x
  have h2 : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.mpr hx
  rw [h, dotProduct_smul, smul_eq_mul] at h1
  have h3 : (c : ℂ) * (star x ⬝ᵥ x) < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hc) h2
  exact absurd h1 (not_le_of_gt h3)

/-! ### The measurement in the standard basis `e_x` -/

theorem standard_orthonormal : Shared.Orthonormal fun x : ι => (Pi.single x 1 : ι → ℂ) := by
  intro x y
  by_cases h : x = y
  · subst h; simp
  · simp [h]

theorem standard_measurement : IsMeasurement fun x : ι => ketbra (Pi.single x 1 : ι → ℂ) :=
  basis_measurement standard_orthonormal rfl

/-- In the state `v` the outcome `x` has the probability `|v x|²`. -/
theorem prob_coord (v : ι → ℂ) (x : ι) :
    mean (ketbra v) (ketbra (Pi.single x 1)) = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
  rw [mean_ketbra, ketbra_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : star (Pi.single x (1 : ℂ)) ⬝ᵥ v = v x := by
    rw [← Pi.single_star, star_one, single_dotProduct, one_mul]
  have h2 : star v ⬝ᵥ Pi.single x (1 : ℂ) = star (v x) := by
    rw [dotProduct_single, mul_one, Pi.star_apply]
  rw [h1, h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end Arche.Lessons.Quantum.Shared2
