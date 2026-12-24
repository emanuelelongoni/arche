import Arche.Lessons.Quantum.Shared

/-! ana.quantum.teleportation.proof. -/

open Matrix
open scoped Kronecker ComplexOrder
open Arche.Lessons.Quantum.Shared

noncomputable section
namespace Arche.Lessons.Quantum.Teleportation

/-- One qubit. -/
abbrev Q := Fin 2

/-- `U₁ = 1`, `U₂ = X`, `U₃ = Z`, `U₄ = XZ`. -/
def U : Fin 4 → Op Q := ![1, X, Z, X * Z]

/-- `B_j = (U_j ⊗ 1) Φ`. -/
def B (j : Fin 4) : Q × Q → ℂ := (U j ⊗ₖ (1 : Op Q)) *ᵥ bell

/-- `B_j = (∑ U_j e_i ⊗ e_i) / √2`, in coordinates. -/
theorem B_apply (j : Fin 4) (i k : Q) : B j (i, k) = rt⁻¹ * U j i k := by
  simp only [B, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, bell_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro l _ hl
    exact Finset.sum_eq_zero fun m _ => by
      by_cases h : k = m
      · subst h; simp [hl]
      · simp [h]
  · simp

theorem half : star rt⁻¹ * rt⁻¹ = 1 / 2 := by
  rw [star_inv₀, rt_star, ← mul_inv, rt_mul]
  norm_num

/-- `⟨B_j, B_k⟩ = tr (U_j* U_k) / 2`. -/
theorem B_inner (j k : Fin 4) : star (B j) ⬝ᵥ B k = 1 / 2 * ((U j)ᴴ * U k).trace := by
  rw [trace_sum_diag, ← half, dotProduct, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.star_apply, B_apply, B_apply, star_mul', conjTranspose_apply]
  ring

/-- `X`, `Z`, `XZ` and their products have the trace 0. -/
theorem U_trace (j k : Fin 4) : ((U j)ᴴ * U k).trace = if j = k then 2 else 0 := by
  rw [trace_fin_two]
  fin_cases j <;> fin_cases k <;>
    simp [U, X, Z, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply] <;>
    norm_num

theorem U_unitary (j : Fin 4) : U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1 := by
  have : U j * (U j)ᴴ = 1 := by
    ext a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [U, X, Z, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply]
  exact ⟨this, mul_eq_one_comm.mp this⟩

theorem B_orthonormal : Orthonormal B := by
  intro j k
  rw [B_inner, U_trace]
  split <;> norm_num

theorem card4 : Fintype.card (Fin 4) = Fintype.card (Q × Q) := by simp

/-- `ψ ⊗ Φ` with the brackets around the first two factors. -/
def triple (ψ : Q → ℂ) : (Q × Q) × Q → ℂ := fun p => tmul ψ bell (p.1.1, (p.1.2, p.2))

/-- The component of `ψ ⊗ Φ` along `B_j` is `U_j* ψ / 2`. -/
theorem component (ψ : Q → ℂ) (j : Fin 4) :
    Shared.comp (B j) (triple ψ) = (1 / 2 : ℂ) • ((U j)ᴴ *ᵥ ψ) := by
  ext t
  simp only [Shared.comp, triple, tmul, Fintype.sum_prod_type, B_apply, bell_apply, Pi.smul_apply,
    mulVec, dotProduct, conjTranspose_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single t]
  · rw [ite_eq_left rfl, star_mul', ← half]
    ring
  · intro k _ hk
    rw [ite_eq_right hk, mul_zero, mul_zero]
  · simp

/-- Part (a), the identity. -/
theorem identity (ψ : Q → ℂ) :
    triple ψ = (1 / 2 : ℂ) • ∑ j, tmul (B j) ((U j)ᴴ *ᵥ ψ) := by
  conv_lhs => rw [expand_first B_orthonormal card4 (triple ψ)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [component]
  ext p
  simp only [tmul, Pi.smul_apply, smul_eq_mul]
  ring

/-! Part (c): the vector `Ψ = ∑ r_m ⊗ ψ_m` in `R ⊗ C²`. -/

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- `Ψ ⊗ Φ`, with Alice's two qubits as first factor and `R` and Bob's qubit as second factor. -/
def joint (Ψ : R × Q → ℂ) : (Q × Q) × (R × Q) → ℂ :=
  fun p => tmul Ψ bell ((p.2.1, p.1.1), (p.1.2, p.2.2))

/-- The identity (a) is linear in `ψ`: apply it to each `ψ_m = Ψ(m, ·)`. -/
theorem joint_identity (Ψ : R × Q → ℂ) :
    joint Ψ = (1 / 2 : ℂ) • ∑ j, tmul (B j) (((1 : Op R) ⊗ₖ (U j)ᴴ) *ᵥ Ψ) := by
  ext ⟨p, m, t⟩
  have h := congrFun (identity fun q => Ψ (m, q)) (p, t)
  have e : joint Ψ (p, m, t) = triple (fun q => Ψ (m, q)) (p, t) := rfl
  rw [e, h, Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tmul, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  congr 1
  rw [Finset.sum_eq_single m]
  · simp
  · intro l _ hl
    simp [hl.symm]
  · simp

omit [Fintype R] [DecidableEq R] in
theorem comp_smul_sum {τ : Type*} (j : Fin 4) (c : ℂ) (f : Fin 4 → τ → ℂ) :
    Shared.comp (B j) (c • ∑ i, tmul (B i) (f i)) = c • f j := by
  ext t
  have h (i : Fin 4) : ∑ p, star (B j p) * B i p = if j = i then 1 else 0 := B_orthonormal j i
  calc Shared.comp (B j) (c • ∑ i, tmul (B i) (f i)) t
      = ∑ i, c * f i t * ∑ p, star (B j p) * B i p := by
        simp only [Shared.comp, tmul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
    _ = _ := by
        simp only [h]
        simp

theorem joint_component (Ψ : R × Q → ℂ) (j : Fin 4) :
    Shared.comp (B j) (joint Ψ) = (1 / 2 : ℂ) • (((1 : Op R) ⊗ₖ (U j)ᴴ) *ᵥ Ψ) := by
  rw [joint_identity, comp_smul_sum]

/-- The operator `P Ω Ω* P` for the outcome `j`, and its part on the second factor. -/
theorem project_part {τ : Type*} [Fintype τ] [DecidableEq τ] (Ω : (Q × Q) × τ → ℂ) (j : Fin 4) :
    ptr1 ((ketbra (B j) ⊗ₖ (1 : Op τ)) * ketbra Ω * (ketbra (B j) ⊗ₖ (1 : Op τ))) =
      ketbra (Shared.comp (B j) Ω) := by
  have h : (ketbra (B j) ⊗ₖ (1 : Op τ))ᴴ = ketbra (B j) ⊗ₖ (1 : Op τ) := by
    rw [conjTranspose_kronecker, ketbra_herm, conjTranspose_one]
  have u : star (B j) ⬝ᵥ B j = 1 := by simpa using B_orthonormal j j
  have c := conj_ketbra (ketbra (B j) ⊗ₖ (1 : Op τ)) Ω
  rw [h] at c
  rw [c, project_first, ptr1_ketbra_tmul, u, one_smul]

/-- The probability of the outcome `j` is the trace of that part. -/
theorem prob_part {τ : Type*} [Fintype τ] [DecidableEq τ] (Ω : Op ((Q × Q) × τ)) (j : Fin 4) :
    mean Ω (ketbra (B j) ⊗ₖ (1 : Op τ)) =
      (ptr1 ((ketbra (B j) ⊗ₖ (1 : Op τ)) * Ω * (ketbra (B j) ⊗ₖ (1 : Op τ)))).trace := by
  have u : star (B j) ⬝ᵥ B j = 1 := by simpa using B_orthonormal j j
  have sq : (ketbra (B j) ⊗ₖ (1 : Op τ)) * (ketbra (B j) ⊗ₖ (1 : Op τ)) =
      ketbra (B j) ⊗ₖ (1 : Op τ) := by
    rw [← mul_kronecker_mul, mul_one, ketbra, vecMulVec_mul_vecMulVec, u, one_smul]
  have t := ptr1_trace ((ketbra (B j) ⊗ₖ (1 : Op τ)) * Ω * (ketbra (B j) ⊗ₖ (1 : Op τ))) 1
  rw [mul_one, one_kronecker_one, mul_one] at t
  rw [t, trace_mul_comm, ← Matrix.mul_assoc, sq, trace_mul_comm, mean]

theorem ketbra_smul {ι : Type*} (c : ℂ) (v : ι → ℂ) : ketbra (c • v) = (c * star c) • ketbra v := by
  ext i j
  simp only [ketbra_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul']
  ring

theorem quarter : (1 / 2 : ℂ) * star (1 / 2 : ℂ) = 1 / 4 := by
  simp
  norm_num

/-- Part (b): the probability is `1/4`, and then Bob's part is in the state `U_j* ψ`. -/
theorem procedure {ψ : Q → ℂ} (h : IsUnitVec ψ) (j : Fin 4) :
    mean (ketbra (triple ψ)) (ketbra (B j) ⊗ₖ (1 : Op Q)) = 1 / 4 ∧
    ptr1 (after (ketbra (triple ψ)) (ketbra (B j) ⊗ₖ (1 : Op Q))) = ketbra ((U j)ᴴ *ᵥ ψ) ∧
    U j * ptr1 (after (ketbra (triple ψ)) (ketbra (B j) ⊗ₖ (1 : Op Q))) * (U j)ᴴ = ketbra ψ := by
  have p := prob_part (ketbra (triple ψ)) j
  have nn : star ((U j)ᴴ *ᵥ ψ) ⬝ᵥ ((U j)ᴴ *ᵥ ψ) = 1 := by
    rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul,
      (U_unitary j).1, vecMul_one]
    exact h
  rw [project_part, component, ketbra_smul, quarter, trace_smul, trace_ketbra, nn, smul_eq_mul,
    mul_one] at p
  have q : ptr1 (after (ketbra (triple ψ)) (ketbra (B j) ⊗ₖ (1 : Op Q))) =
      ketbra ((U j)ᴴ *ᵥ ψ) := by
    rw [after, ptr1_smul, project_part, component, ketbra_smul, quarter, p, smul_smul]
    norm_num
  refine ⟨p, q, ?_⟩
  rw [q, conj_ketbra, mulVec_mulVec, (U_unitary j).1, one_mulVec]

/-- The rearrangement of the factors of `(R ⊗ C²) ⊗ (C² ⊗ C²)`. -/
def swap : (Q × Q) × (R × Q) ≃ (R × Q) × (Q × Q) where
  toFun p := ((p.2.1, p.1.1), (p.1.2, p.2.2))
  invFun p := ((p.1.2, p.2.1), (p.1.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The state `σ ⊗ ΦΦ*` of `R`, Alice's qubit and the shared pair. -/
def jointState (σ : Op (R × Q)) : Op ((Q × Q) × (R × Q)) := (σ ⊗ₖ ketbra bell).submatrix swap swap

omit [Fintype R] [DecidableEq R] in
theorem jointState_ketbra (Ψ : R × Q → ℂ) : jointState (ketbra Ψ) = ketbra (joint Ψ) := by
  ext p q
  simp only [jointState, submatrix_apply, kroneckerMap_apply, ketbra_apply, joint, tmul, star_mul',
    swap, Equiv.coe_fn_mk]
  ring

/-- For a mixed state of `R` and the qubit, by linearity. -/
theorem joint_part {σ : Op (R × Q)} (h : σ.PosSemidef) (j : Fin 4) :
    ptr1 ((ketbra (B j) ⊗ₖ (1 : Op (R × Q))) * jointState σ * (ketbra (B j) ⊗ₖ (1 : Op (R × Q)))) =
      (1 / 4 : ℂ) • (((1 : Op R) ⊗ₖ (U j)ᴴ) * σ * ((1 : Op R) ⊗ₖ (U j)ᴴ)ᴴ) := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp h
  have e : jointState (∑ i, vecMulVec (v i) (star (v i))) = ∑ i, ketbra (joint (v i)) := by
    rw [← Finset.sum_congr rfl fun i _ => jointState_ketbra (v i)]
    ext p q
    simp only [jointState, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
    rfl
  rw [e, Finset.mul_sum, Finset.sum_mul, ptr1_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [project_part, joint_component, ketbra_smul, quarter]
  congr 1
  exact (conj_ketbra _ _).symm

/-- Part (c): the outcome `j` has the probability `1/4`, and after the correction `R` and Bob's qubit
are in the state in which `R` and Alice's qubit were. -/
theorem carried {σ : Op (R × Q)} (h : IsState σ) (j : Fin 4) :
    mean (jointState σ) (ketbra (B j) ⊗ₖ (1 : Op (R × Q))) = 1 / 4 ∧
    ((1 : Op R) ⊗ₖ U j) * ptr1 (after (jointState σ) (ketbra (B j) ⊗ₖ (1 : Op (R × Q)))) *
      ((1 : Op R) ⊗ₖ U j)ᴴ = σ := by
  have u : ((1 : Op R) ⊗ₖ (U j)ᴴ)ᴴ * ((1 : Op R) ⊗ₖ (U j)ᴴ) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one,
      ← mul_kronecker_mul, mul_one, (U_unitary j).1, one_kronecker_one]
  have w : ((1 : Op R) ⊗ₖ U j) * ((1 : Op R) ⊗ₖ (U j)ᴴ) = 1 := by
    rw [← mul_kronecker_mul, mul_one, (U_unitary j).1, one_kronecker_one]
  have w' : ((1 : Op R) ⊗ₖ (U j)ᴴ)ᴴ * ((1 : Op R) ⊗ₖ U j)ᴴ = 1 := by
    rw [← conjTranspose_mul, w, conjTranspose_one]
  have p := prob_part (jointState σ) j
  rw [joint_part h.pos, trace_smul, trace_mul_comm, ← Matrix.mul_assoc, u, one_mul, h.tr,
    smul_eq_mul, mul_one] at p
  refine ⟨p, ?_⟩
  rw [after, ptr1_smul, joint_part h.pos, p, smul_smul,
    show (1 / 4 : ℂ)⁻¹ * (1 / 4) = 1 by norm_num, one_smul]
  calc _ = (((1 : Op R) ⊗ₖ U j) * ((1 : Op R) ⊗ₖ (U j)ᴴ)) * σ *
        (((1 : Op R) ⊗ₖ (U j)ᴴ)ᴴ * ((1 : Op R) ⊗ₖ U j)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = σ := by rw [w, w', one_mul, mul_one]

/-- The remark: before Bob learns `j`, his part is in the state `1/2`, whatever `ψ` is. -/
theorem no_signal {ψ : Q → ℂ} (h : IsUnitVec ψ) :
    ptr1 (ketbra (triple ψ)) = (1 / 2 : ℂ) • (1 : Op Q) ∧
    (1 / 4 : ℂ) • ∑ j, ketbra ((U j)ᴴ *ᵥ ψ) = (1 / 2 : ℂ) • (1 : Op Q) := by
  have h' : star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1 = 1 := by
    simpa [IsUnitVec, dotProduct, Fin.sum_univ_two] using h
  constructor
  · have := half
    ext a b
    simp only [ptr1, Matrix.of_apply, ketbra_apply, triple, tmul, bell_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp at this h' ⊢ <;>
      linear_combination (2 : ℂ)⁻¹ * h' + (ψ 0 * (starRingEnd ℂ) (ψ 0) + ψ 1 * (starRingEnd ℂ) (ψ 1)) * this
  · ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, ketbra_apply, mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two, conjTranspose_apply, smul_eq_mul, Matrix.one_apply, U]
    fin_cases a <;> fin_cases b <;>
      simp [X, Z] at h' ⊢
    all_goals linear_combination (1 / 2 : ℂ) * h'

/-- ana.quantum.teleportation.proof. -/
theorem teleportation :
    (Orthonormal B ∧ (∀ x : Q × Q → ℂ, x = ∑ j, (star (B j) ⬝ᵥ x) • B j) ∧
      ∀ ψ : Q → ℂ, triple ψ = (1 / 2 : ℂ) • ∑ j, tmul (B j) ((U j)ᴴ *ᵥ ψ)) ∧
    (∀ ψ : Q → ℂ, IsUnitVec ψ → ∀ j,
      mean (ketbra (triple ψ)) (ketbra (B j) ⊗ₖ (1 : Op Q)) = 1 / 4 ∧
      ptr1 (after (ketbra (triple ψ)) (ketbra (B j) ⊗ₖ (1 : Op Q))) = ketbra ((U j)ᴴ *ᵥ ψ) ∧
      U j * ptr1 (after (ketbra (triple ψ)) (ketbra (B j) ⊗ₖ (1 : Op Q))) * (U j)ᴴ = ketbra ψ) ∧
    (∀ (Ψ : R × Q → ℂ) (j : Fin 4),
      Shared.comp (B j) (joint Ψ) = (1 / 2 : ℂ) • (((1 : Op R) ⊗ₖ (U j)ᴴ) *ᵥ Ψ)) ∧
    ∀ σ : Op (R × Q), IsState σ → ∀ j,
      mean (jointState σ) (ketbra (B j) ⊗ₖ (1 : Op (R × Q))) = 1 / 4 ∧
      ((1 : Op R) ⊗ₖ U j) * ptr1 (after (jointState σ) (ketbra (B j) ⊗ₖ (1 : Op (R × Q)))) *
        ((1 : Op R) ⊗ₖ U j)ᴴ = σ :=
  ⟨⟨B_orthonormal, expand B_orthonormal card4, identity⟩, fun _ h j => procedure h j,
    joint_component, fun _ h j => carried h j⟩

end Arche.Lessons.Quantum.Teleportation
