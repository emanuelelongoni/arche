import Arche.Lessons.SimpleAlgebras.Shared
import Arche.Lessons.NoncommutativeRings.SkolemNoether

/-! The reduced norm (`ring.simple-algebras.norm`). `A` is central simple over `K`, `L` is a finite Galois
extension, and `φ : L ⊗ A ≅ M_n(L)`. The scalars are written on the left, so the matrix of `a` is
`φ (1 ⊗ a)`. -/

namespace Arche.Lessons.SimpleAlgebras.Norm
open TensorProduct Module Polynomial
open Arche.Lessons.NoncommutativeRings Shared
variable {K A L L' : Type*} [Field K] [Ring A] [Algebra K A] [IsSimpleRing A] [Algebra.IsCentral K A]
  [FiniteDimensional K A] [Field L] [Algebra K L] [Field L'] [Algebra K L'] {m n : ℕ}

omit [Algebra.IsCentral K A] in
lemma size_ne (φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) : NeZero n := ⟨by
  rintro rfl
  exact (finrank_pos (R := K) (M := A)).ne' (by simpa using dimSplit φ)⟩

omit [Algebra.IsCentral K A] in
/-- Step 1. Two isomorphisms differ by a conjugation, so they give the same characteristic polynomials. -/
lemma conjugate (φ ψ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) (x : L ⊗[K] A) :
    (φ x).charpoly = (ψ x).charpoly := by
  have := size_ne φ
  obtain ⟨u,hu⟩ := SkolemNoether.inner (φ.symm.trans ψ)
  have := hu (φ x)
  rw [AlgEquiv.trans_apply, φ.symm_apply_apply] at this
  rw [this]
  rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]

/-- Step 1. The polynomial does not depend on the field either: both fields lie in the separable closure
of `K`, a common Galois extension, and there the two polynomials agree. -/
lemma independent [Algebra.IsSeparable K L] [Algebra.IsSeparable K L']
    (φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) (φ' : L' ⊗[K] A ≃ₐ[L'] Matrix (Fin m) (Fin m) L')
    (a : A) : ∃ (i : L →ₐ[K] SeparableClosure K) (i' : L' →ₐ[K] SeparableClosure K),
      (φ (1 ⊗ₜ a)).charpoly.map i.toRingHom = (φ' (1 ⊗ₜ a)).charpoly.map i'.toRingHom := by
  obtain rfl : n = m := Nat.pow_left_injective (n := 2) (by decide) <| by
    simpa using (dimSplit φ).symm.trans (dimSplit φ')
  let i : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let i' : L' →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨ψ,h⟩ := extend i φ
  obtain ⟨ψ',h'⟩ := extend i' φ'
  refine ⟨i, i', ?_⟩
  have := conjugate ψ ψ' (1 ⊗ₜ a)
  rw [h, h'] at this
  rwa [← Matrix.charpoly_map, ← Matrix.charpoly_map]

variable [FiniteDimensional K L] [IsGalois K L]

/-- Step 2. Applying `σ` to the matrices gives another isomorphism. So the coefficients are fixed by all
`σ` and lie in `K`. -/
lemma descend (φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) (a : A) :
    ∃ p : K[X], p.map (algebraMap K L) = (φ (1 ⊗ₜ a)).charpoly := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro k
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  intro σ
  obtain ⟨ψ,h⟩ := extend σ.toAlgHom φ
  have e := conjugate φ ψ (1 ⊗ₜ a)
  rw [h] at e
  have c := congrArg (fun p => p.coeff k) (Matrix.charpoly_map (φ (1 ⊗ₜ a)) σ.toAlgHom.toRingHom)
  exact ((congrArg (fun p => p.coeff k) e).trans (c.trans (coeff_map _ k))).symm

/-- The reduced characteristic polynomial `χ_a`, computed with `φ`. -/
noncomputable def chi (φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) (a : A) : K[X] := (descend φ a).choose

lemma chi_map (φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) (a : A) :
    (chi φ a).map (algebraMap K L) = (φ (1 ⊗ₜ a)).charpoly := (descend φ a).choose_spec

/-- Part (a). The same polynomial over `K` serves for every finite Galois extension that splits `A`. -/
theorem partA [Algebra.IsSeparable K L'] (φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (φ' : L' ⊗[K] A ≃ₐ[L'] Matrix (Fin m) (Fin m) L') (a : A) :
    (chi φ a).map (algebraMap K L') = (φ' (1 ⊗ₜ a)).charpoly := by
  obtain ⟨i,i',h⟩ := independent φ φ' a
  apply map_injective i'.toRingHom i'.toRingHom.injective
  rw [← h, ← chi_map φ a, Polynomial.map_map, Polynomial.map_map]
  congr 1
  exact (i'.comp_algebraMap).trans i.comp_algebraMap.symm

section Values
variable (φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L)

/-- The matrix of `a`. -/
noncomputable def mat : A →ₐ[K] Matrix (Fin n) (Fin n) L :=
  (φ.toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight

omit [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] [FiniteDimensional K L] [IsGalois K L] in
lemma mat_apply (a : A) : mat φ a = φ (1 ⊗ₜ a) := rfl

lemma det_mem (a : A) : algebraMap K L ((-1)^n * (chi φ a).coeff 0) = (mat φ a).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, mat_apply, ← chi_map, coeff_map]; simp

lemma trace_mem (a : A) : algebraMap K L (-(chi φ a).coeff (n-1)) = (mat φ a).trace := by
  have := size_ne φ
  rw [Matrix.trace_eq_neg_charpoly_coeff, mat_apply, ← chi_map, coeff_map]; simp

/-- The reduced norm, with values in `K`. It is multiplicative since determinants are. -/
noncomputable def nrd : A →* K where
  toFun a := (-1)^n * (chi φ a).coeff 0
  map_one' := (algebraMap K L).injective (by rw [det_mem]; simp)
  map_mul' a b := (algebraMap K L).injective (by simp only [map_mul (algebraMap K L) (_ * _) (_ * _),
    det_mem, map_mul (mat φ), Matrix.det_mul])

/-- The reduced trace, with values in `K`. It is linear since traces are. -/
noncomputable def trd : A →ₗ[K] K where
  toFun a := -(chi φ a).coeff (n-1)
  map_add' a b := (algebraMap K L).injective (by
    simp only [map_add (algebraMap K L), trace_mem, map_add (mat φ), Matrix.trace_add])
  map_smul' k a := (algebraMap K L).injective (by
    rw [trace_mem, map_smul (mat φ), Matrix.trace_smul, RingHom.id_apply, smul_eq_mul,
      map_mul (algebraMap K L), trace_mem, Algebra.smul_def])

lemma nrd_eq (a : A) : algebraMap K L (nrd φ a) = (φ (1 ⊗ₜ a)).det := det_mem φ a
lemma trd_eq (a : A) : algebraMap K L (trd φ a) = (φ (1 ⊗ₜ a)).trace := trace_mem φ a

/-- Step 3. `χ_a(a) = 0` by the theorem of Cayley and Hamilton. -/
lemma cayley (a : A) : aeval a (chi φ a) = 0 := by
  have := size_ne φ
  have inj : Function.Injective (mat φ) := (mat φ).toRingHom.injective
  apply inj
  rw [map_zero, ← aeval_algHom_apply, ← aeval_map_algebraMap L, chi_map, mat_apply]
  exact Matrix.aeval_self_charpoly _

/-- Step 3. `a` is a unit exactly if `Nrd(a) ≠ 0`. -/
theorem unit (a : A) : IsUnit a ↔ nrd φ a ≠ 0 := by
  refine ⟨fun h => (h.map (nrd φ)).ne_zero, fun h => ?_⟩
  -- `a h(a) = -c₀` with the constant term `c₀ = ± Nrd(a)`.
  have c0 : (chi φ a).coeff 0 ≠ 0 := right_ne_zero_of_mul (show (-1)^n * (chi φ a).coeff 0 ≠ 0 from h)
  have e := cayley φ a
  rw [← divX_mul_X_add (chi φ a), map_add, map_mul, aeval_X, aeval_C] at e
  have e' := e
  have com : Commute a (aeval a (chi φ a).divX) := by
    simpa using (Commute.all X (chi φ a).divX).map (aeval a)
  rw [← com.eq] at e'
  let k := -((chi φ a).coeff 0)⁻¹
  have k1 : k • algebraMap K A (-(chi φ a).coeff 0) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, smul_smul]; simp [k, c0]
  refine ⟨⟨a, k • aeval a (chi φ a).divX, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, eq_neg_of_add_eq_zero_left e', ← map_neg, k1]
  · rw [smul_mul_assoc, eq_neg_of_add_eq_zero_left e, ← map_neg, k1]

/-- Step 4. On `M_n(L)`, the sum of `n` columns, a matrix acts on each column by itself. So its
characteristic polynomial on `M_n(L)` is the `n`-th power. -/
lemma columns {F : Type*} [Field F] (M : Matrix (Fin n) (Fin n) F) :
    (LinearMap.mulLeft F M).charpoly = M.charpoly ^ n := by
  let b := Matrix.stdBasis F (Fin n) (Fin n)
  have h : LinearMap.toMatrix b b (LinearMap.mulLeft F M) = Matrix.blockDiagonal fun _ => M := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
    have r (N : Matrix (Fin n) (Fin n) F) : b.repr N (i,j) = N i j := by simp [b, Matrix.stdBasis]
    rw [r, LinearMap.mulLeft_apply]
    by_cases h : j = l
    · subst h; simp [Matrix.blockDiagonal_apply]
    · simp [Matrix.blockDiagonal_apply, h]
  rw [← LinearMap.charpoly_toMatrix _ b, h, Matrix.charpoly]
  have : (Matrix.blockDiagonal fun _ : Fin n => M).charmatrix = Matrix.blockDiagonal fun _ => M.charmatrix := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases hj : j = l <;> by_cases hi : i = k <;> simp [Matrix.blockDiagonal_apply, hi, hj]
  rw [this, Matrix.det_blockDiagonal]
  simp [Matrix.charpoly]

/-- Step 4, part (c). -/
theorem partC (a : A) : (LinearMap.mulLeft K a).charpoly = chi φ a ^ n := by
  apply map_injective (algebraMap K L) (algebraMap K L).injective
  rw [← LinearMap.charpoly_baseChange, Polynomial.map_pow, chi_map, ← columns,
    ← LinearEquiv.charpoly_conj φ.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun M => ?_
  obtain ⟨x,rfl⟩ := φ.surjective M
  rw [LinearEquiv.conj_apply]
  induction x using TensorProduct.inductionOn with
  | tmul l b => 
    simp [← map_mul]
  | add x y hx hy => simp_all [mul_add]
end Values

/-- `ring.simple-algebras.norm.proof`. For a finite Galois extension `L` and `φ : L ⊗ A ≅ M_n(L)` let `χ_a`
be the characteristic polynomial of `φ(1 ⊗ a)`. Then
(a) `χ_a` has coefficients in `K`, and every other finite Galois extension with an isomorphism to
matrices gives the same polynomial;
(b) determinant and trace of `φ(1 ⊗ a)` lie in `K`, the norm is multiplicative, the trace is linear, and
`a` is a unit exactly if its norm is not `0`;
(c) the characteristic polynomial of `x ↦ ax` on `A` over `K` is `χ_aⁿ`. -/
theorem norm.{w} (_h : finrank K A = n^2) (φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    ∃ χ : A → K[X], ((∀ a, (φ (1 ⊗ₜ a)).charpoly = (χ a).map (algebraMap K L)) ∧
      ∀ (L' : Type w) [Field L'] [Algebra K L'] [FiniteDimensional K L'] [IsGalois K L']
        (φ' : L' ⊗[K] A ≃ₐ[L'] Matrix (Fin n) (Fin n) L') (a : A),
        (φ' (1 ⊗ₜ a)).charpoly = (χ a).map (algebraMap K L')) ∧
    (∃ (Nrd : A → K) (Trd : A →ₗ[K] K),
      (∀ a, algebraMap K L (Nrd a) = (φ (1 ⊗ₜ a)).det ∧ algebraMap K L (Trd a) = (φ (1 ⊗ₜ a)).trace) ∧
      (∀ a b, Nrd (a*b) = Nrd a * Nrd b) ∧ ∀ a, IsUnit a ↔ Nrd a ≠ 0) ∧
    ∀ a, (LinearMap.mulLeft K a).charpoly = χ a ^ n :=
  ⟨chi φ, ⟨fun a => (chi_map φ a).symm, fun _ _ _ _ _ φ' a => (partA φ φ' a).symm⟩,
    ⟨nrd φ, trd φ, fun a => ⟨nrd_eq φ a, trd_eq φ a⟩, map_mul (nrd φ), unit φ⟩, partC φ⟩

end Arche.Lessons.SimpleAlgebras.Norm
