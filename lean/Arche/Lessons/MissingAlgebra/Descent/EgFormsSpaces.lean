import Arche.Lessons.MissingAlgebra.Descent.EgFormsBase
import Arche.Lessons.MissingAlgebra.Descent.EgConjugation
import Arche.Lessons.Forms.Inertia

/-! The forms of a space without structure and the forms of `x₁² + ⋯ + xₙ²` over the real numbers. -/

open scoped TensorProduct Matrix ComplexConjugate
open Module PiTensorProduct

namespace Arche.Lessons.MissingAlgebra.Descent.EgFormsSpaces

set_option autoImplicit false

open VectorSpaces TensorPowers Descent.Forms EgFormsBase

/-! ### No structure -/

section NoStructure
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- The empty family of maps. -/
def none (V : Type*) [AddCommGroup V] [Module K V] :
    Str (J := Empty) (fun _ => 0) (fun _ => 0) K V := fun j => j.elim

/-- The automorphisms of `Lⁿ` without a structure are the invertible matrices. -/
noncomputable def autNone (n : ℕ) : Aut (extS (L := L) (none (K := K) (Fin n → K))) ≃* GL (Fin n) L where
  toFun α := toGL α.1
  invFun g := ⟨toGL.symm g, fun j => j.elim⟩
  left_inv _ := Subtype.ext (toGL.symm_apply_apply _)
  right_inv _ := toGL.apply_symm_apply _
  map_mul' _ _ := map_mul toGL _ _

/-- There is one form only. -/
theorem one_form (n : ℕ) (W W' : Form L (none (K := K) (Fin n → K))) :
    finrank K W.W = n ∧ ∃ g : W.W ≃ₗ[K] W'.W, IsIso W.s W'.s g := by
  have hd : ∀ W : Form L (none (K := K) (Fin n → K)), finrank K W.W = n := fun W => by
    obtain ⟨φ, -⟩ := W.split
    have := φ.finrank_eq
    rw [finrank_baseChange, finrank_baseChange, finrank_fin_fun] at this
    exact this.symm
  exact ⟨hd W, LinearEquiv.ofFinrankEq _ _ ((hd W).trans (hd W').symm), fun j => j.elim⟩

theorem card_none [FiniteDimensional K L] [IsGalois K L] (n : ℕ) :
    Nat.card (H1 (L ≃ₐ[K] L) (GL (Fin n) L)) = 1 := by
  rw [← Nat.card_congr (congrH1 (autNone (K := K) n) fun σ α => toGL_tw σ α.1),
    ← Nat.card_congr (Equiv.ofBijective _ (forms (L := L) (none (K := K) (Fin n → K))).1)]
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ (self _)⟩⟩
  induction x using Quotient.inductionOn with
  | _ W =>
  induction y using Quotient.inductionOn with
  | _ W' => exact Quotient.sound (one_form n W W').2

/-- The case `n = 1` is Hilbert's theorem 90. -/
theorem hilbert [FiniteDimensional K L] [IsGalois K L] (a : Cocycle (L ≃ₐ[K] L) Lˣ) :
    ∃ b : Lˣ, ∀ σ, a.1 σ = b⁻¹ * σ • b := by
  have hs : ∀ (σ : L ≃ₐ[K] L) (b : Lˣ), Matrix.GeneralLinearGroup.scalar (Fin 1) (σ • b) =
      σ • Matrix.GeneralLinearGroup.scalar (Fin 1) b := fun σ b => by
    ext i j
    rw [gl_smul, Subsingleton.elim i j]
    simp
  obtain ⟨⟨h⟩, -⟩ := Nat.card_eq_one_iff_unique.1 (card_none (K := K) (L := L) 1)
  obtain ⟨g, hg⟩ := Quotient.exact (h (Quotient.mk _ (trivialCocycle _ _))
    (Quotient.mk _ (mapCocycle (Matrix.GeneralLinearGroup.scalar (Fin 1)) hs a)))
  have hdet : ∀ (σ : L ≃ₐ[K] L) (g : GL (Fin 1) L),
      Matrix.GeneralLinearGroup.det (σ • g) = σ • Matrix.GeneralLinearGroup.det g := fun σ g => by
    ext
    change (σ • g : GL (Fin 1) L).1.det = σ g.1.det
    rw [Matrix.det_fin_one, Matrix.det_fin_one]
    exact gl_smul σ g 0 0
  refine ⟨Matrix.GeneralLinearGroup.det g, fun σ => ?_⟩
  have := congrArg Matrix.GeneralLinearGroup.det (hg σ)
  rw [map_mul, map_mul, map_inv, hdet] at this
  have h1 : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) (a.1 σ)) = a.1 σ := by
    ext; simp
  have h2 : Matrix.GeneralLinearGroup.det ((trivialCocycle (L ≃ₐ[K] L) (GL (Fin 1) L)).1 σ) = 1 :=
    map_one _
  rw [h2, mul_one] at this
  exact h1.symm.trans this

end NoStructure

/-! ### Quadratic forms -/

section Quadratic
variable {n : ℕ}

/-- The bilinear form `∑ dᵢ xᵢ yᵢ`. -/
def dia (F : Type*) [Field F] (d : Fin n → F) : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => ∑ i, d i * x i * y i)
    (fun x x' y => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun x y y' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)

theorem dia_apply {F : Type*} [Field F] (d x y : Fin n → F) : dia F d x y = ∑ i, d i * x i * y i := rfl

/-- The extended form in coordinates. -/
noncomputable def diaL (d : Fin n → ℝ) :
    ℂ ⊗[ℝ] (Fin n → ℝ) →ₗ[ℂ] ℂ ⊗[ℝ] (Fin n → ℝ) →ₗ[ℂ] ℂ :=
  (dia ℂ fun i => (d i : ℂ)).compl₁₂ (coord ℝ ℂ n).toLinearMap (coord ℝ ℂ n).toLinearMap

theorem diaL_apply (d : Fin n → ℝ) (x y : ℂ ⊗[ℝ] (Fin n → ℝ)) :
    diaL d x y = ∑ i, (d i : ℂ) * coord ℝ ℂ n x i * coord ℝ ℂ n y i := rfl

theorem ext_dia (d : Fin n → ℝ) : extS (L := ℂ) (strB (dia ℝ d)) = strB (diaL d) :=
  extS_strB fun x y => by
    rw [diaL_apply, dia_apply]
    simp only [coord_tmul]
    simp

/-- The structure `x₁² + ⋯ + xₙ²`. -/
noncomputable abbrev sq (n : ℕ) : StrB ℝ (Fin n → ℝ) := strB (dia ℝ fun _ => 1)

/-- The group `Oₙ(ℂ)` of the matrices with `AᵀA = 1`. -/
def orth (n : ℕ) : Subgroup (GL (Fin n) ℂ) where
  carrier := {A | A.1ᵀ * A.1 = 1}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB
    change (A.1 * B.1)ᵀ * (A.1 * B.1) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ A.1, hA, Matrix.one_mul, hB]
  inv_mem' := by
    intro A hA
    have h1 : A.1ᵀ = A⁻¹.1 := by
      rw [← Matrix.mul_one A.1ᵀ, ← A.mul_inv, ← Matrix.mul_assoc, hA, Matrix.one_mul]
    change (A⁻¹.1)ᵀ * A⁻¹.1 = 1
    rw [← h1, Matrix.transpose_transpose, h1, A.mul_inv]

theorem mem_orth (A : GL (Fin n) ℂ) : A ∈ orth n ↔ A.1ᵀ * A.1 = 1 := Iff.rfl

theorem smul_mem (σ : ℂ ≃ₐ[ℝ] ℂ) {A : GL (Fin n) ℂ} (h : A ∈ orth n) : σ • A ∈ orth n := by
  rw [mem_orth] at h ⊢
  have h1 : (σ • A : GL (Fin n) ℂ).1 = A.1.map (σ : ℂ →+* ℂ) := rfl
  rw [h1, ← Matrix.transpose_map, ← Matrix.map_mul, h]
  simp

noncomputable instance : MulDistribMulAction (ℂ ≃ₐ[ℝ] ℂ) (orth n) where
  smul σ A := ⟨σ • A.1, smul_mem σ A.2⟩
  one_smul A := Subtype.ext (one_smul _ A.1)
  mul_smul σ τ A := Subtype.ext (mul_smul σ τ A.1)
  smul_mul σ A B := Subtype.ext (smul_mul' σ A.1 B.1)
  smul_one σ := Subtype.ext (smul_one σ)

/-- The symmetries of the form over `ℂ` are the matrices with `AᵀA = 1`. -/
theorem symmetries (α : ℂ ⊗[ℝ] (Fin n → ℝ) ≃ₗ[ℂ] ℂ ⊗[ℝ] (Fin n → ℝ)) :
    α ∈ Aut (extS (L := ℂ) (sq n)) ↔ toGL α ∈ orth n := by
  have h0 : ∀ x y, diaL (fun _ : Fin n => (1 : ℝ)) x y = coord ℝ ℂ n x ⬝ᵥ coord ℝ ℂ n y := fun x y => by
    rw [diaL_apply]; simp [dotProduct]
  have h1 : ∀ x y, diaL (fun _ : Fin n => (1 : ℝ)) (α x) (α y) =
      ((toGL α).1ᵀ * (toGL α).1) *ᵥ coord ℝ ℂ n x ⬝ᵥ coord ℝ ℂ n y := fun x y => by
    rw [h0, ← toGL_mulVec, ← toGL_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  change IsIso _ _ α ↔ _
  rw [ext_dia, isIso_strB, mem_orth]
  constructor
  · intro h
    ext i j
    have h2 := h ((coord ℝ ℂ n).symm (Pi.single j 1)) ((coord ℝ ℂ n).symm (Pi.single i 1))
    rw [h1, h0, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h2
  · intro h x y
    rw [h1, h, Matrix.one_mulVec, h0]

noncomputable def autSq (n : ℕ) : Aut (extS (L := ℂ) (sq n)) ≃* orth n := restrict toGL _ _ symmetries

theorem autSq_smul (σ : ℂ ≃ₐ[ℝ] ℂ) (α : Aut (extS (L := ℂ) (sq n))) :
    autSq n (σ • α) = σ • autSq n α := Subtype.ext (toGL_tw σ α.1)

/-! The normal forms. -/

/-- `s` entries `-1` and then `1`. -/
def sgn (n s : ℕ) (i : Fin n) : ℝ := if i.val < s then -1 else 1

theorem ext_square {W : Type*} [AddCommGroup W] [Module ℝ W] {B B' : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (h : ∀ x y, B x y = B y x) (h' : ∀ x y, B' x y = B' y x) (hq : ∀ x, B x x = B' x x) (x y : W) :
    B x y = B' x y := by
  have h1 := hq (x + y)
  simp only [map_add, LinearMap.add_apply] at h1
  rw [hq x, hq y, h y x, h' y x] at h1
  linarith

theorem dia_symm {F : Type*} [Field F] (d x y : Fin n → F) : dia F d x y = dia F d y x := by
  rw [dia_apply, dia_apply]; exact Finset.sum_congr rfl fun i _ => by ring

theorem card_lt {s : ℕ} (hs : s ≤ n) : (Finset.univ.filter fun i : Fin n => i.val < s).card = s := by
  have : (Finset.univ.filter fun i : Fin n => i.val < s) =
      (Finset.univ : Finset (Fin s)).map (Fin.castLEEmb hs) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, h⟩ => h ▸ j.2⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every nondegenerate real form has a normal form with a number of negative signs. -/
theorem normal {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (hn : finrank ℝ W = n)
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (h : ∀ x y, B x y = B y x) (h0 : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ s ≤ n, ∃ e : W ≃ₗ[ℝ] (Fin n → ℝ), ∀ x y, dia ℝ (sgn n s) (e x) (e y) = B x y := by
  subst hn
  let Q : QuadraticForm ℝ W := LinearMap.BilinMap.toQuadraticMap B
  have hQ : LinearMap.SeparatingLeft (QuadraticMap.associated (R := ℝ) Q) := by
    have : QuadraticMap.associated (R := ℝ) Q = B := QuadraticMap.associated_left_inverse ℝ h
    rw [this]; exact h0
  obtain ⟨w, hw, ⟨f⟩⟩ := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared Q hQ
  let s := (Finset.univ.filter fun i => w i = -1).card
  have hs : s ≤ finrank ℝ W := (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  let e : {i : Fin (finrank ℝ W) // i.val < s} ≃ {i // w i = -1} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_lt hs])
  have hπ : ∀ i, w (e.extendSubtype i) = sgn _ s i := fun i => by
    by_cases hi : i.val < s
    · rw [sgn, ite_eq_left hi]; exact e.extendSubtype_mem i hi
    · rw [sgn, ite_eq_right hi]; exact (hw _).resolve_left (e.extendSubtype_not_mem i hi)
  refine ⟨s, hs, f.toLinearEquiv.trans (LinearEquiv.funCongrLeft ℝ ℝ e.extendSubtype), fun x y => ?_⟩
  refine ext_square (B := (dia ℝ (sgn _ s)).compl₁₂
    (f.toLinearEquiv.trans (LinearEquiv.funCongrLeft ℝ ℝ e.extendSubtype)).toLinearMap
    (f.toLinearEquiv.trans (LinearEquiv.funCongrLeft ℝ ℝ e.extendSubtype)).toLinearMap)
    (fun x y => dia_symm _ _ _) h (fun x => ?_) x y
  have h1 : ∑ i, w i • (f x i * f x i) = B x x := by
    rw [← QuadraticMap.weightedSumSquares_apply]; exact f.map_app x
  rw [← h1, ← Equiv.sum_comp e.extendSubtype]
  change dia ℝ _ _ _ = _
  rw [dia_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [hπ, smul_eq_mul, mul_assoc]; rfl

theorem negs_sgn {s : ℕ} (hs : s ≤ n) : (Forms.Inertia.negs (sgn n s)).card = s := by
  refine Eq.trans (congrArg _ (Finset.filter_congr fun i _ => ?_)) (card_lt hs)
  rw [sgn]; split_ifs with h <;> simp [h]

/-- By the law of inertia different numbers of signs give forms that are not isometric. -/
theorem signs {s s' : ℕ} (hs : s ≤ n) (hs' : s' ≤ n) (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (h : ∀ x y, dia ℝ (sgn n s') (e x) (e y) = dia ℝ (sgn n s) x y) : s = s' := by
  have := (Forms.Inertia.inertia (Pi.basisFun ℝ (Fin n)) (fun x => dia ℝ (sgn n s) x x) (sgn n s)
    (fun x => by rw [dia_apply]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (Basis.ofEquivFun e) (sgn n s') fun x => by
      rw [← h, dia_apply]; exact Finset.sum_congr rfl fun i _ => by simp; ring).2.2.1
  rwa [negs_sgn hs, negs_sgn hs'] at this

/-! The isomorphism `φ` multiplies `s` coordinates by `i`. -/

/-- A diagonal matrix. -/
def dg (c : Fin n → ℂˣ) : GL (Fin n) ℂ where
  val := Matrix.diagonal fun i => (c i : ℂ)
  inv := Matrix.diagonal fun i => ((c i)⁻¹ : ℂˣ)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp

/-- The factors: `i` for `s` coordinates and `1` for the others. -/
noncomputable def fac (n s : ℕ) (i : Fin n) : ℂˣ :=
  if i.val < s then Units.mk0 Complex.I Complex.I_ne_zero else 1

noncomputable def phi (n s : ℕ) : ℂ ⊗[ℝ] (Fin n → ℝ) ≃ₗ[ℂ] ℂ ⊗[ℝ] (Fin n → ℝ) := toGL.symm (dg (fac n s))

theorem phi_coord (s : ℕ) (x : ℂ ⊗[ℝ] (Fin n → ℝ)) (i : Fin n) :
    coord ℝ ℂ n (phi n s x) i = fac n s i * coord ℝ ℂ n x i := by
  rw [← toGL_mulVec, phi, MulEquiv.apply_symm_apply]
  exact Matrix.mulVec_diagonal _ _ _

theorem phi_isIso (s : ℕ) : IsIso (extS (L := ℂ) (sq n)) (extS (strB (dia ℝ (sgn n s)))) (phi n s) := by
  rw [ext_dia, ext_dia, isIso_strB]
  intro x y
  rw [diaL_apply, diaL_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phi_coord, phi_coord, sgn, fac]
  split_ifs
  · simp only [Units.val_mk0]
    push_cast
    linear_combination (-(coord ℝ ℂ n x i * coord ℝ ℂ n y i)) * Complex.I_mul_I
  · simp

/-- The form with `s` minus signs. -/
noncomputable def signForm (n s : ℕ) : Form ℂ (sq n) := Form.of (strB (dia ℝ (sgn n s))) ⟨_, phi_isIso s⟩

/-- The matrix of the cocycle at the conjugation. -/
theorem cocycle_conj (s : ℕ) :
    (autSq n ((cocycle (phi n s) (phi_isIso s)).1 Complex.conjAe)).1.1 =
      Matrix.diagonal fun i => ((sgn n s i : ℝ) : ℂ) := by
  have h1 : (autSq n ((cocycle (phi n s) (phi_isIso s)).1 Complex.conjAe)).1 =
      (dg (fac n s))⁻¹ * Complex.conjAe • dg (fac n s) := by
    change toGL ((phi n s)⁻¹ * tw Complex.conjAe (phi n s)) = _
    rw [map_mul, map_inv, toGL_tw, phi, MulEquiv.apply_symm_apply]
  have h2 : (Complex.conjAe • dg (fac n s) : GL (Fin n) ℂ).1 =
      Matrix.diagonal fun i => conj (fac n s i : ℂ) := by
    ext i j
    rw [gl_smul]
    by_cases hij : i = j
    · subst hij; simp [dg]
    · simp [dg, hij]
  rw [h1, Units.val_mul, h2]
  change Matrix.diagonal _ * _ = _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [sgn, fac]
  split_ifs
  · simp
  · simp

/-- A form of `x₁² + ⋯ + xₙ²` is a nondegenerate form in `n` variables. -/
theorem form_nondegenerate (W : Form ℂ (sq n)) : finrank ℝ W.W = n ∧ ∃ B : W.W →ₗ[ℝ] W.W →ₗ[ℝ] ℝ,
    W.s = strB B ∧ (∀ x y, B x y = B y x) ∧ ∀ x, (∀ y, B x y = 0) → x = 0 := by
  obtain ⟨φ, hφ⟩ := W.split
  obtain ⟨B, hB⟩ := strB_surj W.s
  have hd := φ.finrank_eq
  rw [finrank_baseChange, finrank_baseChange, finrank_fin_fun] at hd
  let BL := LinearMap.BilinForm.baseChange ℂ B
  have hBL : ∀ x y, BL ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) = algebraMap ℝ ℂ (B x y) := fun x y => by
    rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.algebraMap_eq_smul_one]
  rw [← hB, extS_strB (B' := BL) hBL, ext_dia] at hφ
  replace hφ := (isIso_strB (F := ℂ) φ).1 hφ
  have h1 : ∀ x y, diaL (fun _ => 1) (φ.symm x) (φ.symm y) = BL x y := fun x y => by
    rw [← hφ, φ.apply_symm_apply, φ.apply_symm_apply]
  refine ⟨hd.symm, B, hB.symm, fun x y => ?_, fun x hx => ?_⟩
  · apply (algebraMap ℝ ℂ).injective
    rw [← hBL, ← hBL, ← h1, ← h1]
    exact dia_symm _ _ _
  · have h2 : BL ((1 : ℂ) ⊗ₜ[ℝ] x) = 0 := by
      refine LinearMap.ext fun y => ?_
      induction y with
      | tmul a y => rw [LinearMap.BilinForm.baseChange_tmul, hx, zero_smul]; rfl
      | add y y' hy hy' => rw [map_add, hy, hy', map_add]
    have h3 : coord ℝ ℂ n (φ.symm ((1 : ℂ) ⊗ₜ[ℝ] x)) = 0 := funext fun i => by
      have := h1 ((1 : ℂ) ⊗ₜ[ℝ] x) (φ ((coord ℝ ℂ n).symm (Pi.single i 1)))
      rw [h2, φ.symm_apply_apply, diaL_apply, LinearEquiv.apply_symm_apply] at this
      simpa [Pi.single_apply] using this
    refine one_injective (K := ℝ) (L := ℂ) ?_
    rw [map_zero]
    exact (φ.symm.map_eq_zero_iff).1 ((coord ℝ ℂ n).map_eq_zero_iff.1 h3)

/-- Every nondegenerate form in `n` variables is a form of `x₁² + ⋯ + xₙ²`. -/
theorem nondegenerate_form {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hn : finrank ℝ W = n) (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (h : ∀ x y, B x y = B y x)
    (h0 : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ φ : ℂ ⊗[ℝ] (Fin n → ℝ) ≃ₗ[ℂ] ℂ ⊗[ℝ] W, IsIso (extS (sq n)) (extS (strB B)) φ := by
  obtain ⟨s, -, e, he⟩ := normal hn B h h0
  exact ⟨_, (phi_isIso s).trans (up_isIso (L := ℂ) ((isIso_strB e).2 he)).symm⟩

/-- The forms up to isomorphism are listed by the number of signs. -/
theorem list_forms (n : ℕ) : Function.Bijective fun s : Fin (n + 1) =>
    (Quotient.mk (formSetoid (sq n)) (signForm n s)) := by
  constructor
  · intro s s' h
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact Fin.ext (signs (Nat.lt_succ_iff.1 s.2) (Nat.lt_succ_iff.1 s'.2) g ((isIso_strB g).1 hg))
  · intro x
    induction x using Quotient.inductionOn with
    | _ W =>
    obtain ⟨hd, B, hB, h, h0⟩ := form_nondegenerate W
    obtain ⟨s, hs, e, he⟩ := normal hd B h h0
    refine ⟨⟨s, Nat.lt_succ_iff.2 hs⟩, Quotient.sound ⟨e.symm, ?_⟩⟩
    rw [hB]
    exact ((isIso_strB e).2 he).symm

/-- The class of a form in `H¹(G, Oₙ(ℂ))`. -/
noncomputable def orthClass (n : ℕ) (x : Quotient (formSetoid (L := ℂ) (sq n))) :
    H1 (ℂ ≃ₐ[ℝ] ℂ) (orth n) := congrH1 (autSq n) autSq_smul (classOf (sq n) x)

theorem orthClass_bijective (n : ℕ) : Function.Bijective (orthClass n) :=
  (congrH1 (autSq n) autSq_smul).bijective.comp (forms (L := ℂ) (sq n)).1

theorem card_orth (n : ℕ) : Nat.card (H1 (ℂ ≃ₐ[ℝ] ℂ) (orth n)) = n + 1 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ ((orthClass_bijective n).comp (list_forms n))),
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem orthClass_sign (s : ℕ) : ∃ a : Cocycle (ℂ ≃ₐ[ℝ] ℂ) (orth n),
    (a.1 Complex.conjAe).1.1 = Matrix.diagonal (fun i => ((sgn n s i : ℝ) : ℂ)) ∧
    orthClass n (Quotient.mk _ (signForm n s)) = Quotient.mk _ a := by
  refine ⟨mapCocycle (autSq n).toMonoidHom autSq_smul (cocycle (phi n s) (phi_isIso s)), cocycle_conj s, ?_⟩
  rw [orthClass, classOf_eq (sq n) (signForm n s) (phi n s) (phi_isIso s)]
  rfl

end Quadratic

end Arche.Lessons.MissingAlgebra.Descent.EgFormsSpaces
