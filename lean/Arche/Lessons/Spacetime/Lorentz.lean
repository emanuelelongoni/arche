import Mathlib
noncomputable section
open Matrix Set
open scoped MatrixGroups ComplexOrder
namespace Arche.Lessons.Spacetime.Lorentz

/-- Vectors `(t, x, y, z)`. -/
abbrev V := Fin 4 → ℝ
abbrev M := Matrix (Fin 4) (Fin 4) ℝ

/-- The form `t t' - x x' - y y' - z z'`. -/
def form (v w : V) : ℝ := v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3
/-- The matrices that keep the form. -/
def L : Set M := {A | ∀ v w, form (A *ᵥ v) (A *ᵥ w) = form v w}
def η : M := diagonal ![1, -1, -1, -1]
def e₀ : V := ![1, 0, 0, 0]
/-- The set `L₀`. -/
def L₀ : Set M := {A | A ∈ L ∧ A.det = 1 ∧ 0 < A 0 0}

lemma form_eq (v w : V) : form v w = v ⬝ᵥ (η *ᵥ w) := by
  simp [form, η, mulVec_diagonal, dotProduct, Fin.sum_univ_four]; ring

lemma mem_L {A : M} : A ∈ L ↔ Aᵀ * η * A = η := by
  have key (v w : V) : form (A *ᵥ v) (A *ᵥ w) = v ⬝ᵥ ((Aᵀ * η * A) *ᵥ w) := by
    rw [form_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
  constructor
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [key, form_eq] at this
    simpa using this
  · intro h v w
    rw [key, h, form_eq]

lemma η_sq : η * η = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [η, Matrix.mul_apply, Fin.sum_univ_four]

lemma η_det : η.det = -1 := by simp [η, det_diagonal, Fin.prod_univ_four]
lemma η_tr : ηᵀ = η := by simp [η]

lemma mul_mem {A B : M} (hA : A ∈ L) (hB : B ∈ L) : A * B ∈ L := by
  intro v w; rw [← mulVec_mulVec, ← mulVec_mulVec, hA, hB]
lemma one_mem : (1 : M) ∈ L := by intro v w; simp
lemma η_mem : η ∈ L := by rw [mem_L, η_tr, η_sq, one_mul]
lemma neg_mem {A : M} (hA : A ∈ L) : -A ∈ L := by
  rw [mem_L] at *; simpa using hA

/-- The inverse of an element of `L`. -/
def inv (A : M) : M := η * Aᵀ * η
lemma inv_mul {A : M} (hA : A ∈ L) : inv A * A = 1 := by
  rw [inv, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, mem_L.mp hA, η_sq]
lemma mul_inv {A : M} (hA : A ∈ L) : A * inv A = 1 := mul_eq_one_comm.mp (inv_mul hA)
lemma inv_mem {A : M} (hA : A ∈ L) : inv A ∈ L := by
  intro v w
  rw [← hA (inv A *ᵥ v), mulVec_mulVec, mulVec_mulVec, mul_inv hA, one_mulVec, one_mulVec]
lemma transpose_mem {A : M} (hA : A ∈ L) : Aᵀ ∈ L := by
  have : Aᵀ = η * inv A * η := by
    simp only [inv, ← Matrix.mul_assoc, η_sq, Matrix.one_mul]
    rw [Matrix.mul_assoc, η_sq, Matrix.mul_one]
  rw [this]
  exact mul_mem (mul_mem η_mem (inv_mem hA)) η_mem

lemma entry (A : M) (i : Fin 4) : (A *ᵥ e₀) i = A i 0 := by
  simp [mulVec, dotProduct, Fin.sum_univ_four, e₀]

/-- Step 1. -/
lemma det_sq {A : M} (hA : A ∈ L) : A.det = 1 ∨ A.det = -1 := by
  have := congrArg det (mem_L.mp hA)
  rw [det_mul, det_mul, det_transpose, η_det] at this
  exact mul_self_eq_one_iff.mp (by linarith)
lemma column {A : M} (hA : A ∈ L) :
    A 0 0 ^ 2 = 1 + A 1 0 ^ 2 + A 2 0 ^ 2 + A 3 0 ^ 2 := by
  have := hA e₀ e₀
  simp only [form, entry] at this
  simp [e₀] at this
  linarith
lemma row {A : M} (hA : A ∈ L) :
    A 0 0 ^ 2 = 1 + A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2 := column (transpose_mem hA)

/-- Step 2, the case of two positive signs. -/
lemma pos_mul {A B : M} (hA : A ∈ L) (hB : B ∈ L) (a : 0 < A 0 0) (b : 0 < B 0 0) :
    0 < (A * B) 0 0 := by
  have r := row hA
  have c := column hB
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 3 => A 0 i.succ)
    (fun i : Fin 3 => B i.succ 0)
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl] at cs
  rw [show A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2 = A 0 0 ^ 2 - 1 by linarith,
    show B 1 0 ^ 2 + B 2 0 ^ 2 + B 3 0 ^ 2 = B 0 0 ^ 2 - 1 by linarith] at cs
  have lt : |A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0| < A 0 0 * B 0 0 := by
    apply abs_lt_of_sq_lt_sq _ (mul_pos a b).le
    nlinarith [sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 0 3),
      sq_nonneg (B 1 0), sq_nonneg (B 2 0), sq_nonneg (B 3 0)]
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  linarith [(abs_lt.mp lt).1]

lemma corner_ne {A : M} (hA : A ∈ L) : A 0 0 ≠ 0 := by
  intro h; have := column hA; rw [h] at this; nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 2 0),
    sq_nonneg (A 3 0)]

/-- Step 2. The sign of `a₀₀` is multiplicative; the other cases by the change to `-A`, `-B`. -/
lemma sign_mul' {A B : M} (hA : A ∈ L) (hB : B ∈ L) :
    SignType.sign ((A * B) 0 0) = SignType.sign (A 0 0) * SignType.sign (B 0 0) := by
  rcases (corner_ne hA).lt_or_gt with a | a <;> rcases (corner_ne hB).lt_or_gt with b | b
  · have := pos_mul (neg_mem hA) (neg_mem hB) (by simpa using a) (by simpa using b)
    rw [neg_mul_neg] at this
    simp [sign_pos this, sign_neg a, sign_neg b]
  · have := pos_mul (neg_mem hA) hB (by simpa using a) b
    rw [Matrix.neg_mul, Matrix.neg_apply, neg_pos] at this
    simp [sign_neg this, sign_neg a, sign_pos b]
  · have := pos_mul hA (neg_mem hB) a (by simpa using b)
    rw [Matrix.mul_neg, Matrix.neg_apply, neg_pos] at this
    simp [sign_neg this, sign_pos a, sign_neg b]
  · simp [sign_pos (pos_mul hA hB a b), sign_pos a, sign_pos b]

/-! Step 3 -/

/-- The Hermitian matrix of a vector. -/
def H (v : V) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 0 + v 3 : ℂ), v 1 - Complex.I * v 2; v 1 + Complex.I * v 2, v 0 - v 3]
/-- The coordinates of a matrix, the inverse of `H` on the Hermitian matrices. -/
def coord (K : Matrix (Fin 2) (Fin 2) ℂ) : V :=
  ![((K 0 0).re + (K 1 1).re) / 2, (K 1 0).re, (K 1 0).im, ((K 0 0).re - (K 1 1).re) / 2]

lemma coord_H (v : V) : coord (H v) = v := by
  ext i; fin_cases i <;> simp [coord, H]
lemma H_inj {v w : V} (h : H v = H w) : v = w := by rw [← coord_H v, h, coord_H]
lemma H_herm (v : V) : (H v)ᴴ = H v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H, sub_eq_add_neg]
lemma H_coord {K : Matrix (Fin 2) (Fin 2) ℂ} (h : Kᴴ = K) : H (coord K) = K := by
  have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0)
  have h11 := congrArg Complex.im (congrFun (congrFun h 1) 1)
  have h01 := congrFun (congrFun h 0) 1
  simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at h00 h11 h01
  ext i j; fin_cases i <;> fin_cases j
  · apply Complex.ext <;> simp [H, coord] <;> linarith
  · change _ = K 0 1
    rw [← h01]; apply Complex.ext <;> simp [H, coord]
  · apply Complex.ext <;> simp [H, coord]
  · apply Complex.ext <;> simp [H, coord] <;> linarith

lemma H_add (v w : V) : H (v + w) = H v + H w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H] <;> ring
lemma H_smul (c : ℝ) (v : V) : H (c • v) = (c : ℂ) • H v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H] <;> ring

/-- The idea: the form is the determinant. -/
lemma det_H (v : V) : (H v).det = (form v v : ℂ) := by
  simp only [H, det_fin_two_of, form]; push_cast
  linear_combination (v 2 : ℂ) ^ 2 * Complex.I_sq

lemma polar (v w : V) : 2 * form v w = form (v + w) (v + w) - form v v - form w w := by
  simp [form]; ring

lemma act_herm (S : Matrix (Fin 2) (Fin 2) ℂ) (v : V) : (S * H v * Sᴴ)ᴴ = S * H v * Sᴴ := by
  simp [conjTranspose_mul, H_herm, Matrix.mul_assoc]

/-- The matrix `Λ_S`. -/
def Λ (S : Matrix (Fin 2) (Fin 2) ℂ) : M := LinearMap.toMatrix'
  { toFun v := coord (S * H v * Sᴴ)
    map_add' v w := H_inj (by
      rw [H_coord (act_herm S _), H_add, H_add, H_coord (act_herm S _), H_coord (act_herm S _),
        Matrix.mul_add, Matrix.add_mul])
    map_smul' c v := H_inj (by
      rw [RingHom.id_apply, H_coord (act_herm S _), H_smul, H_smul, H_coord (act_herm S _),
        Matrix.mul_smul, Matrix.smul_mul]) }

lemma Λ_spec (S : Matrix (Fin 2) (Fin 2) ℂ) (v : V) : H (Λ S *ᵥ v) = S * H v * Sᴴ := by
  rw [Λ, LinearMap.toMatrix'_mulVec]; exact H_coord (act_herm S v)

lemma Λ_unique {S : Matrix (Fin 2) (Fin 2) ℂ} {A : M} (h : ∀ v, H (A *ᵥ v) = S * H v * Sᴴ) :
    A = Λ S := by
  apply Matrix.ext_of_mulVec_single
  intro i
  exact H_inj ((h _).trans (Λ_spec S _).symm)

lemma Λ_mul (S T : Matrix (Fin 2) (Fin 2) ℂ) : Λ (S * T) = Λ S * Λ T := by
  symm; apply Λ_unique; intro v
  rw [← mulVec_mulVec, Λ_spec, Λ_spec, conjTranspose_mul]; simp only [Matrix.mul_assoc]

lemma Λ_one : Λ 1 = 1 := by symm; apply Λ_unique; intro v; simp

lemma Λ_L {S : Matrix (Fin 2) (Fin 2) ℂ} (h : S.det = 1) : Λ S ∈ L := by
  have q (v : V) : form (Λ S *ᵥ v) (Λ S *ᵥ v) = form v v := by
    have := det_H (Λ S *ᵥ v)
    rw [Λ_spec, det_mul, det_mul, det_conjTranspose, h, det_H] at this
    simpa using this.symm
  intro v w
  have := polar (Λ S *ᵥ v) (Λ S *ᵥ w)
  rw [← mulVec_add, q, q, q] at this
  linarith [polar v w]

/-- The `t`-coordinate of `Λ_S e₀` is half the trace of `S S*`. -/
lemma Λ_corner {S : Matrix (Fin 2) (Fin 2) ℂ} (h : S.det = 1) : 0 < Λ S 0 0 := by
  have he : H e₀ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [H, e₀]
  have := congrFun (congrArg coord (Λ_spec S e₀)) 0
  rw [coord_H, entry, he, Matrix.mul_one] at this
  rw [this]
  simp only [coord, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Matrix.cons_val_zero, Complex.add_re, Complex.ofReal_re]
  by_contra hn
  have a := Complex.normSq_nonneg (S 0 0)
  have b := Complex.normSq_nonneg (S 0 1)
  have c := Complex.normSq_nonneg (S 1 0)
  have d := Complex.normSq_nonneg (S 1 1)
  have a0 : S 0 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have b0 : S 0 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  rw [det_fin_two, a0, b0] at h
  simp at h

/-- `det Λ_S = 1`, because `S` is a product of transvections and each of them is a square. -/
lemma Λ_det (S : SL(2, ℂ)) : (Λ (S : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
  have mul (A B : SL(2, ℂ)) : (Λ ((A * B : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (Λ (A : Matrix (Fin 2) (Fin 2) ℂ)).det * (Λ (B : Matrix (Fin 2) (Fin 2) ℂ)).det := by
    change (Λ ((A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ))).det = _
    rw [Λ_mul, det_mul]
  have gen (i j : Fin 2) (hij : i ≠ j) (c : ℂ) :
      (Λ (SpecialLinearGroup.transvection hij c : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
    have half : c = c / 2 + c / 2 := by ring
    rw [half, SpecialLinearGroup.transvection_add, mul]
    rcases det_sq (Λ_L (SpecialLinearGroup.transvection hij (c / 2)).det_coe) with h | h <;>
      rw [h] <;> norm_num
  let P : SL(2, ℂ) → Prop := fun T => (Λ (T : Matrix (Fin 2) (Fin 2) ℂ)).det = 1
  have step : ∀ A B, P A → P B → P (A * B) := by
    intro A B a b
    change (Λ (A : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 at a
    change (Λ (B : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 at b
    exact (mul A B).trans (by rw [a, b, one_mul])
  exact SL2.transvection_induction P gen step S

lemma Λ_mem (S : SL(2, ℂ)) : Λ (S : Matrix (Fin 2) (Fin 2) ℂ) ∈ L₀ := ⟨Λ_L S.det_coe, Λ_det S, Λ_corner S.det_coe⟩

/-- Step 6. The kernel. -/
lemma kernel (S : SL(2, ℂ)) (h : Λ (S : Matrix (Fin 2) (Fin 2) ℂ) = 1) : S = 1 ∨ S = -1 := by
  have spec (v : V) : (S : Matrix (Fin 2) (Fin 2) ℂ) * H v * (S : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = H v := by rw [← Λ_spec, h, one_mulVec]
  have he : H e₀ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [H, e₀]
  have unit : (S : Matrix (Fin 2) (Fin 2) ℂ) * (S : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by simpa [he] using spec e₀
  have unit' := mul_eq_one_comm.mp unit
  have com (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : Kᴴ = K) : (S : Matrix (Fin 2) (Fin 2) ℂ) * K = K * (S : Matrix (Fin 2) (Fin 2) ℂ) := by
    have := congrArg (· * (S : Matrix (Fin 2) (Fin 2) ℂ)) (spec (coord K))
    simpa only [H_coord hK, Matrix.mul_assoc, unit', Matrix.mul_one] using this
  have all (K : Matrix (Fin 2) (Fin 2) ℂ) : (S : Matrix (Fin 2) (Fin 2) ℂ) * K = K * (S : Matrix (Fin 2) (Fin 2) ℂ) := by
    let P := (2⁻¹ : ℂ) • (K + Kᴴ)
    let Q := (-(Complex.I / 2)) • (K - Kᴴ)
    have hP : Pᴴ = P := by simp [P, conjTranspose_smul, add_comm]
    have hQ : Qᴴ = Q := by
      simp only [Q, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      rw [← neg_sub K, smul_neg, ← neg_smul]
      congr 1
      simp [neg_div]
    have dec : K = P + Complex.I • Q := by
      simp only [P, Q, smul_smul]
      rw [show Complex.I * -(Complex.I / 2) = 2⁻¹ by
        linear_combination (-1 / 2 : ℂ) * Complex.I_sq]
      ext i j; simp; ring
    clear_value P Q
    rw [dec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, com P hP, com Q hQ]
  obtain ⟨s, hs⟩ := mem_range_scalar_of_commute_single (M := (S : Matrix (Fin 2) (Fin 2) ℂ)) (fun i j _ => (all _).symm)
  have d := S.det_coe
  rw [← hs] at d
  simp [scalar_apply] at d
  rcases d with rfl | rfl
  · left; ext i j; rw [← hs]; simp [scalar_apply]
  · right; apply Subtype.ext; change (S : Matrix (Fin 2) (Fin 2) ℂ) = -1; rw [← hs]
    ext i j; fin_cases i <;> fin_cases j <;> simp [scalar_apply]

/-! Step 4 -/

/-- The boost: `t + z` is multiplied by `e^u` and `t - z` by `e^{-u}`. -/
def Bo (u : ℝ) : M :=
  !![Real.cosh u, 0, 0, Real.sinh u; 0, 1, 0, 0; 0, 0, 1, 0; Real.sinh u, 0, 0, Real.cosh u]
/-- The rotation about the `z`-axis. -/
def Rz (θ : ℝ) : M :=
  !![1, 0, 0, 0; 0, Real.cos θ, -Real.sin θ, 0; 0, Real.sin θ, Real.cos θ, 0; 0, 0, 0, 1]
/-- The rotation about the `y`-axis, `z + i x` is multiplied by `e^{iθ}`. -/
def Ry (θ : ℝ) : M :=
  !![1, 0, 0, 0; 0, Real.cos θ, 0, Real.sin θ; 0, 0, 1, 0; 0, -Real.sin θ, 0, Real.cos θ]

lemma boost_spec (u : ℝ) (v : V) :
    (Bo u *ᵥ v) 0 + (Bo u *ᵥ v) 3 = Real.exp u * (v 0 + v 3) ∧
    (Bo u *ᵥ v) 0 - (Bo u *ᵥ v) 3 = Real.exp (-u) * (v 0 - v 3) ∧
    (Bo u *ᵥ v) 1 = v 1 ∧ (Bo u *ᵥ v) 2 = v 2 := by
  have a := Real.cosh_add_sinh u
  have b := Real.cosh_sub_sinh u
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Bo, mulVec, dotProduct, Fin.sum_univ_four]
  · linear_combination (v 0 + v 3) * a
  · linear_combination (v 0 - v 3) * b

/-- `diag(e^{u/2}, e^{-u/2})`. -/
def sB (u : ℝ) : SL(2, ℂ) := ⟨!![(Real.exp (u / 2) : ℂ), 0; 0, (Real.exp (-(u / 2)) : ℂ)], by
  rw [det_fin_two_of, ← Complex.ofReal_mul, ← Real.exp_add]; simp⟩
/-- `diag(e^{-iθ/2}, e^{iθ/2})`. -/
def sZ (θ : ℝ) : SL(2, ℂ) :=
  ⟨!![Complex.exp (-(θ / 2 : ℝ) * Complex.I), 0; 0, Complex.exp ((θ / 2 : ℝ) * Complex.I)], by
    rw [det_fin_two_of, ← Complex.exp_add]; simp⟩
/-- The real rotation of the plane by half the angle. -/
def sY (θ : ℝ) : SL(2, ℂ) :=
  ⟨!![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ); (Real.sin (θ / 2) : ℂ),
    (Real.cos (θ / 2) : ℂ)], by
    rw [det_fin_two_of]; norm_cast; linarith [Real.sin_sq_add_cos_sq (θ / 2)]⟩

lemma half_cos (θ : ℝ) : Real.cos θ =
    Real.cos (θ / 2) * Real.cos (θ / 2) - Real.sin (θ / 2) * Real.sin (θ / 2) := by
  rw [← sq, ← sq, ← Real.cos_two_mul']; congr 1; ring
lemma half_sin (θ : ℝ) : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  rw [← Real.sin_two_mul]; congr 1; ring

lemma Λ_boost (u : ℝ) : Bo u = Λ (sB u : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Λ_unique
  intro v
  have a : Real.exp u = Real.exp (u / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have b : Real.exp (-u) = Real.exp (-(u / 2)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have c : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
  obtain ⟨h1, h2, h3, h4⟩ := boost_spec u v
  rw [a] at h1
  rw [b] at h2
  change _ = !![(Real.exp (u / 2) : ℂ), 0; 0, (Real.exp (-(u / 2)) : ℂ)] * H v *
    !![(Real.exp (u / 2) : ℂ), 0; 0, (Real.exp (-(u / 2)) : ℂ)]ᴴ
  generalize Bo u *ᵥ v = w at *
  generalize Real.exp (u / 2) = p at *
  generalize Real.exp (-(u / 2)) = q at *
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_two, h3, h4]
  · linear_combination h1
  · linear_combination (-(v 1)) * c
  · linear_combination (-(v 2)) * c
  · linear_combination (-(v 1)) * c
  · linear_combination (-(v 2)) * c
  · linear_combination h2

lemma Λ_Rz (θ : ℝ) : Rz θ = Λ (sZ θ : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Λ_unique
  intro v
  have one := Real.sin_sq_add_cos_sq (θ / 2)
  change _ = !![Complex.exp (-(θ / 2 : ℝ) * Complex.I), 0; 0, Complex.exp ((θ / 2 : ℝ) * Complex.I)]
    * H v * !![Complex.exp (-(θ / 2 : ℝ) * Complex.I), 0; 0, Complex.exp ((θ / 2 : ℝ) * Complex.I)]ᴴ
  rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg,
    Real.sin_neg, Rz, half_cos θ, half_sin θ]
  generalize Real.cos (θ / 2) = c at *
  generalize Real.sin (θ / 2) = s at *
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct, Fin.sum_univ_four]
  all_goals
    first
    | ring1
    | linear_combination (v 0 + v 3) * one
    | linear_combination (v 0 - v 3) * one
    | linear_combination (-(v 0 + v 3)) * one
    | linear_combination (-(v 0 - v 3)) * one

lemma Λ_Ry (θ : ℝ) : Ry θ = Λ (sY θ : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Λ_unique
  intro v
  have one := Real.sin_sq_add_cos_sq (θ / 2)
  change _ = !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ); (Real.sin (θ / 2) : ℂ),
    (Real.cos (θ / 2) : ℂ)] * H v * !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
    (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]ᴴ
  rw [Ry, half_cos θ, half_sin θ]
  generalize Real.cos (θ / 2) = c at *
  generalize Real.sin (θ / 2) = s at *
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct, Fin.sum_univ_four]
  all_goals
    first
    | ring1
    | linear_combination (v 0 + v 3) * one
    | linear_combination (v 0 - v 3) * one
    | linear_combination (-(v 0 + v 3)) * one
    | linear_combination (-(v 0 - v 3)) * one
    | linear_combination (v 0) * one
    | linear_combination (-(v 0)) * one
    | linear_combination (v 2) * one
    | linear_combination (-(v 2)) * one

/-- A turn: an element of `L` that fixes `e₀` and acts on the space of the vectors
`(0, x, y, z)` as a rotation; see `turn_space`. -/
def Turn (R : M) : Prop := R ∈ L ∧ R *ᵥ e₀ = e₀ ∧ R.det = 1

lemma e0_form (v : V) : form v e₀ = v 0 := by simp [form, e₀]

/-- A turn maps the space to itself and keeps `x² + y² + z²` there. -/
lemma turn_space {R : M} (h : Turn R) (v : V) (hv : v 0 = 0) : (R *ᵥ v) 0 = 0 ∧
    (R *ᵥ v) 1 ^ 2 + (R *ᵥ v) 2 ^ 2 + (R *ᵥ v) 3 ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  have a : (R *ᵥ v) 0 = 0 := by
    have := h.1 v e₀
    rwa [h.2.1, e0_form, e0_form, hv] at this
  refine ⟨a, ?_⟩
  have := h.1 v v
  simp only [form, a, hv] at this
  linarith

lemma inv_det {A : M} (hA : A ∈ L) (h : A.det = 1) : (inv A).det = 1 := by
  have := congrArg det (inv_mul hA)
  rwa [det_mul, h, mul_one, det_one] at this

lemma turn_mul {R S : M} (hR : Turn R) (hS : Turn S) : Turn (R * S) :=
  ⟨mul_mem hR.1 hS.1, by rw [← mulVec_mulVec, hS.2.1, hR.2.1], by
    rw [det_mul, hR.2.2, hS.2.2, one_mul]⟩

lemma Rz_turn (θ : ℝ) : Turn (Rz θ) := by
  have h := Λ_mem (sZ θ)
  rw [← Λ_Rz] at h
  exact ⟨h.1, by ext i; rw [entry]; fin_cases i <;> simp [Rz, e₀], h.2.1⟩
lemma Ry_turn (θ : ℝ) : Turn (Ry θ) := by
  have h := Λ_mem (sY θ)
  rw [← Λ_Ry] at h
  exact ⟨h.1, by ext i; rw [entry]; fin_cases i <;> simp [Ry, e₀], h.2.1⟩
lemma Bo_mem (u : ℝ) : Bo u ∈ L₀ := by rw [Λ_boost]; exact Λ_mem _

/-- Polar coordinates in the plane. -/
lemma polar_plane (p q : ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ r ^ 2 = p ^ 2 + q ^ 2 ∧
    p = r * Real.cos θ ∧ q = r * Real.sin θ := by
  refine ⟨‖(⟨p, q⟩ : ℂ)‖, Complex.arg ⟨p, q⟩, norm_nonneg _, ?_, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_mk]; ring
  · exact (Complex.norm_mul_cos_arg ⟨p, q⟩).symm
  · exact (Complex.norm_mul_sin_arg ⟨p, q⟩).symm

/-- A rotation about the `y`-axis and then one about the `z`-axis take a vector on the `z`-axis to
any given vector of the same length. -/
lemma reach (w : V) (r : ℝ) (hr : 0 ≤ r) (h0 : w 0 = 0)
    (h : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = r ^ 2) :
    ∃ a b : ℝ, (Rz a * Ry b) *ᵥ ![0, 0, 0, r] = w := by
  obtain ⟨ρ, a, hρ, sq, h1, h2⟩ := polar_plane (w 1) (w 2)
  obtain ⟨σ, b, hσ, sq', h3, h4⟩ := polar_plane (w 3) ρ
  have : σ = r := (sq_eq_sq₀ hσ hr).mp (by linarith)
  subst this
  refine ⟨a, b, ?_⟩
  rw [← mulVec_mulVec]
  ext i
  fin_cases i <;> simp [Rz, Ry, mulVec, dotProduct, Fin.sum_univ_four]
  · exact h0.symm
  · rw [h1, h4]; ring
  · rw [h2, h4]; ring
  · rw [h3]; ring

/-- What remains fixes the `z`-axis, so it is a rotation about it. -/
lemma about_axis {T : M} (h : Turn T) (h3 : T *ᵥ ![0, 0, 0, 1] = ![0, 0, 0, 1]) :
    ∃ c, T = Rz c := by
  have c0 (i : Fin 4) : T i 0 = e₀ i := by rw [← entry T i, h.2.1]
  have c3 (i : Fin 4) : T i 3 = (![0, 0, 0, 1] : V) i := by
    rw [← h3]; simp [mulVec, dotProduct, Fin.sum_univ_four]
  have g := mem_L.mp h.1
  have e (i j : Fin 4) := congrFun (congrFun g i) j
  simp only [η, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, diagonal_apply] at e
  have a00 := c0 0; have a10 := c0 1; have a20 := c0 2; have a30 := c0 3
  have a03 := c3 0; have a13 := c3 1; have a23 := c3 2; have a33 := c3 3
  simp [e₀] at a00 a10 a20 a30 a03 a13 a23 a33
  have a01 := e 0 1; have a02 := e 0 2; have a31 := e 3 1; have a32 := e 3 2
  have b11 := e 1 1; have b22 := e 2 2; have b12 := e 1 2
  simp [a00, a10, a20, a30, a03, a13, a23, a33] at a01 a02 a31 a32 b11 b22 b12
  simp [a01, a02, a31, a32] at b11 b22 b12
  have d := h.2.2
  rw [det_succ_row_zero] at d
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, a00, a10, a20, a30, a13, a23, a33,
    a31, a32] at d
  have z : (T 1 1 - T 2 2) ^ 2 + (T 1 2 + T 2 1) ^ 2 = 0 := by nlinarith
  have z1 : T 1 1 = T 2 2 := by nlinarith [sq_nonneg (T 1 1 - T 2 2), sq_nonneg (T 1 2 + T 2 1)]
  have z2 : T 1 2 = -T 2 1 := by nlinarith [sq_nonneg (T 1 1 - T 2 2), sq_nonneg (T 1 2 + T 2 1)]
  obtain ⟨r, c, hr, sq, h1, h2⟩ := polar_plane (T 1 1) (T 2 1)
  have : r = 1 := (sq_eq_sq₀ hr zero_le_one).mp (by linarith)
  rw [this, one_mul] at h1 h2
  refine ⟨c, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rz, a00, a10, a20, a30, a03, a13, a23, a33, a01, a02, a31, a32, ← h1, ← h2, z2, z1]

/-- Step 4. Every rotation is a product of three rotations about the axes. -/
lemma euler {R : M} (h : Turn R) : ∃ a b c, R = Rz a * Ry b * Rz c := by
  obtain ⟨h0, h1⟩ := turn_space h ![0, 0, 0, 1] rfl
  obtain ⟨a, b, hab⟩ := reach (R *ᵥ ![0, 0, 0, 1]) 1 zero_le_one h0 (by rw [h1]; simp)
  have tP := turn_mul (Rz_turn a) (Ry_turn b)
  set P := Rz a * Ry b
  have back (v : V) : inv P *ᵥ (P *ᵥ v) = v := by rw [mulVec_mulVec, inv_mul tP.1, one_mulVec]
  have tT : Turn (inv P * R) := ⟨mul_mem (inv_mem tP.1) h.1, by
    rw [← mulVec_mulVec, h.2.1]; nth_rw 1 [← tP.2.1]; rw [back], by
    rw [det_mul, inv_det tP.1 tP.2.2, h.2.2, one_mul]⟩
  obtain ⟨c, hc⟩ := about_axis tT (by rw [← mulVec_mulVec, ← hab, back])
  exact ⟨a, b, c, by rw [← hc, ← Matrix.mul_assoc, mul_inv tP.1, Matrix.one_mul]⟩

/-- Step 4. All turns are of the form `Λ_S`. -/
lemma turn_reached {R : M} (h : Turn R) :
    ∃ S : SL(2, ℂ), Λ (S : Matrix (Fin 2) (Fin 2) ℂ) = R := by
  obtain ⟨a, b, c, rfl⟩ := euler h
  refine ⟨sZ a * sY b * sZ c, ?_⟩
  change Λ ((sZ a : Matrix (Fin 2) (Fin 2) ℂ) * (sY b : Matrix (Fin 2) (Fin 2) ℂ) *
    (sZ c : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [Λ_mul, Λ_mul, ← Λ_Rz, ← Λ_Rz, ← Λ_Ry]

/-- Step 5. A turn, a boost and a turn. -/
lemma decompose {A : M} (hA : A ∈ L₀) :
    ∃ R₁ u R₂, Turn R₁ ∧ 0 ≤ u ∧ Turn R₂ ∧ A = R₁ * Bo u * R₂ := by
  obtain ⟨hL, hd, h0⟩ := hA
  have col := column hL
  have ge : 0 ≤ A 0 0 ^ 2 - 1 := by
    linarith [sq_nonneg (A 1 0), sq_nonneg (A 2 0), sq_nonneg (A 3 0)]
  let u := Real.arsinh √(A 0 0 ^ 2 - 1)
  have hs : Real.sinh u = √(A 0 0 ^ 2 - 1) := Real.sinh_arsinh _
  have hs2 : Real.sinh u ^ 2 = A 0 0 ^ 2 - 1 := by rw [hs, Real.sq_sqrt ge]
  have hc : Real.cosh u = A 0 0 :=
    (sq_eq_sq₀ (Real.cosh_pos u).le h0.le).mp (by rw [Real.cosh_sq, hs2]; ring)
  have hu : 0 ≤ u := Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)
  obtain ⟨a, b, hab⟩ := reach ![0, A 1 0, A 2 0, A 3 0] (Real.sinh u)
    (by rw [hs]; exact Real.sqrt_nonneg _) rfl (by simp; linarith)
  have tP := turn_mul (Rz_turn a) (Ry_turn b)
  set R := Rz a * Ry b
  have be : Bo u *ᵥ e₀ = A 0 0 • e₀ + ![0, 0, 0, Real.sinh u] := by
    ext i; rw [entry]; fin_cases i <;> simp [Bo, e₀, hc]
  have first : (R * Bo u) *ᵥ e₀ = A *ᵥ e₀ := by
    rw [← mulVec_mulVec, be, mulVec_add, mulVec_smul, tP.2.1, hab]
    ext i; rw [entry]; fin_cases i <;> simp [e₀]
  have hB := Bo_mem u
  have hQ : R * Bo u ∈ L := mul_mem tP.1 hB.1
  have dQ : (R * Bo u).det = 1 := by rw [det_mul, tP.2.2, hB.2.1, one_mul]
  refine ⟨R, u, inv (R * Bo u) * A, tP, hu, ⟨mul_mem (inv_mem hQ) hL, ?_, ?_⟩, ?_⟩
  · rw [← mulVec_mulVec, ← first, mulVec_mulVec, inv_mul hQ, one_mulVec]
  · rw [det_mul, inv_det hQ dQ, hd, one_mul]
  · rw [← Matrix.mul_assoc, mul_inv hQ, Matrix.one_mul]

lemma onto {A : M} (hA : A ∈ L₀) : ∃ S : SL(2, ℂ), Λ (S : Matrix (Fin 2) (Fin 2) ℂ) = A := by
  obtain ⟨R₁, u, R₂, h₁, -, h₂, rfl⟩ := decompose hA
  obtain ⟨S₁, rfl⟩ := turn_reached h₁
  obtain ⟨S₂, rfl⟩ := turn_reached h₂
  refine ⟨S₁ * sB u * S₂, ?_⟩
  change Λ ((S₁ : Matrix (Fin 2) (Fin 2) ℂ) * (sB u : Matrix (Fin 2) (Fin 2) ℂ) *
    (S₂ : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [Λ_mul, Λ_mul, ← Λ_boost]

/-! Step 7 -/

lemma L₀_mul {A B : M} (hA : A ∈ L₀) (hB : B ∈ L₀) : A * B ∈ L₀ :=
  ⟨mul_mem hA.1 hB.1, by rw [det_mul, hA.2.1, hB.2.1, one_mul], pos_mul hA.1 hB.1 hA.2.2 hB.2.2⟩

lemma turn_L₀ {R : M} (h : Turn R) : R ∈ L₀ := by
  refine ⟨h.1, h.2.2, ?_⟩
  rw [← entry R 0, h.2.1]; simp [e₀]

/-- The path: all angles and `u` go to `0` linearly. -/
lemma pathConnected : IsPathConnected L₀ := by
  have cz (a : ℝ) : Continuous fun s : ℝ => Rz (s * a) := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Rz] <;> fun_prop
  have cy (a : ℝ) : Continuous fun s : ℝ => Ry (s * a) := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Ry] <;> fun_prop
  have cb (a : ℝ) : Continuous fun s : ℝ => Bo (s * a) := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Bo] <;> fun_prop
  have z0 : Rz 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rz]
  have y0 : Ry 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ry]
  have b0 : Bo 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Bo]
  refine ⟨1, ⟨one_mem, det_one, by simp⟩, fun {A} hA => ?_⟩
  obtain ⟨R₁, u, R₂, h₁, -, h₂, rfl⟩ := decompose hA
  obtain ⟨a, b, c, rfl⟩ := euler h₁
  obtain ⟨d, e, f, rfl⟩ := euler h₂
  refine JoinedIn.ofLine (f := fun s : ℝ => Rz (s * a) * Ry (s * b) * Rz (s * c) * Bo (s * u) *
    (Rz (s * d) * Ry (s * e) * Rz (s * f))) ?_ ?_ ?_ ?_
  · exact ((((cz a).matrix_mul (cy b)).matrix_mul (cz c)).matrix_mul (cb u)).matrix_mul
      (((cz d).matrix_mul (cy e)).matrix_mul (cz f)) |>.continuousOn
  · simp [z0, y0, b0]
  · simp
  · rintro _ ⟨s, -, rfl⟩
    exact L₀_mul (L₀_mul (turn_L₀ (turn_mul (turn_mul (Rz_turn _) (Ry_turn _)) (Rz_turn _)))
      (Bo_mem _)) (turn_L₀ (turn_mul (turn_mul (Rz_turn _) (Ry_turn _)) (Rz_turn _)))

/-- A continuous function without zeros keeps its sign on a connected set. -/
lemma sign_const {K : Set M} (hK : IsPreconnected K) {f : M → ℝ} (hf : Continuous f)
    (h : ∀ A ∈ K, f A ≠ 0) {A B : M} (hA : A ∈ K) (hB : B ∈ K) :
    SignType.sign (f A) = SignType.sign (f B) := by
  have key {A B : M} (hA : A ∈ K) (hB : B ∈ K) (a : f A < 0) (b : 0 < f B) : False := by
    obtain ⟨C, hC, e⟩ := hK.intermediate_value hA hB hf.continuousOn ⟨a.le, b.le⟩
    exact h C hC e
  rcases (h A hA).lt_or_gt with a | a <;> rcases (h B hB).lt_or_gt with b | b
  · rw [sign_neg a, sign_neg b]
  · exact (key hA hB a b).elim
  · exact (key hB hA b a).elim
  · rw [sign_pos a, sign_pos b]

/-- The Lorentz group as a group. -/
def Lor : Subgroup (GL (Fin 4) ℝ) where
  carrier := {g | (g : M) ∈ L}
  mul_mem' := mul_mem
  one_mem' := one_mem
  inv_mem' {g} hg := by
    change ((g⁻¹ : GL (Fin 4) ℝ) : M) ∈ L
    have : ((g⁻¹ : GL (Fin 4) ℝ) : M) = inv (g : M) :=
      (inv_eq_right_inv (mul_inv hg)) |> fun h => by rw [coe_units_inv, h]
    rw [this]; exact inv_mem hg

/-- The matrix of an element. -/
def mat (g : Lor) : M := ((g : GL (Fin 4) ℝ) : M)
lemma mat_mem (g : Lor) : mat g ∈ L := g.property
lemma mat_mul (g h : Lor) : mat (g * h) = mat g * mat h := rfl
lemma mat_one : mat 1 = 1 := rfl
lemma mat_inj {g h : Lor} (e : mat g = mat h) : g = h := Subtype.ext (Units.ext e)
/-- Every matrix that keeps the form is invertible, and so it belongs to the group. -/
def lift (A : M) (hA : A ∈ L) : Lor := ⟨⟨A, inv A, mul_inv hA, inv_mul hA⟩, hA⟩
lemma mat_lift (A : M) (hA : A ∈ L) : mat (lift A hA) = A := rfl

/-- The two signs. -/
def signs : Lor →* SignType × SignType where
  toFun g := (SignType.sign (mat g).det, SignType.sign (mat g 0 0))
  map_one' := by simp [mat_one]
  map_mul' g h := by
    rw [mat_mul, det_mul, sign_mul, sign_mul' (mat_mem g) (mat_mem h)]; rfl

lemma sign_det_one {A : M} (hA : A ∈ L) : SignType.sign A.det = 1 ↔ A.det = 1 := by
  rcases det_sq hA with h | h <;> rw [h] <;> norm_num

/-- The subgroup `L₀`, the kernel of the two signs. -/
def Lor₀ : Subgroup Lor := signs.toHomUnits.ker

lemma signs_eq {g : Lor} : signs g = 1 ↔ mat g ∈ L₀ := by
  change (SignType.sign (mat g).det, SignType.sign (mat g 0 0)) = (1, 1) ↔ _
  rw [Prod.mk.injEq, sign_det_one (mat_mem g), sign_eq_one_iff]
  exact ⟨fun h => ⟨mat_mem g, h⟩, fun h => h.2⟩

lemma mem_Lor₀ {g : Lor} : g ∈ Lor₀ ↔ mat g ∈ L₀ := by
  rw [Lor₀, MonoidHom.mem_ker, ← signs_eq, ← Units.val_eq_one, MonoidHom.coe_toHomUnits]

lemma coset {g h : Lor} : g⁻¹ * h ∈ Lor₀ ↔
    SignType.sign (mat g).det = SignType.sign (mat h).det ∧
    SignType.sign (mat g 0 0) = SignType.sign (mat h 0 0) := by
  rw [Lor₀, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, ← Units.val_inj,
    MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]
  exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

/-- The values at `1`, `-1`, `η` and `-η`. -/
lemma four : signs (lift 1 one_mem) = (1, 1) ∧ signs (lift (-1) (neg_mem one_mem)) = (1, -1) ∧
    signs (lift η η_mem) = (-1, 1) ∧ signs (lift (-η) (neg_mem η_mem)) = (-1, -1) := by
  have d (A : M) : (-A).det = A.det := by simp [det_neg, show (-1 : ℝ) ^ 4 = 1 by norm_num]
  have n : SignType.sign (-1 : ℝ) = -1 := sign_neg (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [signs, MonoidHom.coe_mk, OneHom.coe_mk, mat_lift, d, det_one, η_det, n, sign_one,
      Prod.mk.injEq, true_and, Matrix.neg_apply, Matrix.one_apply_eq] <;> simp [η, n]

lemma surj : Function.Surjective signs.toHomUnits := by
  rintro ⟨⟨p, q⟩, ⟨p', q'⟩, h, h'⟩
  obtain ⟨h1, h2, h3, h4⟩ := four
  have hp := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  simp only [Prod.mk_mul_mk, Prod.fst_one, Prod.snd_one] at hp hq
  have cp : p = 1 ∨ p = -1 := by clear * - hp; revert p p'; decide
  have cq : q = 1 ∨ q = -1 := by clear * - hq; revert q q'; decide
  rcases cp with rfl | rfl <;> rcases cq with rfl | rfl
  · exact ⟨_, Units.ext h1⟩
  · exact ⟨_, Units.ext h2⟩
  · exact ⟨_, Units.ext h3⟩
  · exact ⟨_, Units.ext h4⟩

lemma index_four : Lor₀.index = 4 := by
  rw [Lor₀, Subgroup.index_ker, MonoidHom.range_eq_top.mpr surj]
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  decide

/-- Part (b), the components. -/
lemma components (g : Lor) :
    connectedComponentIn L (mat g) = mat '' {h | g⁻¹ * h ∈ Lor₀} := by
  apply Subset.antisymm
  · intro B hB
    have hL := connectedComponentIn_subset L (mat g) hB
    have hg := mem_connectedComponentIn (mat_mem g)
    have con : IsPreconnected (connectedComponentIn L (mat g)) := isPreconnected_connectedComponentIn
    refine ⟨lift B hL, coset.mpr ⟨?_, ?_⟩, mat_lift B hL⟩
    · refine sign_const con (f := det) (by fun_prop) (fun A hA => ?_) hg hB
      rcases det_sq (connectedComponentIn_subset L _ hA) with h | h <;> rw [h] <;> norm_num
    · exact sign_const con (f := fun A => A 0 0) (by fun_prop)
        (fun A hA => corner_ne (connectedComponentIn_subset L _ hA)) hg hB
  · have e : mat '' {h | g⁻¹ * h ∈ Lor₀} = (fun A => mat g * A) '' L₀ := by
      ext B; constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨mat (g⁻¹ * h), mem_Lor₀.mp hh, by
          change mat g * mat (g⁻¹ * h) = _; rw [← mat_mul, mul_inv_cancel_left]⟩
      · rintro ⟨A, hA, rfl⟩
        refine ⟨g * lift A hA.1, ?_, rfl⟩
        rw [mem_ofPred_eq, inv_mul_cancel_left]; exact mem_Lor₀.mpr hA
    rw [e]
    refine IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_
    · exact (pathConnected.image (by fun_prop)).isConnected.isPreconnected
    · exact ⟨1, ⟨one_mem, det_one, by simp⟩, Matrix.mul_one _⟩
    · rintro _ ⟨A, hA, rfl⟩; exact mul_mem (mat_mem g) hA.1

/-- The homomorphism `S ↦ Λ_S`. -/
def cover : SL(2, ℂ) →* Lor where
  toFun S := lift (Λ (S : Matrix (Fin 2) (Fin 2) ℂ)) (Λ_L S.det_coe)
  map_one' := mat_inj (by rw [mat_lift]; exact Λ_one)
  map_mul' S T := mat_inj (by rw [mat_mul]; simp only [mat_lift]; exact Λ_mul _ _)

/-- geo.spacetime.lorentz.proof. Parts (a), (b) and (c). -/
theorem certificate :
    ((∀ g : GL (Fin 4) ℝ, g ∈ Lor ↔ (g : M) ∈ L) ∧ (∀ A ∈ L, ∃ g : Lor, mat g = A) ∧
      (∀ g : Lor, g ∈ Lor₀ ↔ (mat g).det = 1 ∧ 0 < mat g 0 0)) ∧
    ((∀ A ∈ L, (A.det = 1 ∨ A.det = -1) ∧ 1 ≤ |A 0 0|) ∧ Lor₀.Normal ∧ Lor₀.index = 4 ∧
      (∀ g h : Lor, g⁻¹ * h ∈ Lor₀ ↔
        SignType.sign (mat g).det = SignType.sign (mat h).det ∧
        SignType.sign (mat g 0 0) = SignType.sign (mat h 0 0)) ∧
      (∀ p q : SignType, p ≠ 0 → q ≠ 0 →
        ∃ g : Lor, SignType.sign (mat g).det = p ∧ SignType.sign (mat g 0 0) = q)) ∧
    (IsPathConnected L₀ ∧
      ∀ g : Lor, connectedComponentIn L (mat g) = mat '' {h | g⁻¹ * h ∈ Lor₀}) ∧
    ((∀ S : SL(2, ℂ), ∃! A : M, ∀ v, H (A *ᵥ v) =
        (S : Matrix (Fin 2) (Fin 2) ℂ) * H v * (S : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ∧
      ∃ φ : SL(2, ℂ) →* Lor,
        (∀ S v, H (mat (φ S) *ᵥ v) =
          (S : Matrix (Fin 2) (Fin 2) ℂ) * H v * (S : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ∧
        φ.range = Lor₀ ∧ ∀ S, S ∈ φ.ker ↔ S = 1 ∨ S = -1) := by
  refine ⟨⟨fun _ => Iff.rfl, fun A hA => ⟨lift A hA, rfl⟩, fun g => ?_⟩, ⟨fun A hA => ⟨det_sq hA, ?_⟩,
    MonoidHom.normal_ker _, index_four, fun g h => coset, fun p q hp hq => ?_⟩,
    ⟨pathConnected, components⟩, fun S => ⟨_, Λ_spec _, fun A hA => Λ_unique hA⟩,
    cover, fun S v => Λ_spec _ v, ?_, fun S => ?_⟩
  · rw [mem_Lor₀]; exact ⟨fun h => h.2, fun h => ⟨mat_mem g, h⟩⟩
  · rw [← one_le_sq_iff_one_le_abs]
    linarith [column hA, sq_nonneg (A 1 0), sq_nonneg (A 2 0), sq_nonneg (A 3 0)]
  · obtain ⟨h1, h2, h3, h4⟩ := four
    have cp : p = 1 ∨ p = -1 := by clear * - hp; revert p; decide
    have cq : q = 1 ∨ q = -1 := by clear * - hq; revert q; decide
    rcases cp with rfl | rfl <;> rcases cq with rfl | rfl
    · exact ⟨_, Prod.mk.inj h1⟩
    · exact ⟨_, Prod.mk.inj h2⟩
    · exact ⟨_, Prod.mk.inj h3⟩
    · exact ⟨_, Prod.mk.inj h4⟩
  · ext g
    rw [mem_Lor₀]
    constructor
    · rintro ⟨S, rfl⟩; exact Λ_mem S
    · intro h
      obtain ⟨S, hS⟩ := onto h
      exact ⟨S, mat_inj hS⟩
  · rw [MonoidHom.mem_ker]
    constructor
    · intro h; exact kernel S (congrArg mat h)
    · rintro (rfl | rfl)
      · exact map_one _
      · apply mat_inj
        change Λ (-1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
        symm; apply Λ_unique; intro v; simp

end Arche.Lessons.Spacetime.Lorentz
