import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
How far eigenvalues can move (`lin.numeric.bauer-fike`). The norm of a matrix is the operator norm
for the Euclidean norm, and `len x` is the Euclidean length of the column `x`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.BauerFike

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The Euclidean length of a column. -/
noncomputable def len (x : Fin n → ℂ) : ℝ := ‖WithLp.toLp 2 x‖

lemma len_mulVec (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    len (M *ᵥ x) ≤ ‖M‖ * len x := l2_opNorm_mulVec M x

lemma len_pos {x : Fin n → ℂ} (h : x ≠ 0) : 0 < len x := by
  rw [len, norm_pos_iff]
  exact fun e => h (by simpa using congrArg WithLp.ofLp e)

/-- Step 1: if each entry is multiplied by a number of absolute value at least `δ`, the length
is multiplied by at least `δ`. -/
lemma len_diagonal {δ : ℝ} (hδ : 0 ≤ δ) {f : Fin n → ℂ} (h : ∀ i, δ ≤ ‖f i‖) (z : Fin n → ℂ) :
    δ * len z ≤ len (fun i => f i * z i) := by
  rw [len, len, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  nth_rewrite 1 [← Real.sqrt_sq hδ]
  rw [← Real.sqrt_mul (sq_nonneg δ), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  simpa using mul_le_mul_of_nonneg_right (h i) (norm_nonneg (z i))

/-- The diagonal entries are eigenvalues of `X Λ X⁻¹`, with the columns of `X` as eigenvectors. -/
lemma column {A X : Matrix (Fin n) (Fin n) ℂ} {l : Fin n → ℂ} (hX : IsUnit X.det)
    (hA : A = X * diagonal l * X⁻¹) (i : Fin n) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = l i • v := by
  refine ⟨X *ᵥ Pi.single i 1, fun e => ?_, ?_⟩
  · have h := congrArg (fun w => X⁻¹ *ᵥ w) e
    simp only [mulVec_mulVec, nonsing_inv_mul X hX, one_mulVec, mulVec_zero] at h
    simpa using congrFun h i
  · rw [hA, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul X hX, Matrix.mul_one,
      ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul]
    congr 1
    ext j
    simp [Pi.single_apply]

/-- Step 1, part (b), with the index of the nearest eigenvalue. -/
lemma vectors (hn : 1 ≤ n) {A X : Matrix (Fin n) (Fin n) ℂ} {l : Fin n → ℂ}
    (hX : IsUnit X.det) (hA : A = X * diagonal l * X⁻¹) {y : Fin n → ℂ} (hy : y ≠ 0) {μ : ℂ}
    {ε : ℝ} (small : len (A *ᵥ y - μ • y) ≤ ε * len y) :
    ∃ i, ‖μ - l i‖ ≤ ‖X‖ * ‖X⁻¹‖ * ε := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- the smallest distance `δ`
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => ‖l i - μ‖
  set δ := ‖l i - μ‖
  let z := X⁻¹ *ᵥ y
  have hz : y = X *ᵥ z := by simp [z, mulVec_mulVec, mul_nonsing_inv X hX]
  have z0 : z ≠ 0 := fun e => hy (by rw [hz, e, mulVec_zero])
  have coord : X⁻¹ *ᵥ (A *ᵥ y - μ • y) = fun i => (l i - μ) * z i := by
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec, hA, Matrix.mul_assoc X,
      ← Matrix.mul_assoc X⁻¹ X, nonsing_inv_mul X hX, Matrix.one_mul, ← mulVec_mulVec]
    ext j
    rw [Pi.sub_apply, mulVec_diagonal, sub_mul]
    rfl
  have ε0 : 0 ≤ ε :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans small) (len_pos hy)
  have chain : δ * len z ≤ ‖X‖ * ‖X⁻¹‖ * ε * len z :=
    calc δ * len z ≤ len (fun i => (l i - μ) * z i) := len_diagonal (norm_nonneg _) hi z
      _ = len (X⁻¹ *ᵥ (A *ᵥ y - μ • y)) := by rw [coord]
      _ ≤ ‖X⁻¹‖ * (ε * len y) :=
        (len_mulVec _ _).trans (mul_le_mul_of_nonneg_left small (norm_nonneg _))
      _ ≤ ‖X⁻¹‖ * (ε * (‖X‖ * len z)) := by
        have := len_mulVec X z
        rw [← hz] at this
        gcongr
      _ = _ := by ring
  refine ⟨i, ?_⟩
  rw [norm_sub_rev]
  exact le_of_mul_le_mul_right chain (len_pos z0)

/-- Step 3: orthonormal columns give the norms `1`. -/
lemma unitary (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ * X = 1) :
    IsUnit X.det ∧ ‖X‖ = 1 ∧ ‖X⁻¹‖ = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have keep (z : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (hM : Mᴴ * M = 1) :
      len (M *ᵥ z) = len z := by
    have h : star (M *ᵥ z) ⬝ᵥ (M *ᵥ z) = star z ⬝ᵥ z := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec]
    have sq (w : Fin n → ℂ) : ((len w ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
      rw [len, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Complex.conj_mul']
    have : len (M *ᵥ z) ^ 2 = len z ^ 2 := by
      exact_mod_cast (sq _).trans (h.trans (sq _).symm)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  -- a map that keeps all lengths has the norm `1`
  have one (M : Matrix (Fin n) (Fin n) ℂ) (hM : Mᴴ * M = 1) : ‖M‖ = 1 := by
    apply le_antisymm
    · rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul]
      exact (keep z.ofLp M hM).le
    · have e : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) ≠ 0 := by simp
      have h := len_mulVec M (Pi.single ⟨0, hn⟩ 1)
      rw [keep _ M hM] at h
      exact le_of_mul_le_mul_right (by rwa [one_mul]) (len_pos e)
  have inv : X⁻¹ = Xᴴ := inv_eq_left_inv hX
  refine ⟨isUnit_det_of_left_inverse hX, one X hX, ?_⟩
  rw [inv]
  exact one _ (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hX)

/-- The bounds of `lin.numeric.bauer-fike` for the matrix `A` with the number `κ`: parts (a), (b). -/
def Bounds (A : Matrix (Fin n) (Fin n) ℂ) (κ : ℝ) : Prop :=
  (∀ (E : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ), (∃ y, y ≠ 0 ∧ (A + E) *ᵥ y = μ • y) →
    ∃ l : ℂ, (∃ v, v ≠ 0 ∧ A *ᵥ v = l • v) ∧ ‖μ - l‖ ≤ κ * ‖E‖) ∧
  ∀ (y : Fin n → ℂ) (μ : ℂ) (ε : ℝ), y ≠ 0 → len (A *ᵥ y - μ • y) ≤ ε * len y →
    ∃ l : ℂ, (∃ v, v ≠ 0 ∧ A *ᵥ v = l • v) ∧ ‖μ - l‖ ≤ κ * ε

/-- Parts (a) and (b) for `A = X Λ X⁻¹`. -/
theorem general (hn : 1 ≤ n) {A X : Matrix (Fin n) (Fin n) ℂ} {l : Fin n → ℂ}
    (hX : IsUnit X.det) (hA : A = X * diagonal l * X⁻¹) : Bounds A (‖X‖ * ‖X⁻¹‖) := by
  have b : ∀ (y : Fin n → ℂ) (μ : ℂ) (ε : ℝ), y ≠ 0 → len (A *ᵥ y - μ • y) ≤ ε * len y →
      ∃ l : ℂ, (∃ v, v ≠ 0 ∧ A *ᵥ v = l • v) ∧ ‖μ - l‖ ≤ ‖X‖ * ‖X⁻¹‖ * ε := by
    intro y μ ε hy h
    obtain ⟨i, hi⟩ := vectors hn hX hA hy h
    exact ⟨l i, column hX hA i, hi⟩
  refine ⟨?_, b⟩
  -- Step 2: `A y - μ y = - E y`
  rintro E μ ⟨y, hy, e⟩
  refine b y μ ‖E‖ hy ?_
  have : A *ᵥ y - μ • y = -(E *ᵥ y) := by
    rw [← e, add_mulVec]; abel
  rw [this, len, WithLp.toLp_neg, norm_neg]
  exact len_mulVec E y

/-- An orthonormal basis of eigenvectors: one can take `κ = 1`. -/
theorem orthonormal (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} {l : Fin n → ℂ}
    (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (he : ∀ i, A *ᵥ (e i).ofLp = l i • (e i).ofLp) : Bounds A 1 := by
  let X : Matrix (Fin n) (Fin n) ℂ := of fun i j => (e j).ofLp i
  have hX : Xᴴ * X = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp e.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun k _ => rfl
  obtain ⟨u, n1, n2⟩ := unitary hn hX
  have hA : A = X * diagonal l * X⁻¹ := by
    have : A * X = X * diagonal l := by
      ext i j
      have h := congrFun (he j) i
      rw [mul_diagonal]
      rw [mul_comm]
      exact h
    rw [← this, Matrix.mul_assoc, mul_nonsing_inv X u, Matrix.mul_one]
  have h := general hn u hA
  rwa [n1, n2, mul_one] at h

/-- `lin.numeric.bauer-fike.proof`. Parts (a) and (b) for `A = X Λ X⁻¹` with `κ = ‖X‖ ‖X⁻¹‖`; the
number `κ` is `1` if the columns of `X` are orthonormal; the bounds with `κ = 1` for a matrix with
an orthonormal basis of eigenvectors, and for a real symmetric matrix. -/
theorem bauerFike (hn : 1 ≤ n) :
    (∀ (A X : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℂ), IsUnit X.det →
      A = X * diagonal l * X⁻¹ → Bounds A (‖X‖ * ‖X⁻¹‖)) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ * X = 1 → ‖X‖ * ‖X⁻¹‖ = 1) ∧
    (∀ (A : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℂ)
      (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))),
      (∀ i, A *ᵥ (e i).ofLp = l i • (e i).ofLp) → Bounds A 1) ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → Bounds (A.map Complex.ofReal) 1 := by
  refine ⟨fun A X l hX hA => general hn hX hA, fun X hX => ?_, fun A l e he => orthonormal hn e he,
    fun A hA => ?_⟩
  · obtain ⟨-, n1, n2⟩ := unitary hn hX
    rw [n1, n2, one_mul]
  · have h : (A.map Complex.ofReal).IsHermitian := by
      ext i j
      simpa using hA.apply i j
    exact orthonormal hn (l := fun i => (h.eigenvalues i : ℂ)) h.eigenvectorBasis fun i => by
      rw [h.mulVec_eigenvectorBasis i]
      ext j
      simp

end Arche.Lessons.Next.C4Numeric.BauerFike
