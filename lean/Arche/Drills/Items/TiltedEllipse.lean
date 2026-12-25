import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TiltedEllipse

/-!
Certificates for the drills of
`library/drills/dev.lin.spectral.symmetric.tilted-ellipse.yaml`.

`M *ᵥ v` is the matrix `M` times the column `v`, `v ⬝ᵥ w` the sum of the products of the coordinates,
`Mᵀ` the transpose and `Mᴴ` the conjugate transpose.
-/

open Matrix Polynomial
open scoped ComplexOrder

universe u

/-- `v` is an eigenvector of `M` with the eigenvalue `μ`: it is not `0`, and `Mv = μv`. -/
def IsEigenvector {K n : Type*} [Field K] [Fintype n] (M : Matrix n n K) (μ : K) (v : n → K) :
    Prop :=
  v ≠ 0 ∧ M *ᵥ v = μ • v

/-- `μ` is an eigenvalue of `M`: there is an eigenvector for it. -/
def IsEigenvalue {K n : Type*} [Field K] [Fintype n] (M : Matrix n n K) (μ : K) : Prop :=
  ∃ v, IsEigenvector M μ v

/-- The eigenvalues of a matrix of size two are the roots of its characteristic polynomial. -/
theorem isEigenvalue_two {K : Type*} [Field K] (a b c d μ : K) :
    IsEigenvalue !![a, b; c, d] μ ↔ (a - μ) * (d - μ) - b * c = 0 := by
  have h := Matrix.exists_mulVec_eq_zero_iff (M := !![a - μ, b; c, d - μ])
  rw [Matrix.det_fin_two_of] at h
  rw [← h]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  simp only [funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- `x² = 1` exactly for `1` and `-1`. -/
theorem sq_iff {x : ℝ} : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  rw [← sub_eq_zero (a := x) (b := 1), ← sub_eq_zero (a := x) (b := -1), ← mul_eq_zero]
  constructor <;> intro h <;> linear_combination h

/-! ### Real numbers and right angles -/

/-- Eigenvectors of a real symmetric matrix of any size for different eigenvalues are
perpendicular. -/
theorem perpendicular {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : Aᵀ = A) {l m : ℝ}
    (hlm : l ≠ m) {v w : n → ℝ} (hv : IsEigenvector A l v) (hw : IsEigenvector A m w) :
    v ⬝ᵥ w = 0 := by
  have h : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA]
  rw [hv.2, hw.2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have h' : (l - m) * (v ⬝ᵥ w) = 0 := by linear_combination h
  exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hlm)

/-- Drill `dev.lin.spectral.symmetric.tilted-ellipse/second-eigenvector`. The matrix is symmetric and
has the eigenvector `(2, 1)` with the eigenvalue `4`. For real `a` and `b`, `(1, a)` is an eigenvector
with the eigenvalue `b` that is not a multiple of `(2, 1)` exactly if `a = -2` and `b = -1`. The same
holds with "`b` is not `4`" in place of "not a multiple". Without such a condition there is one more
pair, `a = 1/2` and `b = 4`, because `(1, 1/2)` is half of `(2, 1)`. An eigenvector with an eigenvalue
other than `4` is perpendicular to `(2, 1)`, for `(1, a)` this says `a = -2`, and `(1, -2)` goes to
`(-1, 2)`. -/
theorem second_eigenvector :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, 2; 2, 0]
    (Aᵀ = A ∧ IsEigenvector A 4 ![2, 1]) ∧
    (∀ a b : ℝ, (IsEigenvector A b ![1, a] ∧ ¬ ∃ t : ℝ, ![1, a] = t • ![2, 1]) ↔ a = -2 ∧ b = -1) ∧
    (∀ a b : ℝ, (IsEigenvector A b ![1, a] ∧ b ≠ 4) ↔ a = -2 ∧ b = -1) ∧
    (∀ a b : ℝ, IsEigenvector A b ![1, a] ↔ (a = -2 ∧ b = -1) ∨ (a = 1 / 2 ∧ b = 4)) ∧
    (∀ (b : ℝ) (v : Fin 2 → ℝ), IsEigenvector A b v → b ≠ 4 → ![2, 1] ⬝ᵥ v = 0) ∧
    (∀ a : ℝ, ![2, 1] ⬝ᵥ ![1, a] = 0 ↔ a = -2) ∧
    A *ᵥ ![1, -2] = ![-1, 2] := by
  intro A
  have hA : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h4 : IsEigenvector A 4 ![2, 1] := by
    refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
    ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ a b : ℝ, IsEigenvector A b ![1, a] ↔ (a = -2 ∧ b = -1) ∨ (a = 1 / 2 ∧ b = 4) := by
    intro a b
    have e : IsEigenvector A b ![1, a] ↔ 3 + 2 * a = b ∧ 2 = b * a := by
      constructor
      · rintro ⟨_, h⟩
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨h0, h1⟩
        refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
        ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, ← h1]
    rw [e]
    constructor
    · rintro ⟨h0, h1⟩
      have h : (a + 2) * (2 * a - 1) = 0 := by subst h0; linear_combination -h1
      rcases mul_eq_zero.1 h with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  have mult : ∀ a : ℝ, (∃ t : ℝ, ![1, a] = t • ![2, 1]) ↔ a = 1 / 2 := by
    intro a
    constructor
    · rintro ⟨t, h⟩
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      linarith
    · rintro rfl
      exact ⟨1 / 2, by ext i; fin_cases i <;> norm_num⟩
  refine ⟨⟨hA, h4⟩, fun a b => ?_, fun a b => ?_, key,
    fun b v hv hb => perpendicular hA (Ne.symm hb) h4 hv, fun a => ?_, ?_⟩
  · rw [key, mult]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h.1 h'
    · rintro ⟨rfl, rfl⟩; norm_num
  · rw [key]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h.2 h'
    · rintro ⟨rfl, rfl⟩; norm_num
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linarith
  · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- If a complex matrix of any size is equal to its conjugate transpose, all its eigenvalues are
real. -/
theorem eigenvalues_real {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : Mᴴ = M) {μ : ℂ}
    (h : IsEigenvalue M μ) : μ.im = 0 := by
  obtain ⟨v, hv, h⟩ := h
  have e : star (M *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (M *ᵥ v) := by
    rw [Matrix.star_mulVec, hM, Matrix.dotProduct_mulVec]
  rw [h, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
  have := mul_right_cancel₀ (mt dotProduct_star_self_eq_zero.1 hv) e
  exact Complex.conj_eq_iff_im.1 this

/-- Drill `dev.lin.spectral.symmetric.tilted-ellipse/real-eigenvalues-at-sight`. The first and the
third matrix are equal to their conjugate transpose, the other three are not. For every complex matrix
of any size that is equal to its conjugate transpose, all eigenvalues are real and so are the entries
on the diagonal. Each of the other three matrices has an eigenvalue that is not real, so they are wrong
too if one asks only for real eigenvalues. The second is symmetric; the eigenvalues of the fourth are
`i` and `-i`. -/
theorem real_eigenvalues_at_sight :
    let I := Complex.I
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := !![2, I; -I, 3]
    let M₁ : Matrix (Fin 2) (Fin 2) ℂ := !![2, I; I, 3]
    let M₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 5; 5, 1]
    let M₃ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
    let M₄ : Matrix (Fin 2) (Fin 2) ℂ := !![I, 0; 0, 1]
    (M₀ᴴ = M₀ ∧ M₁ᴴ ≠ M₁ ∧ M₂ᴴ = M₂ ∧ M₃ᴴ ≠ M₃ ∧ M₄ᴴ ≠ M₄) ∧
    (∀ (n : Type u) [Fintype n] (M : Matrix n n ℂ), Mᴴ = M →
      (∀ μ, IsEigenvalue M μ → μ.im = 0) ∧ ∀ i, (M i i).im = 0) ∧
    ((∃ μ, IsEigenvalue M₁ μ ∧ μ.im ≠ 0) ∧ (∃ μ, IsEigenvalue M₃ μ ∧ μ.im ≠ 0) ∧
      ∃ μ, IsEigenvalue M₄ μ ∧ μ.im ≠ 0) ∧
    M₁ᵀ = M₁ ∧ (∀ μ, IsEigenvalue M₃ μ ↔ μ = I ∨ μ = -I) := by
  intro I M₀ M₁ M₂ M₃ M₄
  have hI : I * I = -1 := Complex.I_mul_I
  have h3 : ∀ μ, IsEigenvalue M₃ μ ↔ μ = I ∨ μ = -I := by
    intro μ
    rw [isEigenvalue_two, ← sub_eq_zero (b := I), ← sub_eq_zero (b := -I), ← mul_eq_zero]
    constructor <;> intro h
    · linear_combination h - hI
    · linear_combination h + hI
  have ne : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, (∃ μ, IsEigenvalue M μ ∧ μ.im ≠ 0) → Mᴴ ≠ M :=
    fun ⟨_, h, h'⟩ hM => h' (eigenvalues_real hM h)
  have e1 : ∃ μ, IsEigenvalue M₁ μ ∧ μ.im ≠ 0 := by
    have hs : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    refine ⟨5 / 2 + ((√3 : ℝ) : ℂ) / 2 * I, (isEigenvalue_two _ _ _ _ _).2 ?_, ?_⟩
    · linear_combination ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) / 4 * hI - hs / 4 - hI
    · simp [I]
  have e3 : ∃ μ, IsEigenvalue M₃ μ ∧ μ.im ≠ 0 := ⟨I, (h3 I).2 (Or.inl rfl), by simp [I]⟩
  have e4 : ∃ μ, IsEigenvalue M₄ μ ∧ μ.im ≠ 0 :=
    ⟨I, (isEigenvalue_two _ _ _ _ _).2 (by ring), by simp [I]⟩
  refine ⟨⟨?_, ne e1, ?_, ne e3, ne e4⟩, fun n _ M hM => ⟨fun μ => eigenvalues_real hM, fun i => ?_⟩,
    ⟨e1, e3, e4⟩, ?_, h3⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, I]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M₂]
  · exact Complex.conj_eq_iff_im.1 (congrFun (congrFun hM i) i)
  · ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### Find the axes -/

/-- Drill `dev.lin.spectral.symmetric.tilted-ellipse/largest-on-the-circle`. On the real points with
`x² + y² = 1` the largest value of `6x² + 4xy + 3y²` is `7` and the smallest is `2`; both are reached.
The form belongs to the symmetric matrix with the rows `(6, 2)` and `(2, 3)`, whose eigenvalues are
exactly `7` and `2`, with the sum `9` and the product `14`. -/
theorem largest_on_the_circle :
    let S : Set ℝ := {t | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ 6 * x ^ 2 + 4 * x * y + 3 * y ^ 2 = t}
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![6, 2; 2, 3]
    (IsGreatest S 7 ∧ IsLeast S 2) ∧
    (∀ x y : ℝ, (A *ᵥ ![x, y]) ⬝ᵥ ![x, y] = 6 * x ^ 2 + 4 * x * y + 3 * y ^ 2) ∧
    (∀ μ, IsEigenvalue A μ ↔ μ = 7 ∨ μ = 2) ∧
    A.trace = 9 ∧ A.det = 14 := by
  intro S A
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : (√5 : ℝ) ≠ 0 := by positivity
  refine ⟨⟨⟨⟨2 / √5, 1 / √5, ?_, ?_⟩, ?_⟩, ⟨⟨1 / √5, -2 / √5, ?_, ?_⟩, ?_⟩⟩, fun x y => ?_,
    fun μ => ?_, ?_, ?_⟩
  · field_simp; rw [h5]; norm_num
  · field_simp; rw [h5]; norm_num
  · rintro t ⟨x, y, h, rfl⟩; nlinarith [sq_nonneg (x - 2 * y)]
  · field_simp; rw [h5]; norm_num
  · field_simp; rw [h5]; norm_num
  · rintro t ⟨x, y, h, rfl⟩; nlinarith [sq_nonneg (2 * x + y)]
  · simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [isEigenvalue_two, ← sub_eq_zero (b := 7), ← sub_eq_zero (b := 2), ← mul_eq_zero]
    constructor <;> intro h <;> linear_combination h
  · norm_num [A, Matrix.trace_fin_two]
  · norm_num [A, Matrix.det_fin_two]

/-- A set of points of the plane is an ellipse (circles included) if there are a centre `(x₀, y₀)`, two
perpendicular axes, in the directions `(c, s)` and `(-s, c)` of length `1`, and two half-axes
`p, q > 0`, such that the set consists of all points with `(X/p)² + (Y/q)² = 1`, where `X` and `Y` are
the coordinates along the axes, counted from the centre. -/
def IsEllipse (E : Set (ℝ × ℝ)) : Prop :=
  ∃ x₀ y₀ c s p q : ℝ, c ^ 2 + s ^ 2 = 1 ∧ 0 < p ∧ 0 < q ∧ ∀ x y, (x, y) ∈ E ↔
    ((c * (x - x₀) + s * (y - y₀)) / p) ^ 2 + ((-s * (x - x₀) + c * (y - y₀)) / q) ^ 2 = 1

/-- A set of points of the plane is a hyperbola if it is given in the same way as an ellipse, with
`(X/p)² - (Y/q)² = 1`. -/
def IsHyperbola (E : Set (ℝ × ℝ)) : Prop :=
  ∃ x₀ y₀ c s p q : ℝ, c ^ 2 + s ^ 2 = 1 ∧ 0 < p ∧ 0 < q ∧ ∀ x y, (x, y) ∈ E ↔
    ((c * (x - x₀) + s * (y - y₀)) / p) ^ 2 - ((-s * (x - x₀) + c * (y - y₀)) / q) ^ 2 = 1

/-- The real points with `ax² + 2bxy + dy² = 1`. -/
def curve (a b d : ℝ) : Set (ℝ × ℝ) :=
  {P | a * P.1 ^ 2 + 2 * b * P.1 * P.2 + d * P.2 ^ 2 = 1}

/-- An ellipse has a point. -/
theorem IsEllipse.nonempty {E : Set (ℝ × ℝ)} (h : IsEllipse E) : E.Nonempty := by
  obtain ⟨x₀, y₀, c, s, p, q, hcs, hp, hq, h⟩ := h
  refine ⟨(x₀ + c * p, y₀ + s * p), (h _ _).2 ?_⟩
  have e1 : (c * (x₀ + c * p - x₀) + s * (y₀ + s * p - y₀)) / p = 1 := by
    rw [div_eq_one_iff_eq hp.ne']; linear_combination p * hcs
  have e2 : -s * (x₀ + c * p - x₀) + c * (y₀ + s * p - y₀) = 0 := by ring
  rw [e1, e2]; simp

/-- An ellipse is bounded. -/
theorem IsEllipse.bounded {E : Set (ℝ × ℝ)} (h : IsEllipse E) :
    ∃ R : ℝ, ∀ x y, (x, y) ∈ E → x ^ 2 + y ^ 2 ≤ R := by
  obtain ⟨x₀, y₀, c, s, p, q, hcs, hp, hq, h⟩ := h
  refine ⟨2 * (p ^ 2 + q ^ 2) + 2 * (x₀ ^ 2 + y₀ ^ 2), fun x y hxy => ?_⟩
  have h1 := (h x y).1 hxy
  set X := c * (x - x₀) + s * (y - y₀) with hX
  set Y := -s * (x - x₀) + c * (y - y₀) with hY
  have hXp : X ^ 2 ≤ p ^ 2 := by
    have : (X / p) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Y / q)]
    rwa [div_pow, div_le_one (by positivity)] at this
  have hYq : Y ^ 2 ≤ q ^ 2 := by
    have : (Y / q) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (X / p)]
    rwa [div_pow, div_le_one (by positivity)] at this
  have e : (x - x₀) ^ 2 + (y - y₀) ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [hX, hY]; linear_combination -((x - x₀) ^ 2 + (y - y₀) ^ 2) * hcs
  nlinarith [sq_nonneg (x - 2 * x₀), sq_nonneg (y - 2 * y₀)]

/-- Every symmetric matrix of size two can be turned to its axes: there are perpendicular directions
`(c, s)` and `(-s, c)` in which the form is `lX² + mY²`, and `l`, `m` are the eigenvalues. -/
theorem axes (a b d : ℝ) : ∃ c s l m : ℝ, c ^ 2 + s ^ 2 = 1 ∧
    (∀ x y, a * x ^ 2 + 2 * b * x * y + d * y ^ 2 =
      l * (c * x + s * y) ^ 2 + m * (-s * x + c * y) ^ 2) ∧
    ∀ μ, IsEigenvalue !![a, b; b, d] μ ↔ μ = l ∨ μ = m := by
  obtain ⟨c, s, l, m, hcs, ha, hb, hd⟩ : ∃ c s l m : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      a = l * c ^ 2 + m * s ^ 2 ∧ b = (l - m) * (c * s) ∧ d = l * s ^ 2 + m * c ^ 2 := by
    by_cases hb : b = 0
    · exact ⟨1, 0, a, d, by simp [hb]⟩
    · set r := √((a - d) ^ 2 + 4 * b ^ 2) with hr
      have hr2 : r ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
      set t := (d - a + r) / 2 with ht
      have hk : t * (t + a - d) = b ^ 2 := by rw [ht]; linear_combination hr2 / 4
      have hN : 0 < b ^ 2 + t ^ 2 := by positivity
      have hn : √(b ^ 2 + t ^ 2) ^ 2 = b ^ 2 + t ^ 2 := Real.sq_sqrt hN.le
      have hc : (b / √(b ^ 2 + t ^ 2)) ^ 2 = b ^ 2 / (b ^ 2 + t ^ 2) := by rw [div_pow, hn]
      have hs : (t / √(b ^ 2 + t ^ 2)) ^ 2 = t ^ 2 / (b ^ 2 + t ^ 2) := by rw [div_pow, hn]
      have hm : b / √(b ^ 2 + t ^ 2) * (t / √(b ^ 2 + t ^ 2)) = b * t / (b ^ 2 + t ^ 2) := by
        rw [div_mul_div_comm, ← sq, hn]
      refine ⟨b / √(b ^ 2 + t ^ 2), t / √(b ^ 2 + t ^ 2), a + t, d - t, ?_, ?_, ?_, ?_⟩
      · rw [hc, hs, ← add_div, div_self hN.ne']
      · rw [hc, hs]; field_simp; linear_combination t * hk
      · rw [hm]; field_simp; linear_combination -hk
      · rw [hc, hs]; field_simp; linear_combination -t * hk
  refine ⟨c, s, l, m, hcs, fun x y => by rw [ha, hb, hd]; ring, fun μ => ?_⟩
  have e : (a - μ) * (d - μ) - b * b = (μ - l) * (μ - m) := by
    rw [ha, hb, hd]
    linear_combination (l * m * (c ^ 2 + s ^ 2 + 1) - μ * (l + m)) * hcs
  rw [isEigenvalue_two, e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- If one of the two numbers in `lX² + mY² = 1` is not positive, the points do not form an ellipse:
there is none, or they go arbitrarily far away. -/
theorem not_isEllipse {l m c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hl : l ≤ 0) {E : Set (ℝ × ℝ)}
    (hE : ∀ x y, (x, y) ∈ E ↔ l * (c * x + s * y) ^ 2 + m * (-s * x + c * y) ^ 2 = 1) :
    ¬ IsEllipse E := by
  intro h
  have hm : 0 < m := by
    obtain ⟨⟨x, y⟩, hP⟩ := h.nonempty
    by_contra hm
    have h1 := (hE x y).1 hP
    nlinarith [mul_nonneg (neg_nonneg.2 hl) (sq_nonneg (c * x + s * y)),
      mul_nonneg (neg_nonneg.2 (not_lt.1 hm)) (sq_nonneg (-s * x + c * y))]
  obtain ⟨R, hR⟩ := h.bounded
  set X := R + 1 with hX
  have hpos : 0 ≤ (1 - l * X ^ 2) / m :=
    div_nonneg (by nlinarith [mul_nonneg (neg_nonneg.2 hl) (sq_nonneg X)]) hm.le
  set Y := √((1 - l * X ^ 2) / m) with hY
  have hY2 : m * Y ^ 2 = 1 - l * X ^ 2 := by rw [hY, Real.sq_sqrt hpos]; field_simp
  have e1 : c * (c * X - s * Y) + s * (s * X + c * Y) = X := by linear_combination X * hcs
  have e2 : -s * (c * X - s * Y) + c * (s * X + c * Y) = Y := by linear_combination Y * hcs
  have := hR (c * X - s * Y) (s * X + c * Y) ((hE _ _).2 (by rw [e1, e2, hY2]; ring))
  have e3 : (c * X - s * Y) ^ 2 + (s * X + c * Y) ^ 2 = X ^ 2 + Y ^ 2 := by
    linear_combination (X ^ 2 + Y ^ 2) * hcs
  nlinarith [sq_nonneg Y, sq_nonneg (R + 1 / 2)]

/-- The points with `ax² + 2bxy + dy² = 1` form an ellipse exactly if both eigenvalues of the matrix
with the rows `(a, b)` and `(b, d)` are positive. -/
theorem isEllipse_curve_iff (a b d : ℝ) :
    IsEllipse (curve a b d) ↔ ∀ μ, IsEigenvalue !![a, b; b, d] μ → 0 < μ := by
  obtain ⟨c, s, l, m, hcs, hf, he⟩ := axes a b d
  have hE : ∀ x y, (x, y) ∈ curve a b d ↔
      l * (c * x + s * y) ^ 2 + m * (-s * x + c * y) ^ 2 = 1 := fun x y => by
    rw [← hf]; rfl
  constructor
  · intro h μ hμ
    by_contra h0
    rcases (he μ).1 hμ with rfl | rfl
    · exact not_isEllipse hcs (not_lt.1 h0) hE h
    · refine not_isEllipse (l := μ) (m := l) (c := -s) (s := c) (by linear_combination hcs)
        (not_lt.1 h0) (fun x y => ?_) h
      rw [hE]
      constructor <;> intro h <;> linear_combination h
  · intro h
    have hl := h l ((he l).2 (Or.inl rfl))
    have hm := h m ((he m).2 (Or.inr rfl))
    refine ⟨0, 0, c, s, 1 / √l, 1 / √m, hcs, by positivity, by positivity, fun x y => ?_⟩
    rw [hE, div_pow, div_pow, div_pow, div_pow, Real.sq_sqrt hl.le, Real.sq_sqrt hm.le]
    simp only [sub_zero, one_pow, div_div_eq_mul_div, div_one]
    rw [mul_comm l, mul_comm m]

/-- Drill `dev.lin.spectral.symmetric.tilted-ellipse/which-are-ellipses`. The first and the fourth
equation give an ellipse, the other three do not. For every equation `ax² + 2bxy + dy² = 1` the points
form an ellipse exactly if both eigenvalues of the matrix are positive. The eigenvalues are `3, 1`;
`3, -1`; `2, 0`; `6, 1`; `-1/2, -3/2`. The second curve is a hyperbola. The third consists of the two
parallel lines `x + y = 1` and `x + y = -1`. The last has no point. -/
theorem which_are_ellipses :
    (IsEllipse {P | 2 * P.1 ^ 2 + 2 * P.1 * P.2 + 2 * P.2 ^ 2 = 1} ∧
      ¬ IsEllipse {P | P.1 ^ 2 + 4 * P.1 * P.2 + P.2 ^ 2 = 1} ∧
      ¬ IsEllipse {P | P.1 ^ 2 + 2 * P.1 * P.2 + P.2 ^ 2 = 1} ∧
      IsEllipse {P | 5 * P.1 ^ 2 - 4 * P.1 * P.2 + 2 * P.2 ^ 2 = 1} ∧
      ¬ IsEllipse {P | -P.1 ^ 2 + P.1 * P.2 - P.2 ^ 2 = 1}) ∧
    (∀ a b d : ℝ, IsEllipse {P | a * P.1 ^ 2 + 2 * b * P.1 * P.2 + d * P.2 ^ 2 = 1} ↔
      ∀ μ, IsEigenvalue !![a, b; b, d] μ → 0 < μ) ∧
    ((∀ μ : ℝ, IsEigenvalue !![2, 1; 1, 2] μ ↔ μ = 3 ∨ μ = 1) ∧
      (∀ μ : ℝ, IsEigenvalue !![1, 2; 2, 1] μ ↔ μ = 3 ∨ μ = -1) ∧
      (∀ μ : ℝ, IsEigenvalue !![1, 1; 1, 1] μ ↔ μ = 2 ∨ μ = 0) ∧
      (∀ μ : ℝ, IsEigenvalue !![5, -2; -2, 2] μ ↔ μ = 6 ∨ μ = 1) ∧
      (∀ μ : ℝ, IsEigenvalue !![-1, 1 / 2; 1 / 2, -1] μ ↔ μ = -1 / 2 ∨ μ = -3 / 2)) ∧
    IsHyperbola {P | P.1 ^ 2 + 4 * P.1 * P.2 + P.2 ^ 2 = 1} ∧
    ({P : ℝ × ℝ | P.1 ^ 2 + 2 * P.1 * P.2 + P.2 ^ 2 = 1} =
      {P | P.1 + P.2 = 1} ∪ {P | P.1 + P.2 = -1}) ∧
    {P : ℝ × ℝ | -P.1 ^ 2 + P.1 * P.2 - P.2 ^ 2 = 1} = ∅ := by
  have eig : ∀ {a b d l m : ℝ}, l + m = a + d → l * m = a * d - b * b →
      ∀ μ : ℝ, IsEigenvalue !![a, b; b, d] μ ↔ μ = l ∨ μ = m := by
    intro a b d l m h1 h2 μ
    rw [isEigenvalue_two, ← sub_eq_zero (b := l), ← sub_eq_zero (b := m), ← mul_eq_zero]
    constructor <;> intro h
    · linear_combination h - μ * h1 + h2
    · linear_combination h + μ * h1 - h2
  have e0 := eig (a := 2) (b := 1) (d := 2) (l := 3) (m := 1) (by norm_num) (by norm_num)
  have e1 := eig (a := 1) (b := 2) (d := 1) (l := 3) (m := -1) (by norm_num) (by norm_num)
  have e2 := eig (a := 1) (b := 1) (d := 1) (l := 2) (m := 0) (by norm_num) (by norm_num)
  have e3 := eig (a := 5) (b := -2) (d := 2) (l := 6) (m := 1) (by norm_num) (by norm_num)
  have e4 := eig (a := -1) (b := 1 / 2) (d := -1) (l := -1 / 2) (m := -3 / 2) (by norm_num)
    (by norm_num)
  have cv : ∀ (a b d : ℝ) (f : ℝ × ℝ → ℝ),
      (∀ P, f P = a * P.1 ^ 2 + 2 * b * P.1 * P.2 + d * P.2 ^ 2) →
      (IsEllipse {P | f P = 1} ↔ ∀ μ, IsEigenvalue !![a, b; b, d] μ → 0 < μ) := by
    intro a b d f hf
    simp only [hf]
    exact isEllipse_curve_iff a b d
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, isEllipse_curve_iff, ⟨e0, e1, e2, e3, e4⟩, ?_, ?_, ?_⟩
  · rw [cv 2 1 2 _ (fun P => by ring)]
    intro μ h; rcases (e0 μ).1 h with rfl | rfl <;> norm_num
  · rw [cv 1 2 1 _ (fun P => by ring)]
    intro h; linarith [h (-1) ((e1 _).2 (Or.inr rfl))]
  · rw [cv 1 1 1 _ (fun P => by ring)]
    exact fun h => lt_irrefl _ (h 0 ((e2 _).2 (Or.inr rfl)))
  · rw [cv 5 (-2) 2 _ (fun P => by ring)]
    intro μ h; rcases (e3 μ).1 h with rfl | rfl <;> norm_num
  · rw [cv (-1) (1 / 2) (-1) _ (fun P => by ring)]
    intro h; linarith [h (-1 / 2) ((e4 _).2 (Or.inl rfl))]
  · have h2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨0, 0, 1 / √2, 1 / √2, 1 / √3, 1, by rw [h2]; norm_num, by positivity, one_pos,
      fun x y => ?_⟩
    have e : ((1 / √2 * (x - 0) + 1 / √2 * (y - 0)) / (1 / √3)) ^ 2 -
        ((-(1 / √2) * (x - 0) + 1 / √2 * (y - 0)) / 1) ^ 2 = x ^ 2 + 4 * x * y + y ^ 2 := by
      rw [div_div_eq_mul_div, div_one, div_one, mul_pow, h3]
      linear_combination (3 * (x + y) ^ 2 - (y - x) ^ 2) * h2
    rw [e]; rfl
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    rw [← sq_iff]
    ring_nf
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

/-! ### Calculate with the eigenvalues -/

/-- Drill `dev.lin.spectral.symmetric.tilted-ellipse/fifth-power`. `A⁵` is the matrix with the rows
`(a, b)` and `(b, a)` exactly for `a = 528` and `b = 496`. `(1, 1)` is an eigenvector with the
eigenvalue `4` and `(1, -1)` one with the eigenvalue `2`; `A⁵` multiplies them by `1024` and `32`. For
every `k` the power `Aᵏ` is `4ᵏ` times the projection onto the line of `(1, 1)` plus `2ᵏ` times the
projection onto the line of `(1, -1)`: every vector is the sum of its parts on these two perpendicular
lines, and the two matrices give the parts. -/
theorem fifth_power :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 3]
    (∀ a b : ℝ, A ^ 5 = !![a, b; b, a] ↔ a = 528 ∧ b = 496) ∧
    (IsEigenvector A 4 ![1, 1] ∧ IsEigenvector A 2 ![1, -1]) ∧
    ((4 : ℝ) ^ 5 = 1024 ∧ (2 : ℝ) ^ 5 = 32) ∧
    (IsEigenvector (A ^ 5) 1024 ![1, 1] ∧ IsEigenvector (A ^ 5) 32 ![1, -1]) ∧
    (∀ a b : ℝ, a + b = 1024 ∧ a - b = 32 ↔ a = 528 ∧ b = 496) ∧
    (∀ k : ℕ, A ^ k = (4 : ℝ) ^ k • !![1 / 2, 1 / 2; 1 / 2, 1 / 2] +
      (2 : ℝ) ^ k • !![1 / 2, -1 / 2; -1 / 2, 1 / 2]) ∧
    (∀ x y : ℝ, !![1 / 2, 1 / 2; 1 / 2, 1 / 2] *ᵥ ![x, y] = ((x + y) / 2) • ![1, 1] ∧
      !![1 / 2, -1 / 2; -1 / 2, 1 / 2] *ᵥ ![x, y] = ((x - y) / 2) • ![1, -1]) ∧
    ∀ x y : ℝ, ![x, y] = ((x + y) / 2) • ![1, 1] + ((x - y) / 2) • ![1, -1] := by
  intro A
  have hk : ∀ k : ℕ, A ^ k = (4 : ℝ) ^ k • !![1 / 2, 1 / 2; 1 / 2, 1 / 2] +
      (2 : ℝ) ^ k • !![1 / 2, -1 / 2; -1 / 2, 1 / 2] := by
    intro k
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> norm_num
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h5 : A ^ 5 = !![528, 496; 496, 528] := by
    rw [hk]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have n1 : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  have n2 : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  refine ⟨fun a b => ?_, ⟨⟨n1, ?_⟩, ⟨n2, ?_⟩⟩, by norm_num, ⟨⟨n1, ?_⟩, ⟨n2, ?_⟩⟩, fun a b => ?_, hk,
    fun x y => ⟨?_, ?_⟩, fun x y => ?_⟩
  · rw [h5]
    constructor
    · intro h
      exact ⟨(congrFun (congrFun h 0) 0).symm, (congrFun (congrFun h 0) 1).symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [h5]; ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [h5]; ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · constructor
    · rintro ⟨h, h'⟩; constructor <;> linarith
    · rintro ⟨rfl, rfl⟩; norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp <;> ring

/-- On an eigenvector with the eigenvalue `μ` the matrix `p(A)` multiplies by `p(μ)`. -/
theorem aeval_mulVec {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {μ : ℝ} {v : n → ℝ}
    (h : A *ᵥ v = μ • v) (p : ℝ[X]) : aeval A p *ᵥ v = p.eval μ • v := by
  have hk : ∀ k : ℕ, A ^ k *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hk, smul_smul]

/-- A real symmetric matrix of any size has an orthonormal basis of eigenvectors. -/
theorem exists_basis {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : Aᵀ = A) :
    ∃ (e : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (l : n → ℝ),
      ∀ j, IsEigenvector A (l j) (e j).ofLp := by
  have h : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  exact ⟨h.eigenvectorBasis, h.eigenvalues, fun j =>
    ⟨fun h0 => h.eigenvectorBasis.orthonormal.ne_zero j ((WithLp.ofLp_eq_zero 2).1 h0),
      h.mulVec_eigenvectorBasis j⟩⟩

/-- An equation `p(A) = 0` for a real symmetric matrix holds exactly if `p(μ) = 0` for each of its
eigenvalues `μ`. -/
theorem aeval_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : Aᵀ = A)
    (p : ℝ[X]) : aeval A p = 0 ↔ ∀ μ, IsEigenvalue A μ → p.eval μ = 0 := by
  constructor
  · rintro h μ ⟨v, hv, hμ⟩
    have := aeval_mulVec hμ p
    rw [h, Matrix.zero_mulVec] at this
    exact (smul_eq_zero.1 this.symm).resolve_right hv
  · intro h
    obtain ⟨e, l, he⟩ := exists_basis hA
    have h0 : Matrix.toLpLin 2 2 (aeval A p) = 0 := by
      refine e.toBasis.ext fun j => ?_
      rw [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply, Matrix.toLpLin_apply,
        aeval_mulVec (he j).2, h _ ⟨_, he j⟩, zero_smul, WithLp.toLp_zero]
    exact (LinearEquiv.map_eq_zero_iff _).1 h0

/-- Drill `dev.lin.spectral.symmetric.tilted-ellipse/equations-for-symmetric-matrices`. For real
symmetric matrices of every size: if `A² = 0`, then `A = 0`; if `A³ = I`, then `A = I`; and if `c` is
the only eigenvalue of `A`, then `A = cI`. The other two statements are false already in size two. The
reflection that exchanges the two coordinates has the square `I` and the eigenvalues `1` and `-1`, and
it is neither `I` nor `-I`. The matrix with the rows `(1, 2)` and `(2, 1)` has positive entries and the
eigenvalue `-1`. The reasons: there is an orthonormal basis of eigenvectors, and so a polynomial
equation holds for `A` exactly if it holds for each eigenvalue. -/
theorem equations_for_symmetric_matrices :
    (∀ (n : Type u) [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), Aᵀ = A →
      (A ^ 2 = 0 → A = 0) ∧ (A ^ 3 = 1 → A = 1) ∧
      (∀ c : ℝ, (∀ μ, IsEigenvalue A μ ↔ μ = c) → A = c • (1 : Matrix n n ℝ)) ∧
      (∃ (e : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (l : n → ℝ),
        ∀ j, IsEigenvector A (l j) (e j).ofLp) ∧
      ∀ p : ℝ[X], aeval A p = 0 ↔ ∀ μ, IsEigenvalue A μ → p.eval μ = 0) ∧
    (¬ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ = A → A ^ 2 = 1 → A = 1 ∨ A = -1) ∧
    (¬ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ = A → (∀ i j, 0 < A i j) →
      ∀ μ, IsEigenvalue A μ → 0 < μ) ∧
    (let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0];
      Sᵀ = S ∧ S ^ 2 = 1 ∧ S ≠ 1 ∧ S ≠ -1 ∧ ∀ μ, IsEigenvalue S μ ↔ μ = 1 ∨ μ = -1) ∧
    (let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1];
      Bᵀ = B ∧ (∀ i j, 0 < B i j) ∧ IsEigenvalue B (-1)) ∧
    (∀ x : ℝ, (x ^ 2 = 0 → x = 0) ∧ (x ^ 3 = 1 → x = 1) ∧ (x ^ 2 = 1 ↔ x = 1 ∨ x = -1)) := by
  have cube : ∀ x : ℝ, x ^ 3 = 1 → x = 1 := fun x h => by
    have h' : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (by nlinarith [sq_nonneg (x + 1 / 2)]))
  have hS : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![0, 1; 1, 0] ∧
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 1 ∧
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 ∧
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 := by
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa using congrFun (congrFun h 0) 0
    · simpa using congrFun (congrFun h 0) 0
  have hB : (!![1, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 2; 2, 1] ∧
      (∀ i j, 0 < (!![1, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      IsEigenvalue (!![1, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) (-1) := by
    refine ⟨?_, ?_, (isEigenvalue_two _ _ _ _ _).2 (by norm_num)⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨fun n _ _ A hA => ⟨fun h => ?_, fun h => ?_, fun c h => ?_, exists_basis hA,
    aeval_eq_zero_iff hA⟩, fun h => ?_, fun h => ?_, ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, fun μ => ?_⟩,
    hB, fun x => ⟨fun h => (pow_eq_zero_iff two_ne_zero).1 h, cube x, sq_iff⟩⟩
  · have h2 := (aeval_eq_zero_iff hA (X ^ 2)).1 (by simpa using h)
    simpa using (aeval_eq_zero_iff hA X).2 fun μ hμ => by simpa using h2 μ hμ
  · have h3 := (aeval_eq_zero_iff hA (X ^ 3 - 1)).1 (by simp [h])
    have := (aeval_eq_zero_iff hA (X - 1)).2 fun μ hμ => by
      have h4 := h3 μ hμ
      simp only [eval_sub, eval_pow, eval_X, eval_one] at h4 ⊢
      rw [cube μ (sub_eq_zero.1 h4), sub_self]
    simpa [sub_eq_zero] using this
  · have := (aeval_eq_zero_iff hA (X - C c)).2 fun μ hμ => by simp [(h μ).1 hμ]
    rwa [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_eq_zero] at this
  · exact (h _ hS.1 hS.2.1).elim hS.2.2.1 hS.2.2.2
  · linarith [h _ hB.1 hB.2.1 _ hB.2.2]
  · rw [isEigenvalue_two, ← sub_eq_zero (b := 1), ← sub_eq_zero (b := -1), ← mul_eq_zero]
    constructor <;> intro h <;> linear_combination h
