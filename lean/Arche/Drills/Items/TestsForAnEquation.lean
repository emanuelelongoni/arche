import Arche.Drills.Items.MissedPoints
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TestsForAnEquation

/-!
Certificates for the drills of `library/drills/dev.lin.spectral.adjoint.tests-for-an-equation.yaml`.

A vector of `ℝ²` or `ℂ²` is a function on `Fin 2`, and the coordinate `x₁` is `x 0`. `A *ᵥ x` is the
product `Ax`, and `v ⬝ᵥ w` is the usual product of two real columns. Mathlib writes `inner 𝕜 w v` for the
product `⟨v, w⟩` of the drills, which is linear in `v`.
-/

open Matrix ComplexConjugate Module

/-! ### Which vector measures? -/

/-- The product `2x₁y₁ + x₂y₂` on `ℝ²`. -/
def odd (x y : Fin 2 → ℝ) : ℝ := 2 * x 0 * y 0 + x 1 * y 1

/-- The product `v₁w̄₁ + v₂w̄₂` on `ℂ²`. -/
def herm (v w : Fin 2 → ℂ) : ℂ := v 0 * conj (w 0) + v 1 * conj (w 1)

/-- **Another product.** `6x₁ + 5x₂ = ⟨x, w⟩` holds for all `x` exactly if `w = (3, 5)`; the vector `(6, 5)`
of the coefficients does not do it. The product is an inner product: it is symmetric, linear in the first
place, and positive. The values at `(1, 0)` and `(0, 1)` give the equations `2w₁ = 6` and `w₂ = 5`. -/
theorem another_product :
    (∀ w, (∀ x : Fin 2 → ℝ, 6 * x 0 + 5 * x 1 = odd x w) ↔ w 0 = 3 ∧ w 1 = 5) ∧
    (¬ ∀ x : Fin 2 → ℝ, 6 * x 0 + 5 * x 1 = odd x ![6, 5]) ∧
    (∀ w, (∀ x : Fin 2 → ℝ, 6 * x 0 + 5 * x 1 = odd x w) ↔ 2 * w 0 = 6 ∧ w 1 = 5) ∧
    ((∀ x y, odd x y = odd y x) ∧ (∀ x y z, odd (x + y) z = odd x z + odd y z) ∧
      (∀ (c : ℝ) x y, odd (c • x) y = c * odd x y) ∧ ∀ x, x ≠ 0 → 0 < odd x x) := by
  have key : ∀ w, (∀ x : Fin 2 → ℝ, 6 * x 0 + 5 * x 1 = odd x w) ↔ 2 * w 0 = 6 ∧ w 1 = 5 := by
    intro w
    constructor
    · intro h
      have h0 := h ![1, 0]
      have h1 := h ![0, 1]
      simp [odd] at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨h0, h1⟩ x
      simp only [odd]
      linear_combination -(x 0) * h0 - x 1 * h1
  refine ⟨fun w => (key w).trans ⟨fun h => ⟨by linarith [h.1], h.2⟩, fun h => ⟨by linarith [h.1], h.2⟩⟩,
    fun h => ?_, key, fun x y => by simp only [odd]; ring, fun x y z => by simp [odd]; ring,
    fun c x y => by simp [odd]; ring, fun x hx => ?_⟩
  · have := ((key _).1 h).1
    norm_num at this
  · by_contra h
    simp only [odd, not_lt] at h
    apply hx
    have h0 : x 0 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
    ext i; fin_cases i <;> simp [h0, h1]

/-- **A complex measurement.** `⟨v, w⟩ = v₁ + iv₂` holds for all `v` exactly if `w = (1, -i)`, that is, if
the conjugates of `w₁` and `w₂` are `1` and `i`. So the other three vectors are wrong. The rule of the note
holds in every inner product space and for every basis: `w` gives the measurement `f` exactly if `f` has the
right value at each vector of the basis. -/
theorem a_complex_measurement :
    let Gives : (Fin 2 → ℂ) → Prop := fun w => ∀ v, herm v w = v 0 + Complex.I * v 1
    (∀ w, Gives w ↔ w = ![1, -Complex.I]) ∧
    (¬ Gives ![1, Complex.I] ∧ Gives ![1, -Complex.I] ∧ ¬ Gives ![-1, Complex.I] ∧
      ¬ Gives ![Complex.I, 1]) ∧
    (∀ w, Gives w ↔ conj (w 0) = 1 ∧ conj (w 1) = Complex.I) ∧
    ∀ {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (b : Basis ι 𝕜 E)
      (f : E →ₗ[𝕜] 𝕜) (w : E), (∀ v, f v = inner 𝕜 w v) ↔ ∀ i, f (b i) = inner 𝕜 w (b i) := by
  intro Gives
  have key : ∀ w, Gives w ↔ conj (w 0) = 1 ∧ conj (w 1) = Complex.I := by
    intro w
    constructor
    · intro h
      have h0 := h ![1, 0]
      have h1 := h ![0, 1]
      simp only [herm, cons_val_zero, cons_val_one, one_mul, zero_mul, mul_one, mul_zero, add_zero,
        zero_add] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩ v
      simp only [herm, h0, h1]
      ring
  have all : ∀ w, Gives w ↔ w = ![1, -Complex.I] := by
    intro w
    rw [key]
    constructor
    · rintro ⟨h0, h1⟩
      have h0 := congrArg conj h0
      have h1 := congrArg conj h1
      simp only [Complex.conj_conj, map_one, Complex.conj_I] at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
    · rintro rfl
      simp
  have one : (1 : ℂ) ≠ -1 := by norm_num
  refine ⟨all, ⟨?_, (all _).2 rfl, ?_, ?_⟩, key, fun b f w => ⟨fun h i => h _, fun h v => ?_⟩⟩
  · rw [all]; intro h
    have := congrArg Complex.im (congrFun h 1)
    norm_num at this
  · rw [all]; intro h
    exact one (congrFun h 0).symm
  · rw [all]; intro h
    have := congrArg Complex.re (congrFun h 0)
    norm_num at this
  · exact DFunLike.congr_fun (b.ext (f₂ := (innerₛₗ _ w : _ →ₗ[_] _)) h) v

/-! ### Move the operator -/

/-- **Conjugate and transpose.** A map `S` of `ℂ²` satisfies `⟨Tv, w⟩ = ⟨v, Sw⟩` for all `v, w` exactly if it
is given by the third matrix. So the other three matrices are wrong. The basis `(1, 0), (0, 1)` is
orthonormal, and in every orthonormal basis of every space of finite dimension the matrix of the adjoint is
the transposed matrix with its entries conjugated. -/
theorem conjugate_transpose :
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 2]
    let Adj : ((Fin 2 → ℂ) → Fin 2 → ℂ) → Prop := fun S => ∀ v w, herm (T *ᵥ v) w = herm v (S w)
    (∀ S, Adj S ↔ ∀ w, S w = !![1, 0; -Complex.I, 2] *ᵥ w) ∧
    (¬ Adj (!![1, 0; Complex.I, 2] *ᵥ ·) ∧ ¬ Adj (!![1, -Complex.I; 0, 2] *ᵥ ·) ∧
      Adj (!![1, 0; -Complex.I, 2] *ᵥ ·) ∧ ¬ Adj (!![2, -Complex.I; 0, 1] *ᵥ ·)) ∧
    (herm ![1, 0] ![1, 0] = 1 ∧ herm ![0, 1] ![0, 1] = 1 ∧ herm ![1, 0] ![0, 1] = 0) ∧
    ∀ {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
      [FiniteDimensional 𝕜 E] [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι 𝕜 E) (F S : E →ₗ[𝕜] E),
      (∀ v w, inner 𝕜 w (F v) = inner 𝕜 (S w) v) ↔
        LinearMap.toMatrix b.toBasis b.toBasis S = (LinearMap.toMatrix b.toBasis b.toBasis F)ᴴ := by
  intro T Adj
  have key : ∀ S, Adj S ↔ ∀ w, S w = !![1, 0; -Complex.I, 2] *ᵥ w := by
    intro S
    constructor
    · intro h w
      have h0 := congrArg conj (h ![1, 0] w)
      have h1 := congrArg conj (h ![0, 1] w)
      simp [herm, T, mulVec, dotProduct, Fin.sum_univ_two, Complex.conj_ofNat] at h0 h1
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, ← h0, ← h1]
    · intro h v w
      rw [h]
      simp [herm, T, mulVec, dotProduct, Fin.sum_univ_two, Complex.conj_ofNat]
      ring
  have ne : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Adj (M *ᵥ ·) → M = !![1, 0; -Complex.I, 2] :=
    fun M h => mulVec_injective (funext ((key _).1 h))
  refine ⟨key, ⟨fun h => ?_, fun h => ?_, (key _).2 fun w => rfl, fun h => ?_⟩,
    ⟨by simp [herm], by simp [herm], by simp [herm]⟩, ?_⟩
  · have := congrArg Complex.im (congrFun (congrFun (ne _ h) 1) 0)
    norm_num at this
  · have := congrFun (congrFun (ne _ h) 0) 1
    simp at this
  · have := congrFun (congrFun (ne _ h) 0) 0
    norm_num at this
  · intro 𝕜 E ι _ _ _ _ _ _ b F S
    rw [← LinearMap.toMatrix_adjoint, (LinearMap.toMatrix b.toBasis b.toBasis).injective.eq_iff,
      LinearMap.eq_adjoint_iff]
    exact ⟨fun h x y => (h y x).symm, fun h v w => (h w v).symm⟩

/-- **Not the transpose.** `S(y₁, y₂) = (ay₂, by₁)` satisfies the equation exactly if `a = 0` and `b = 2`, and
this is the only map that does. The two products of the explanation are right. The transposed matrix gives
`a = 0` and `b = 1`, which is wrong, and `(1, 0), (0, 1)` are perpendicular but the first has the product `2`
with itself. -/
theorem not_the_transpose :
    let T : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 1, 0]
    let S : ℝ → ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun a b y => ![a * y 1, b * y 0]
    (∀ a b, (∀ x y, odd (T x) y = odd x (S a b y)) ↔ a = 0 ∧ b = 2) ∧
    (∀ R : (Fin 2 → ℝ) → Fin 2 → ℝ, (∀ x y, odd (T x) y = odd x (R y)) ↔ R = S 0 2) ∧
    (∀ a b x y, odd (T x) y = 2 * x 1 * y 0 ∧ odd x (S a b y) = 2 * a * x 0 * y 1 + b * x 1 * y 0) ∧
    ((∀ x, T x = !![0, 1; 0, 0] *ᵥ x) ∧ ∀ y, S 0 1 y = !![0, 1; 0, 0]ᵀ *ᵥ y) ∧
    odd ![1, 0] ![0, 1] = 0 ∧ odd ![1, 0] ![1, 0] = 2 ∧ odd ![0, 1] ![0, 1] = 1 := by
  intro T S
  refine ⟨fun a b => ⟨fun h => ?_, ?_⟩, fun R => ⟨fun h => ?_, ?_⟩, fun a b x y => ⟨?_, ?_⟩,
    ⟨fun x => ?_, fun y => ?_⟩, by simp [odd], by simp [odd], by simp [odd]⟩
  · have h0 := h ![1, 0] ![0, 1]
    have h1 := h ![0, 1] ![1, 0]
    simp [odd, T, S] at h0 h1
    exact ⟨h0, h1.symm⟩
  · rintro ⟨rfl, rfl⟩ x y
    simp [odd, T, S]; ring
  · funext y
    have h0 := h ![1, 0] y
    have h1 := h ![0, 1] y
    simp [odd, T] at h0 h1
    ext i; fin_cases i <;> simp [S, h0, h1]
  · rintro rfl x y
    simp [odd, T, S]; ring
  · simp [odd, T]
  · simp [odd, S]; ring
  · ext i; fin_cases i <;> simp [T, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [S, mulVec, dotProduct, Fin.sum_univ_two]

/-- **Rules for adjoints.** `Aᴴ` is the transposed matrix with all entries conjugated. The first, the fourth
and the fifth rule hold for complex square matrices of every size; the second and the third fail for some.
The rules of the explanation hold for every size, and `(cA)* = cA*` is true only for `A = 0` or real `c`. -/
theorem rules_for_adjoints :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n), Aᴴ i j = conj (A j i)) ∧
    ((∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), (A + B)ᴴ = Aᴴ + Bᴴ) ∧
      (¬ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), (A * B)ᴴ = Aᴴ * Bᴴ) ∧
      (¬ ∀ (n : ℕ) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ), (c • A)ᴴ = c • Aᴴ) ∧
      (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), (Aᴴ * A)ᴴ = Aᴴ * A) ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), IsUnit A → IsUnit Aᴴ ∧ (A⁻¹)ᴴ = (Aᴴ)⁻¹) ∧
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
      (A * B)ᴴ = Bᴴ * Aᴴ ∧ (c • A)ᴴ = conj c • Aᴴ ∧ Aᴴᴴ = A ∧ (A * B = 1 → Bᴴ * Aᴴ = 1) ∧
      ((c • A)ᴴ = c • Aᴴ ↔ A = 0 ∨ conj c = c) := by
  have sm : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
      (c • A)ᴴ = c • Aᴴ ↔ A = 0 ∨ conj c = c := fun n A c => by
    rw [conjTranspose_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, conjTranspose_eq_zero,
      sub_eq_zero, or_comm]
    rfl
  refine ⟨fun n A i j => rfl, ⟨fun n A B => conjTranspose_add A B, fun h => ?_, fun h => ?_,
    fun n A => by rw [conjTranspose_mul, conjTranspose_conjTranspose],
    fun n A hA => ⟨hA.star, conjTranspose_nonsing_inv A⟩⟩,
    fun n A B c => ⟨conjTranspose_mul A B, conjTranspose_smul c A, conjTranspose_conjTranspose A,
      fun h => by rw [← conjTranspose_mul, h, conjTranspose_one], sm n A c⟩⟩
  · have := congrFun (congrFun (h 2 !![0, 1; 0, 0] !![0, 0; 1, 0]) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  · rcases (sm 1 1 Complex.I).1 (h 1 Complex.I 1) with h | h
    · exact one_ne_zero h
    · have := congrArg Complex.im h
      norm_num at this

/-! ### Is there a solution? -/

/-- The tests: `Aᵀw = 0` says that `w` is perpendicular to all `Ax`, that is, that the combination of the
equations with the numbers `w` has the left side `0`. -/
theorem test_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Aᵀ *ᵥ w = 0 ↔ ∀ x, w ⬝ᵥ A *ᵥ x = 0 := by
  simp only [MissedPoints.dot_mul]
  exact ⟨fun h x => by rw [h, zero_dotProduct], fun h => dotProduct_self_eq_zero.1 (h _)⟩

/-- There is a solution exactly if `b` passes all tests. -/
theorem solvable_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃ x, A *ᵥ x = b) ↔ ∀ w, Aᵀ *ᵥ w = 0 → b ⬝ᵥ w = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ w hw
    rw [dotProduct_comm]
    exact (test_iff A w).1 hw x
  · intro h
    obtain ⟨X, hX, -⟩ := MissedPoints.exists_sends A
    have t : Aᵀ *ᵥ (A *ᵥ (X *ᵥ b) - b) = 0 := funext ((MissedPoints.best_iff A b _).1 (hX b).1)
    refine ⟨X *ᵥ b, sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)⟩
    rw [sub_dotProduct (A *ᵥ (X *ᵥ b)) b, h _ t, dotProduct_comm, (test_iff A _).1 t, sub_zero]

/-- **Find the test.** The equations have a solution for `(4, 1, c)`, and `(2, a, b)` has the product `0` with
every right side that allows a solution, exactly if `a = -1`, `b = -1` and `c = 7`. A right side allows a
solution exactly if its product with `(2, -1, -1)` is `0`, and `(2, -1, -1)` is the only vector `(2, a, b)`
that decides it so. The steps of the explanation are proved, and the transposed matrix sends exactly the
multiples of `(2, -1, -1)` to `0`. For the note: for every real matrix, `Aᵀw = 0` says that the combination of
the left sides with the numbers `w` is `0`. -/
theorem find_the_test :
    let Sol : ℝ → ℝ → ℝ → Prop := fun p q r =>
      ∃ x y z : ℝ, x + 2 * z = p ∧ y + z = q ∧ 2 * x - y + 3 * z = r
    (∀ a b c, (Sol 4 1 c ∧ ∀ p q r, Sol p q r → p * 2 + q * a + r * b = 0) ↔ a = -1 ∧ b = -1 ∧ c = 7) ∧
    (∀ a b, (∀ p q r, Sol p q r ↔ p * 2 + q * a + r * b = 0) ↔ a = -1 ∧ b = -1) ∧
    (∃! c, Sol 4 1 c) ∧ (∀ c, Sol 4 1 c ↔ 8 - 1 - c = 0) ∧
    (∀ x y z : ℝ, 2 * (x + 2 * z) - (y + z) - (2 * x - y + 3 * z) = 0) ∧
    ((2 : ℝ) • ![1, 0, 2] - ![0, 1, 1] = (![2, -1, 3] : Fin 3 → ℝ)) ∧
    (∀ w : Fin 3 → ℝ, !![1, 0, 2; 0, 1, 1; 2, -1, 3]ᵀ *ᵥ w = 0 ↔ ∃ t : ℝ, w = t • ![2, -1, -1]) ∧
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ),
      Aᵀ *ᵥ w = 0 ↔ ∀ x, w ⬝ᵥ A *ᵥ x = 0 := by
  intro Sol
  have sol : ∀ p q r, Sol p q r ↔ p * 2 + q * (-1) + r * (-1) = 0 := by
    intro p q r
    constructor
    · rintro ⟨x, y, z, rfl, rfl, rfl⟩; ring
    · intro h
      exact ⟨p, q, 0, by ring, by ring, by linarith⟩
  have ab : ∀ a b, (∀ p q r, Sol p q r → p * 2 + q * a + r * b = 0) ↔ a = -1 ∧ b = -1 := by
    intro a b
    constructor
    · intro h
      have h0 := h 1 0 2 ((sol _ _ _).2 (by norm_num))
      have h1 := h 0 1 (-1) ((sol _ _ _).2 (by norm_num))
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩ p q r
      exact (sol p q r).1
  have hc : ∀ c, Sol 4 1 c ↔ 8 - 1 - c = 0 := fun c => by
    rw [sol]; constructor <;> intro h <;> linarith
  refine ⟨fun a b c => ?_, fun a b => ⟨fun h => (ab a b).1 fun p q r => (h p q r).1, ?_⟩,
    ⟨7, (hc 7).2 (by norm_num), fun c h => by linarith [(hc c).1 h]⟩, hc, fun x y z => by ring, ?_,
    fun w => ⟨fun h => ⟨w 0 / 2, ?_⟩, ?_⟩, fun m n => test_iff⟩
  · rw [ab, hc]
    constructor
    · rintro ⟨h, ha, hb⟩; exact ⟨ha, hb, by linarith⟩
    · rintro ⟨ha, hb, rfl⟩; exact ⟨by norm_num, ha, hb⟩
  · rintro ⟨rfl, rfl⟩; exact sol
  · ext i; fin_cases i <;> norm_num
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The space of all `x` with `Ax = 0`. -/
abbrev Ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker A.mulVecLin

/-- The space of all `b` for which `Ax = b` has a solution. -/
abbrev Im {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Fin m → ℝ) :=
  LinearMap.range A.mulVecLin

theorem rank_add_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : A.rank + finrank ℝ (Ker A) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [finrank_fin_fun, finrank_range_mulVecLin] at h
  exact h

/-- The two kernels of a square matrix have the same dimension. -/
theorem ker_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    finrank ℝ (Ker Aᵀ) = finrank ℝ (Ker A) := by
  have h := rank_add_ker A
  have h' := rank_add_ker Aᵀ
  rw [rank_transpose] at h'
  omega

/-- **Sizes of kernels.** For every real matrix of size seven whose kernel has the dimension `3`, the rank is
`4`, the kernel of the transposed matrix has the dimension `3`, and the space of all `b` for which there is a
solution has the dimension `4`. There is such a matrix. For every real matrix the rank and the dimension of
the kernel add up to the number of columns, the transposed matrix has the same rank, and the rank is the
dimension of the image. -/
theorem sizes_of_kernels :
    (∀ A : Matrix (Fin 7) (Fin 7) ℝ, finrank ℝ (Ker A) = 3 →
      A.rank = 4 ∧ finrank ℝ (Ker Aᵀ) = 3 ∧ finrank ℝ (Im A) = 4) ∧
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, finrank ℝ (Ker A) = 3) ∧
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      A.rank + finrank ℝ (Ker A) = n ∧ Aᵀ.rank = A.rank ∧ finrank ℝ (Im A) = A.rank ∧
      (∀ x, x ∈ Ker A ↔ A *ᵥ x = 0) ∧ ∀ b, b ∈ Im A ↔ ∃ x, A *ᵥ x = b := by
  refine ⟨fun A h => ?_, ⟨diagonal fun i => if i.val < 4 then 1 else 0, ?_⟩,
    fun m n A => ⟨rank_add_ker A, rank_transpose A, finrank_range_mulVecLin A, fun x => Iff.rfl, fun b => Iff.rfl⟩⟩
  · have r := rank_add_ker A
    have r4 : A.rank = 4 := by omega
    exact ⟨r4, (ker_transpose A).trans h, (finrank_range_mulVecLin A).trans r4⟩
  · have r := rank_add_ker (diagonal fun i : Fin 7 => if i.val < 4 then (1 : ℝ) else 0)
    have c : Fintype.card {i : Fin 7 // (if i.val < 4 then (1 : ℝ) else 0) ≠ 0} = 4 := by
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      decide
    rw [rank_diagonal, c] at r
    omega

/-- **What the transpose tells.** For real square matrices of every size the second, the third and the fifth
statement hold; the first and the fourth are false for some matrix. The two kernels have the same dimension.
For the matrix of the explanation the first kernel is the line of `(1, 0)`, the second that of `(0, 1)`. -/
theorem what_the_transpose_tells :
    ((¬ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
        (∃ x, A *ᵥ x = b) ↔ ∀ w, A *ᵥ w = 0 → b ⬝ᵥ w = 0) ∧
      (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
        (∃ x, A *ᵥ x = b) ↔ ∀ w, Aᵀ *ᵥ w = 0 → b ⬝ᵥ w = 0) ∧
      (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
        (∀ w, Aᵀ *ᵥ w = 0 → w = 0) → ∀ b, ∃ x, A *ᵥ x = b) ∧
      (¬ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ), A *ᵥ w = 0 ↔ Aᵀ *ᵥ w = 0) ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
        (∃ w, w ≠ 0 ∧ A *ᵥ w = 0) → ∃ w, w ≠ 0 ∧ Aᵀ *ᵥ w = 0) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      finrank ℝ (Ker Aᵀ) = finrank ℝ (Ker A) ∧ Aᵀ.rank = A.rank) ∧
    ∀ w : Fin 2 → ℝ, (!![0, 1; 0, 0] *ᵥ w = 0 ↔ ∃ t : ℝ, w = t • ![1, 0]) ∧
      (!![0, 1; 0, 0]ᵀ *ᵥ w = 0 ↔ ∃ t : ℝ, w = t • ![0, 1]) := by
  have k1 : ∀ w : Fin 2 → ℝ, !![0, 1; 0, 0] *ᵥ w = 0 ↔ ∃ t : ℝ, w = t • ![1, 0] := by
    intro w
    constructor
    · intro h
      have h0 := congrFun h 0
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
      exact ⟨w 0, by ext i; fin_cases i <;> simp [h0]⟩
    · rintro ⟨t, rfl⟩
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have k2 : ∀ w : Fin 2 → ℝ, !![0, 1; 0, 0]ᵀ *ᵥ w = 0 ↔ ∃ t : ℝ, w = t • ![0, 1] := by
    intro w
    constructor
    · intro h
      have h0 := congrFun h 1
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
      exact ⟨w 1, by ext i; fin_cases i <;> simp [h0]⟩
    · rintro ⟨t, rfl⟩
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨fun h => ?_, fun n => solvable_iff, fun n A h b => ?_, fun h => ?_, fun n A h => ?_⟩,
    fun n A => ⟨ker_transpose A, rank_transpose A⟩, fun w => ⟨k1 w, k2 w⟩⟩
  · have := (h 2 !![0, 1; 0, 0] ![1, 0]).1
      ⟨![0, 1], by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]⟩
      ![1, 0] ((k1 _).2 ⟨1, by simp⟩)
    simp [dotProduct, Fin.sum_univ_two] at this
  · rw [solvable_iff]
    intro w hw
    rw [h w hw, dotProduct_zero]
  · obtain ⟨t, ht⟩ := (k2 _).1 ((h 2 !![0, 1; 0, 0] ![1, 0]).1 ((k1 _).2 ⟨1, by simp⟩))
    have := congrFun ht 0
    simp at this
  · obtain ⟨w, hw, hA⟩ := h
    by_contra no
    push Not at no
    have z : Ker Aᵀ = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => by
      by_contra ne
      exact no v ne hv
    have d := ker_transpose A
    rw [z, finrank_bot, eq_comm, Submodule.finrank_eq_zero] at d
    exact hw ((Submodule.eq_bot_iff _).1 d w hA)

/-! ### Is there an adjoint? -/

/-- The infinite lists of real numbers with only finitely many entries other than `0`. -/
abbrev Lists := ℕ →₀ ℝ

/-- The list with `1` at the place `i` and `0` elsewhere. -/
noncomputable def e (i : ℕ) : Lists := Finsupp.single i 1

/-- The entry at the place `i`, as a linear map. -/
def entry (i : ℕ) : Lists →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem entry_apply (i : ℕ) (x : Lists) : entry i x = x i := rfl

/-- The product `∑ xᵢyᵢ`. -/
noncomputable def pair (x y : Lists) : ℝ := x.sum fun i a => a * y i

/-- `S` stands on the other side for `T`. -/
def IsAdj (T S : Lists → Lists) : Prop := ∀ x y, pair (T x) y = pair x (S y)

/-- There is an operator `S`, that is, a linear map, with `⟨Tx, y⟩ = ⟨x, Sy⟩`. -/
def HasAdjoint (T : Lists → Lists) : Prop := ∃ S : Lists →ₗ[ℝ] Lists, IsAdj T S

/-- The operator that sends `eᵢ` to `c i`. -/
noncomputable def op (c : ℕ → Lists) : Lists →ₗ[ℝ] Lists := Finsupp.linearCombination ℝ c

/-- `x ↦ (0, x₁, 2x₂, 3x₃, …)`. -/
noncomputable def weights : Lists →ₗ[ℝ] Lists := op fun i => (i : ℝ) • e i

/-- `x ↦ (x₀, 0, 0, …)`. -/
noncomputable def first : Lists →ₗ[ℝ] Lists := op fun i => if i = 0 then e 0 else 0

/-- The sum of all entries at the place `5`, and `0` elsewhere. -/
noncomputable def sumAtFive : Lists →ₗ[ℝ] Lists := op fun _ => e 5

/-- The entry at the place `i` is `xᵢ + xᵢ₊₁ + xᵢ₊₂ + ⋯`. -/
noncomputable def tails : Lists →ₗ[ℝ] Lists := op fun j => ∑ k ∈ Finset.range (j + 1), e k

/-- `x ↦ (x₁, x₂, x₃, …)`. -/
noncomputable def left : Lists →ₗ[ℝ] Lists := op fun i => if i = 0 then 0 else e (i - 1)

/-- `y ↦ (0, y₀, y₁, …)`. -/
noncomputable def right : Lists →ₗ[ℝ] Lists := op fun i => e (i + 1)

theorem op_e (c : ℕ → Lists) (i : ℕ) : op c (e i) = c i := by simp [op, e]

theorem e_apply (i j : ℕ) : e i j = if i = j then 1 else 0 := by
  rw [e, Finsupp.single_apply]
  simp only [eq_comm]

theorem pair_e (i : ℕ) (y : Lists) : pair (e i) y = y i := by simp [pair, e]

theorem pair_comm (x y : Lists) : pair x y = pair y x := by
  have h : ∀ u v : Lists, pair u v = ∑ i ∈ u.support ∪ v.support, u i * v i := fun u v =>
    Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by simp)
  rw [h, h, Finset.union_comm]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem pair_e' (x : Lists) (i : ℕ) : pair x (e i) = x i := by rw [pair_comm, pair_e]

/-- The product with a fixed `y` as a linear map. -/
noncomputable def pairL (y : Lists) : Lists →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ y

theorem pairL_apply (x y : Lists) : pairL y x = pair x y := rfl

/-- Two linear maps that agree at each `eᵢ` are equal. -/
theorem ext_e {M : Type*} [AddCommMonoid M] [Module ℝ M] {f g : Lists →ₗ[ℝ] M}
    (h : ∀ i, f (e i) = g (e i)) (x : Lists) : f x = g x :=
  DFunLike.congr_fun (Finsupp.lhom_ext' fun i => LinearMap.ext_ring (h i)) x

/-- It is enough to compare entries: the entry of `Seⱼ` at the place `i` is that of `Teᵢ` at `j`. -/
theorem isAdj_iff (T S : Lists →ₗ[ℝ] Lists) : IsAdj T S ↔ ∀ i j, S (e j) i = T (e i) j := by
  constructor
  · intro h i j
    rw [← pair_e i, ← h, pair_e']
  · intro h x y
    have h1 : ∀ i y, pair (T (e i)) y = pair (e i) (S y) := fun i y => by
      rw [pair_comm, pair_e]
      exact ext_e (f := pairL (T (e i))) (g := (entry i).comp S)
        (fun j => by rw [pairL_apply, pair_e]; exact (h i j).symm) y
    exact ext_e (f := (pairL y).comp T) (g := pairL (S y)) (fun i => h1 i y) x

/-- An operator has an adjoint exactly if for each `j` only finitely many `Teᵢ` have an entry other than `0`
at the place `j`. -/
theorem hasAdjoint_iff (T : Lists →ₗ[ℝ] Lists) :
    HasAdjoint T ↔ ∀ j, {i | pair (T (e i)) (e j) ≠ 0}.Finite := by
  simp only [pair_e']
  constructor
  · rintro ⟨S, h⟩ j
    refine (S (e j)).support.finite_toSet.subset fun i hi => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, (isAdj_iff T S).1 h]
    exact hi
  · intro h
    refine ⟨op fun j => Finsupp.ofSupportFinite (fun i => T (e i) j) (h j), (isAdj_iff _ _).2 ?_⟩
    intro i j
    rw [op_e]
    rfl

/-- **Which operators have an adjoint?** The first, the second and the fifth. The five operators are linear
and have the entries that the drill names. For the third and the fourth there is not even a map `S`, linear
or not. The entry of `Seⱼ` at the place `i` must be `⟨Teᵢ, eⱼ⟩`; for the first two operators `S = T` does it, in
the last case `y ↦ (0, y₀, y₁, …)`. In the third case all entries of `Se₅` would be `1`, in the fourth all
those of `Se₀`. The test of the note is right: there is an adjoint exactly if for each `j` only finitely
many of the numbers `⟨Teᵢ, eⱼ⟩` are different from `0`. -/
theorem which_have_an_adjoint :
    (HasAdjoint weights ∧ HasAdjoint first ∧ ¬ HasAdjoint sumAtFive ∧ ¬ HasAdjoint tails ∧
      HasAdjoint left) ∧
    ((∀ x i, weights x i = i * x i) ∧
      (∀ x i, first x i = if i = 0 then x 0 else 0) ∧
      (∀ x, HasSum (fun k => x k) (sumAtFive x 5) ∧ ∀ i, i ≠ 5 → sumAtFive x i = 0) ∧
      (∀ x i, HasSum (fun k => x (i + k)) (tails x i)) ∧
      ∀ x i, left x i = x (i + 1)) ∧
    (∀ x y, HasSum (fun i => x i * y i) (pair x y)) ∧
    ((¬ ∃ S, IsAdj sumAtFive S) ∧ ¬ ∃ S, IsAdj tails S) ∧
    (IsAdj weights weights ∧ IsAdj first first ∧ IsAdj left right ∧
      ∀ y, right y 0 = 0 ∧ ∀ i, right y (i + 1) = y i) ∧
    (∀ T S : Lists → Lists, IsAdj T S → ∀ i j, S (e j) i = pair (T (e i)) (e j)) ∧
    ((∀ i, pair (sumAtFive (e i)) (e 5) = 1) ∧ ∀ i j, j ≤ i → pair (tails (e i)) (e j) = 1) ∧
    ∀ T : Lists →ₗ[ℝ] Lists, HasAdjoint T ↔ ∀ j, {i | pair (T (e i)) (e j) ≠ 0}.Finite := by
  have ent : ∀ T S : Lists → Lists, IsAdj T S → ∀ i j, S (e j) i = pair (T (e i)) (e j) :=
    fun T S h i j => by rw [h, pair_e]
  have five : ∀ i, pair (sumAtFive (e i)) (e 5) = 1 := fun i => by
    rw [pair_e', sumAtFive, op_e, e_apply, ite_eq_left rfl]
  have tail : ∀ i j, tails (e i) j = if j ≤ i then 1 else 0 := fun i j => by
    rw [tails, op_e, ← entry_apply j, map_sum]
    simp [e_apply]
  have tail1 : ∀ i j, j ≤ i → pair (tails (e i)) (e j) = 1 := fun i j h => by
    rw [pair_e', tail, ite_eq_left h]
  -- No list has only ones.
  have ones : ∀ y : Lists, ¬ ∀ i, y i = 1 := fun y h => by
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset y.support
    rw [Finsupp.notMem_support_iff, h] at hi
    exact one_ne_zero hi
  have no5 : ¬ ∃ S, IsAdj sumAtFive S := fun ⟨S, h⟩ => ones (S (e 5)) fun i => by rw [ent _ S h, five]
  have noT : ¬ ∃ S, IsAdj tails S := fun ⟨S, h⟩ =>
    ones (S (e 0)) fun i => by rw [ent _ S h, tail1 i 0 (Nat.zero_le i)]
  have a0 : IsAdj weights weights := (isAdj_iff _ _).2 fun i j => by
    simp only [weights, op_e, smul_apply, e_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  have a1 : IsAdj first first := (isAdj_iff _ _).2 fun i j => by
    simp only [first, op_e]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, e_apply, Ne.symm]
  have a4 : IsAdj left right := (isAdj_iff _ _).2 fun i j => by
    simp only [left, right, op_e]
    rcases i with _ | i
    · simp [e_apply]
    · simp [e_apply, eq_comm]
  -- An entry is read off with a linear map.
  have rd : ∀ (T : Lists →ₗ[ℝ] Lists) (i : ℕ) (g : Lists →ₗ[ℝ] ℝ), (∀ k, T (e k) i = g (e k)) →
      ∀ x, T x i = g x := fun T i g h => ext_e (f := (entry i).comp T) h
  -- A sum over a list can be calculated at each `eⱼ`.
  have sums : ∀ (T : Lists →ₗ[ℝ] ℝ) (F : ℕ → Lists →ₗ[ℝ] ℝ),
      (∀ j, HasSum (fun k => F k (e j)) (T (e j))) → ∀ x, HasSum (fun k => F k x) (T x) := by
    intro T F h x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using hx.add hy
    | single j a =>
      have : (Finsupp.single j a : Lists) = a • e j := by simp [e]
      rw [this]
      simpa only [map_smul, smul_eq_mul] using (h j).mul_left a
  refine ⟨⟨⟨_, a0⟩, ⟨_, a1⟩, fun ⟨S, h⟩ => no5 ⟨S, h⟩, fun ⟨S, h⟩ => noT ⟨S, h⟩, ⟨_, a4⟩⟩,
    ⟨fun x i => ?_, fun x i => ?_, fun x => ⟨?_, fun i hi => ?_⟩, fun x i => ?_, fun x i => ?_⟩,
    fun x y => ?_, ⟨no5, noT⟩, ⟨a0, a1, a4, fun y => ⟨?_, fun i => ?_⟩⟩, ent, ⟨five, tail1⟩,
    hasAdjoint_iff⟩
  · refine rd weights i ((i : ℝ) • entry i) (fun k => ?_) x
    simp only [weights, op_e, smul_apply, e_apply, smul_eq_mul, LinearMap.smul_apply,
      entry_apply]
    by_cases h : k = i
    · rw [h]
    · simp [h]
  · by_cases hi : i = 0
    · subst hi
      refine rd first 0 (entry 0) (fun k => ?_) x
      by_cases h : k = 0 <;> simp [first, op_e, e_apply, h]
    · rw [ite_eq_right hi]
      refine rd first i 0 (fun k => ?_) x
      by_cases h : k = 0 <;> simp [first, op_e, e_apply, h, Ne.symm hi]
  · refine sums ((entry 5).comp sumAtFive) (fun k => entry k) (fun j => ?_) x
    have : ((entry 5).comp sumAtFive : Lists →ₗ[ℝ] ℝ) (e j) = e j j := by
      simp [sumAtFive, op_e, e_apply]
    rw [this]
    exact hasSum_single j fun k hk => by simp [e_apply, Ne.symm hk]
  · exact rd sumAtFive i 0 (fun k => by simp [sumAtFive, op_e, e_apply, Ne.symm hi]) x
  · refine sums ((entry i).comp tails) (fun k => entry (i + k)) (fun j => ?_) x
    have t : ((entry i).comp tails : Lists →ₗ[ℝ] ℝ) (e j) = if i ≤ j then 1 else 0 := tail j i
    rw [t]
    by_cases h : i ≤ j
    · have := hasSum_single (f := fun k => (entry (i + k) : Lists →ₗ[ℝ] ℝ) (e j)) (j - i)
        fun k hk => by
          have : j ≠ i + k := by omega
          simp [e_apply, this]
      simpa [e_apply, h] using this
    · have : ∀ k, j ≠ i + k := fun k => by omega
      simp [e_apply, h, this]
  · refine rd left i (entry (i + 1)) (fun k => ?_) x
    rcases k with _ | k <;> simp [left, op_e, e_apply]
  · exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [Finsupp.notMem_support_iff.1 hi]
  · exact rd right 0 0 (fun k => by simp [right, op_e, e_apply]) y
  · exact rd right (i + 1) (entry i) (fun k => by simp [right, op_e, e_apply]) y

end Arche.Drills.Items.TestsForAnEquation
