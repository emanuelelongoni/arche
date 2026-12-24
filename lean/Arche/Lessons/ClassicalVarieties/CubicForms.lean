import Arche.Lessons.ClassicalVarieties.Shared
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Cubic forms as symmetric trilinear maps

In characteristic 0 a form `F` of degree 3 is `F(x) = T(x,x,x)` for a symmetric trilinear map
`T`, and `∑ i, ∂ᵢF(x) vᵢ = 3 T(x,x,v)`. The values of `T` on a basis are the coefficients of `F`
in the coordinates of this basis (up to the factors 1, 3, 6), so a change of the coordinates is a
change of the basis.
-/

noncomputable section

namespace Arche.Lessons.ClassicalVarieties.CubicForms

open MvPolynomial Module Shared

variable {K : Type*} [Field K]

section Trilinear

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- `T` is symmetric. -/
structure Sym (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) : Prop where
  a : ∀ x y z, T x y z = T y x z
  b : ∀ x y z, T x y z = T x z y

variable {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K}

theorem Sym.c (H : Sym T) (x y z : V) : T x y z = T y z x := (H.a _ _ _).trans (H.b _ _ _)
theorem Sym.d (H : Sym T) (x y z : V) : T x y z = T z x y := (H.b _ _ _).trans (H.a _ _ _)
theorem Sym.e (H : Sym T) (x y z : V) : T x y z = T z y x := (H.c _ _ _).trans (H.a _ _ _)

/-- The cubic form in the coordinates of four vectors. -/
theorem Sym.cube (H : Sym T) (a b c d : K) (x y z w : V) :
    T (a • x + b • y + c • z + d • w) (a • x + b • y + c • z + d • w)
      (a • x + b • y + c • z + d • w) =
      1 * a * a * a * T x x x + 3 * a * a * b * T x x y + 3 * a * a * c * T x x z + 3 * a * a *
      d * T x x w + 3 * a * b * b * T x y y + 6 * a * b * c * T x y z + 6 * a * b * d * T x y w
      + 3 * a * c * c * T x z z + 6 * a * c * d * T x z w + 3 * a * d * d * T x w w + 1 * b * b
      * b * T y y y + 3 * b * b * c * T y y z + 3 * b * b * d * T y y w + 3 * b * c * c * T y z
      z + 6 * b * c * d * T y z w + 3 * b * d * d * T y w w + 1 * c * c * c * T z z z + 3 * c *
      c * d * T z z w + 3 * c * d * d * T z w w + 1 * d * d * d * T w w w := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [
    H.b x y x, H.b x z x, H.b x z y, H.b x w x, H.b x w y, H.b x w z, H.c y x x, H.a y x y, H.a
    y x z, H.a y x w, H.d y y x, H.d y z x, H.b y z y, H.d y w x, H.b y w y, H.b y w z, H.c z x
    x, H.c z x y, H.a z x z, H.a z x w, H.e z y x, H.c z y y, H.a z y z, H.a z y w, H.d z z x,
    H.d z z y, H.d z w x, H.d z w y, H.b z w z, H.c w x x, H.c w x y, H.c w x z, H.a w x w, H.e
    w y x, H.c w y y, H.c w y z, H.a w y w, H.e w z x, H.e w z y, H.c w z z, H.a w z w, H.d w w
    x, H.d w w y, H.d w w z]
  ring

/-- The derivative of the cubic form in the coordinates of four vectors. -/
theorem Sym.square (H : Sym T) (a b c d : K) (x y z w u : V) :
    T (a • x + b • y + c • z + d • w) (a • x + b • y + c • z + d • w) u =
      1 * a * a * T x x u + 2 * a * b * T x y u + 2 * a * c * T x z u + 2 * a * d * T x w u + 1
      * b * b * T y y u + 2 * b * c * T y z u + 2 * b * d * T y w u + 1 * c * c * T z z u + 2 *
      c * d * T z w u + 1 * d * d * T w w u := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [H.a y x, H.a z x, H.a w x, H.a z y, H.a w y, H.a w z]
  ring

theorem Sym.cube2 (H : Sym T) (a b : K) (x y : V) :
    T (a • x + b • y) (a • x + b • y) (a • x + b • y) =
      a ^ 3 * T x x x + 3 * a ^ 2 * b * T x x y + 3 * a * b ^ 2 * T x y y + b ^ 3 * T y y y := by
  have h := H.cube a b 0 0 x y 0 0
  simp only [smul_zero, add_zero] at h
  rw [h]; ring

theorem Sym.square2 (H : Sym T) (a b : K) (x y u : V) :
    T (a • x + b • y) (a • x + b • y) u =
      a ^ 2 * T x x u + 2 * a * b * T x y u + b ^ 2 * T y y u := by
  have h := H.square a b 0 0 x y 0 0 u
  simp only [smul_zero, add_zero] at h
  rw [h]; ring

theorem Sym.cube3 (H : Sym T) (a b c : K) (x y z : V) :
    T (a • x + b • y + c • z) (a • x + b • y + c • z) (a • x + b • y + c • z) =
      a ^ 3 * T x x x + b ^ 3 * T y y y + c ^ 3 * T z z z + 3 * a ^ 2 * b * T x x y
        + 3 * a ^ 2 * c * T x x z + 3 * a * b ^ 2 * T x y y + 3 * a * c ^ 2 * T x z z
        + 3 * b ^ 2 * c * T y y z + 3 * b * c ^ 2 * T y z z + 6 * a * b * c * T x y z := by
  have h := H.cube a b c 0 x y z 0
  simp only [smul_zero, add_zero] at h
  rw [h]; ring

theorem Sym.square3 (H : Sym T) (a b c : K) (x y z u : V) :
    T (a • x + b • y + c • z) (a • x + b • y + c • z) u =
      a ^ 2 * T x x u + b ^ 2 * T y y u + c ^ 2 * T z z u + 2 * a * b * T x y u
        + 2 * a * c * T x z u + 2 * b * c * T y z u := by
  have h := H.square a b c 0 x y z 0 u
  simp only [smul_zero, add_zero] at h
  rw [h]; ring

/-- If a cubic form is 0 on the span of two vectors, its coefficients there are 0. -/
theorem Sym.zero2 [CharZero K] (H : Sym T) (x y : V)
    (h : ∀ a b : K, T (a • x + b • y) (a • x + b • y) (a • x + b • y) = 0) :
    T x x x = 0 ∧ T x x y = 0 ∧ T x y y = 0 ∧ T y y y = 0 := by
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  have h4 := h 1 (-1)
  rw [H.cube2] at h1 h2 h3 h4
  have e1 : T x x x = 0 := by linear_combination h1
  have e2 : T y y y = 0 := by linear_combination h2
  have e3 : 6 * T x x y = 0 := by linear_combination h3 - h4 - 2 * h2
  have e4 : 6 * T x y y = 0 := by linear_combination h3 + h4 - 2 * h1
  simp_all

end Trilinear

/-- A form of degree 0 is constant. -/
theorem eval_const {n : ℕ} {G : MvPolynomial (Fin n) K} (h : G.IsHomogeneous 0)
    (x : Fin n → K) : eval x G = eval 0 G := by
  rw [totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr h)]
  simp

theorem euler {n m : ℕ} {G : MvPolynomial (Fin n) K} (h : G.IsHomogeneous m) (x : Fin n → K) :
    ∑ i, x i * eval x (pderiv i G) = m * eval x G := by
  have := congrArg (eval x) h.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using this

/-- The symmetric trilinear map of a form of degree 3. -/
def polar {n : ℕ} (F : MvPolynomial (Fin n) K) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K :=
  ∑ i, ∑ j, ∑ k, (eval 0 (pderiv i (pderiv j (pderiv k F))) / 6) •
    ((LinearMap.proj i : (Fin n → K) →ₗ[K] K).smulRight
      ((LinearMap.proj j : (Fin n → K) →ₗ[K] K).smulRight
        (LinearMap.proj k : (Fin n → K) →ₗ[K] K)))

theorem polar_apply {n : ℕ} (F : MvPolynomial (Fin n) K) (x y z : Fin n → K) :
    polar F x y z = ∑ i, ∑ j, ∑ k,
      eval 0 (pderiv i (pderiv j (pderiv k F))) / 6 * (x i * (y j * z k)) := by
  simp [polar, LinearMap.sum_apply]

theorem polar_sym {n : ℕ} (F : MvPolynomial (Fin n) K) : Sym (polar F) := by
  constructor
  · intro x y z
    rw [polar_apply, polar_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [pderiv_comm]; ring
  · intro x y z
    rw [polar_apply, polar_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [pderiv_comm k j]; ring

variable [CharZero K] {n : ℕ} {F : MvPolynomial (Fin n) K}

/-- The second partial derivatives of `F`. -/
theorem second (hF : F.IsHomogeneous 3) (x v w : Fin n → K) :
    ∑ j, ∑ k, eval x (pderiv j (pderiv k F)) * (v j * w k) = 6 * polar F x v w := by
  have h : ∀ j k, eval x (pderiv j (pderiv k F)) =
      ∑ i, x i * eval 0 (pderiv i (pderiv j (pderiv k F))) := by
    intro j k
    have h1 : (pderiv j (pderiv k F)).IsHomogeneous 1 := (hF.pderiv).pderiv
    have := euler h1 x
    rw [Nat.cast_one, one_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_const h1.pderiv x]
  simp_rw [polar_apply, h, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The first partial derivatives of `F`. -/
theorem first (hF : F.IsHomogeneous 3) (x v : Fin n → K) :
    ∑ k, eval x (pderiv k F) * v k = 3 * polar F x x v := by
  have h : ∀ k, 2 * eval x (pderiv k F) = ∑ j, x j * eval x (pderiv j (pderiv k F)) := by
    intro k
    rw [euler hF.pderiv x]; norm_num
  have h2 := second hF x x v
  rw [Finset.sum_comm] at h2
  have : 2 * ∑ k, eval x (pderiv k F) * v k = 6 * polar F x x v := by
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  linear_combination this / 2

/-- The form itself. -/
theorem eval_eq (hF : F.IsHomogeneous 3) (x : Fin n → K) : eval x F = polar F x x x := by
  have h := euler hF x
  have h1 := first hF x x
  have : ∑ k, eval x (pderiv k F) * x k = ∑ k, x k * eval x (pderiv k F) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [this, h] at h1
  push_cast at h1
  linear_combination h1 / 3

/-- Smoothness in terms of the trilinear map. -/
theorem smooth_iff (hF : F.IsHomogeneous 3) :
    Smooth F ↔ ∀ x, (∀ v, polar F x x v = 0) → x = 0 := by
  refine forall_congr' fun x => imp_congr_left ⟨fun h v => ?_, fun h i => ?_⟩
  · have := first hF x v
    simp only [h, zero_mul, Finset.sum_const_zero] at this
    simpa using this.symm
  · have := first hF x (Pi.single i 1)
    rw [h] at this
    simpa [Pi.single_apply] using this

theorem mem_tangent_iff (hF : F.IsHomogeneous 3) (p x : Fin n → K) :
    x ∈ tangent F p ↔ polar F p p x = 0 := by
  rw [mem_tangent, first hF]; simp

theorem zeroOn_iff (hF : F.IsHomogeneous 3) (L : Submodule K (Fin n → K)) :
    ZeroOn F L ↔ ∀ x ∈ L, polar F x x x = 0 := by
  simp only [ZeroOn, eval_eq hF]

end Arche.Lessons.ClassicalVarieties.CubicForms
