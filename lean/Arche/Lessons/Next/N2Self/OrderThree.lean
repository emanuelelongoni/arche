import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# An automorphism of order three that fixes only the identity
-/

namespace Arche.Lessons.Next.N2Self.OrderThree

/-! ## Parts (a) and (b) -/

section General

variable {G : Type*} [Group G]

/-- The cited theorem, part 1: if `f` fixes only `1`, every element is `a⁻¹ f(a)` for some `a`. -/
theorem exists_quotient [Finite G] (f : MulAut G) (fix : ∀ x, f x = x → x = 1) (x : G) :
    ∃ a : G, x = a⁻¹ * f a := by
  have inj : Function.Injective fun a : G => a⁻¹ * f a := by
    intro a b hab
    have h : b * a⁻¹ = f b * (f a)⁻¹ := by
      calc b * a⁻¹ = b * (a⁻¹ * f a) * (f a)⁻¹ := by group
        _ = b * (b⁻¹ * f b) * (f a)⁻¹ := by rw [show a⁻¹ * f a = b⁻¹ * f b from hab]
        _ = f b * (f a)⁻¹ := by group
    have h1 : b * a⁻¹ = 1 := fix _ (by rw [map_mul, map_inv, ← h])
    exact (mul_inv_eq_one.mp h1).symm
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective inj x
  exact ⟨a, ha.symm⟩

/-- Step 1. The product of the three images is the identity. -/
theorem step1 [Finite G] (f : MulAut G) (cube : ∀ x, f (f (f x)) = x)
    (fix : ∀ x, f x = x → x = 1) (x : G) : x * f x * f (f x) = 1 := by
  obtain ⟨a, rfl⟩ := exists_quotient f fix x
  calc a⁻¹ * f a * f (a⁻¹ * f a) * f (f (a⁻¹ * f a))
      = a⁻¹ * f a * ((f a)⁻¹ * f (f a)) * ((f (f a))⁻¹ * f (f (f a))) := by
        simp only [map_mul, map_inv]
    _ = a⁻¹ * f (f (f a)) := by group
    _ = 1 := by rw [cube, inv_mul_cancel]

/-- Step 2. `x` and `f(x)` commute. -/
theorem step2 [Finite G] (f : MulAut G) (cube : ∀ x, f (f (f x)) = x)
    (fix : ∀ x, f x = x → x = 1) (x : G) : x * f x = f x * x := by
  -- `f²` has cube the identity and fixes only `1`
  have sq (y : G) : (f * f) y = f (f y) := rfl
  have cube' (y : G) : (f * f) ((f * f) ((f * f) y)) = y := by
    simp only [sq, cube]
  have fix' (y : G) (hy : (f * f) y = y) : y = 1 := by
    have h : f (f (f y)) = f y := congrArg f hy
    rw [cube] at h
    exact fix y h.symm
  -- Step 1 for `f²`, with `f⁴ = f`
  have h2 : x * f (f x) * f x = 1 := by
    have h := step1 (f * f) cube' fix' x
    simpa only [sq, cube] using h
  have h1 := step1 f cube fix x
  have e1 : f x * f (f x) = x⁻¹ := (inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact h1)).symm
  have e2 : f (f x) * f x = x⁻¹ := (inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact h2)).symm
  -- apply `f⁻¹`
  apply f.injective
  rw [map_mul, map_mul, e1, e2]

end General

/-! ## Part (c) -/

/-- The field with seven elements. -/
abbrev F := ZMod 7

/-- The matrix `[x, y, z]`. -/
def mat (x y z : F) : Matrix (Fin 3) (Fin 3) F := !![1, x, z; 0, 1, y; 0, 0, 1]

/-- The product of two of the matrices. -/
theorem mat_mul (x y z x' y' z' : F) :
    mat x y z * mat x' y' z' = mat (x + x') (y + y') (z + z' + x * y') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem mat_one : mat 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

theorem mat_det (x y z : F) : (mat x y z).det = 1 := by
  simp [mat, Matrix.det_fin_three]

theorem mat_inj {x y z x' y' z' : F} (h : mat x y z = mat x' y' z') :
    x = x' ∧ y = y' ∧ z = z' :=
  ⟨by simpa [mat] using congrFun (congrFun h 0) 1, by simpa [mat] using congrFun (congrFun h 1) 2,
    by simpa [mat] using congrFun (congrFun h 0) 2⟩

/-- The matrix `[x, y, z]` as a matrix with determinant `1`. -/
def smat (x y z : F) : Matrix.SpecialLinearGroup (Fin 3) F := ⟨mat x y z, mat_det x y z⟩

theorem smat_coe (x y z : F) : (smat x y z : Matrix (Fin 3) (Fin 3) F) = mat x y z := rfl

/-- The group of the matrices `[x, y, z]`, inside the group of the matrices with determinant `1`. -/
def U : Subgroup (Matrix.SpecialLinearGroup (Fin 3) F) where
  carrier := {A | ∃ x y z : F, (A : Matrix (Fin 3) (Fin 3) F) = mat x y z}
  one_mem' := ⟨0, 0, 0, by rw [mat_one]; rfl⟩
  mul_mem' := by
    rintro A B ⟨x, y, z, hA⟩ ⟨x', y', z', hB⟩
    exact ⟨_, _, _, by rw [Matrix.SpecialLinearGroup.coe_mul, hA, hB, mat_mul]⟩
  inv_mem' := by
    rintro A ⟨x, y, z, hA⟩
    refine ⟨-x, -y, -z + x * y, ?_⟩
    have h : A * smat (-x) (-y) (-z + x * y) = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, hA, Matrix.SpecialLinearGroup.coe_one, ← mat_one, smat_coe,
        mat_mul]
      congr 1 <;> ring
    rw [inv_eq_of_mul_eq_one_right h, smat_coe]

/-- The matrix `[x, y, z]` as an element of the group. -/
def el (x y z : F) : U := ⟨smat x y z, x, y, z, rfl⟩

theorem el_surj (A : U) : ∃ x y z : F, A = el x y z := by
  obtain ⟨A, x, y, z, h⟩ := A
  exact ⟨x, y, z, Subtype.ext (Subtype.ext h)⟩

theorem el_inj {x y z x' y' z' : F} (h : el x y z = el x' y' z') : x = x' ∧ y = y' ∧ z = z' :=
  mat_inj (congrArg (fun A : U => (A.1 : Matrix (Fin 3) (Fin 3) F)) h)

theorem el_mul (x y z x' y' z' : F) :
    el x y z * el x' y' z' = el (x + x') (y + y') (z + z' + x * y') :=
  Subtype.ext (Subtype.ext (mat_mul x y z x' y' z'))

theorem el_one : el 0 0 0 = 1 := Subtype.ext (Subtype.ext mat_one)

/-- The entries of an element of the group. -/
def entry (A : U) (i j : Fin 3) : F := (A.1 : Matrix (Fin 3) (Fin 3) F) i j

/-- The map `[x, y, z] ↦ [ax, by, cz]`. -/
def scale (a b c : F) (A : U) : U := el (a * entry A 0 1) (b * entry A 1 2) (c * entry A 0 2)

theorem scale_el (a b c x y z : F) : scale a b c (el x y z) = el (a * x) (b * y) (c * z) := by
  simp [scale, entry, el, smat_coe, mat]

theorem scale_scale {a b c a' b' c' : F} (ha : a' * a = 1) (hb : b' * b = 1) (hc : c' * c = 1)
    (A : U) : scale a' b' c' (scale a b c A) = A := by
  obtain ⟨x, y, z, rfl⟩ := el_surj A
  rw [scale_el, scale_el, ← mul_assoc, ← mul_assoc, ← mul_assoc, ha, hb, hc, one_mul, one_mul, one_mul]

/-- The automorphism `[x, y, z] ↦ [2x, 2y, 4z]`. It respects the product because `(2x)(2y') = 4xy'`. -/
def f : MulAut U where
  toFun := scale 2 2 4
  invFun := scale 4 4 2
  left_inv := scale_scale (by decide) (by decide) (by decide)
  right_inv := scale_scale (by decide) (by decide) (by decide)
  map_mul' A B := by
    obtain ⟨x, y, z, rfl⟩ := el_surj A
    obtain ⟨x', y', z', rfl⟩ := el_surj B
    rw [el_mul, scale_el, scale_el, scale_el, el_mul]
    congr 1 <;> ring

theorem f_el (x y z : F) : f (el x y z) = el (2 * x) (2 * y) (4 * z) := scale_el 2 2 4 x y z

/-- Applied three times, `f` multiplies the entries by `8`, `8` and `64`, which are `1` modulo `7`. -/
theorem f_cube (A : U) : f (f (f A)) = A := by
  obtain ⟨x, y, z, rfl⟩ := el_surj A
  rw [f_el, f_el, f_el]
  have h8 : (8 : F) = 1 := by decide
  have h64 : (64 : F) = 1 := by decide
  have e (t : F) : 2 * (2 * (2 * t)) = t := by linear_combination t * h8
  have e' (t : F) : 4 * (4 * (4 * t)) = t := by linear_combination t * h64
  rw [e, e, e']

/-- A fixed matrix has `x = 2x`, `y = 2y` and `z = 4z`, so its entries are `0`. -/
theorem f_fix (A : U) (h : f A = A) : A = 1 := by
  obtain ⟨x, y, z, rfl⟩ := el_surj A
  rw [f_el] at h
  obtain ⟨hx, hy, hz⟩ := el_inj h
  have hx' : x = 0 := by linear_combination hx
  have hy' : y = 0 := by linear_combination hy
  have h3 : (3 : F) * z = 0 := by linear_combination hz
  have three : (3 : F) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hz' : z = 0 := (mul_eq_zero.mp h3).resolve_left three
  rw [hx', hy', hz', el_one]

/-- The two products of the solution. -/
theorem products : el 1 0 0 * el 0 1 0 = el 1 1 1 ∧ el 0 1 0 * el 1 0 0 = el 1 1 0 := by
  constructor <;> rw [el_mul] <;> congr 1

theorem not_abelian : ¬ ∀ A B : U, A * B = B * A := by
  intro h
  have e := h (el 1 0 0) (el 0 1 0)
  rw [products.1, products.2] at e
  exact absurd (el_inj e).2.2 (by decide)

/-- The group has `7³` elements. -/
theorem card_U : Nat.card U = 7 ^ 3 := by
  let e : F × F × F ≃ U :=
    Equiv.ofBijective (fun p => el p.1 p.2.1 p.2.2)
      ⟨fun p q h => by
        obtain ⟨h1, h2, h3⟩ := el_inj h
        exact Prod.ext h1 (Prod.ext h2 h3),
      fun A => by
        obtain ⟨x, y, z, h⟩ := el_surj A
        exact ⟨(x, y, z), h.symm⟩⟩
  rw [← Nat.card_congr e]
  simp

/-- Certifies `x.grp.self.order-three.solution`. Let `f` be an automorphism of a finite group with
`f(f(f(x))) = x` that fixes only the identity. (a) `x f(x) f(f(x)) = 1` for all `x`. (b) `x` and `f(x)`
commute. (c) The group need not be abelian: the matrices `[x, y, z]` over the field with seven elements
form a group with `7³` elements that is not abelian, and `[x, y, z] ↦ [2x, 2y, 4z]` is an automorphism of
it with the two properties. -/
theorem solution :
    (∀ (G : Type*) [Group G] [Finite G] (f : MulAut G), (∀ x, f (f (f x)) = x) →
      (∀ x, f x = x → x = 1) →
        (∀ x, x * f x * f (f x) = 1) ∧ ∀ x, x * f x = f x * x) ∧
    ∃ (U : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod 7))) (f : MulAut U),
      (∀ A : Matrix.SpecialLinearGroup (Fin 3) (ZMod 7), A ∈ U ↔
        ∃ x y z : ZMod 7, (A : Matrix (Fin 3) (Fin 3) (ZMod 7)) = !![1, x, z; 0, 1, y; 0, 0, 1]) ∧
      (∀ (A : U) (x y z : ZMod 7),
        (A.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = !![1, x, z; 0, 1, y; 0, 0, 1] →
        ((f A).1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = !![1, 2 * x, 4 * z; 0, 1, 2 * y; 0, 0, 1]) ∧
      (∀ A, f (f (f A)) = A) ∧ (∀ A, f A = A → A = 1) ∧
      (¬ ∀ A B : U, A * B = B * A) ∧ Nat.card U = 7 ^ 3 := by
  refine ⟨fun G _ _ f cube fix => ⟨step1 f cube fix, step2 f cube fix⟩, U, f, fun A => Iff.rfl, ?_,
    f_cube, f_fix, not_abelian, card_U⟩
  intro A x y z h
  have hA : A = el x y z := Subtype.ext (Subtype.ext h)
  rw [hA, f_el]
  rfl

end Arche.Lessons.Next.N2Self.OrderThree
