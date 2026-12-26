import Arche.Lessons.GroupProofs.ProductsSemidirect2.Shared
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
The isometries of `ℝⁿ`. An isometry is any map that preserves distances. `O n` is the group of the
real matrices `A` with `Aᵀ A = 1`, and `act A x` is the product of the matrix `A` and the column `x`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect2.EuclideanIsometries

open scoped RealInnerProductSpace Matrix
open Multiplicative

variable {n : ℕ}

/-- `ℝⁿ` with the standard inner product. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `O(n)`. -/
abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

theorem mem_O {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Aᵀ * A = 1 :=
  Matrix.mem_unitaryGroup_iff'.trans (by rw [Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial])

/-- The linear map `x ↦ A x`. -/
def act (A : Matrix (Fin n) (Fin n) ℝ) : V n →ₗ[ℝ] V n where
  toFun x := WithLp.toLp 2 (A *ᵥ x.ofLp)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    exact Matrix.mulVec_add A x.ofLp y.ofLp
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective
    exact Matrix.mulVec_smul A c x.ofLp

theorem act_mul (A B : Matrix (Fin n) (Fin n) ℝ) (x : V n) : act (A * B) x = act A (act B x) :=
  congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec x.ofLp A B).symm

theorem act_one (x : V n) : act 1 x = x := congrArg (WithLp.toLp 2) (Matrix.one_mulVec x.ofLp)

theorem act_injective {A B : Matrix (Fin n) (Fin n) ℝ} (h : ∀ x : V n, act A x = act B x) :
    A = B :=
  Matrix.ext_of_mulVec_single fun i => congrArg WithLp.ofLp (h (WithLp.toLp 2 (Pi.single i 1)))

theorem inner_eq (x y : V n) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- `⟨A x, A y⟩ = xᵀ (Aᵀ A) y`. -/
theorem inner_act (A : Matrix (Fin n) (Fin n) ℝ) (x y : V n) :
    ⟪act A x, act A y⟫ = x.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ y.ofLp) := by
  rw [inner_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

/-- Maps of the stated form are isometries. -/
theorem isometry_of_orthogonal (A : O n) (b : V n) : Isometry fun x => act A.1 x + b := by
  have len (u : V n) : ‖act A.1 u‖ = ‖u‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_act, mem_O.1 A.2, Matrix.one_mulVec,
      inner_eq]
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub, len]

section Part1

variable {f : V n → V n} (hf : Isometry f)
include hf

/-- Steps 1 and 2: `g(x) = f(x) - f(0)` preserves lengths, hence inner products. -/
theorem inner_preserved (x y : V n) : ⟪f x - f 0, f y - f 0⟫ = ⟪x, y⟫ := by
  have len (x : V n) : ‖f x - f 0‖ = ‖x‖ := by rw [← dist_eq_norm, hf.dist_eq, dist_zero_right]
  have diff : ‖(f x - f 0) - (f y - f 0)‖ = ‖x - y‖ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hf.dist_eq, dist_eq_norm]
  have h1 := norm_sub_sq_real (f x - f 0) (f y - f 0)
  have h2 := norm_sub_sq_real x y
  rw [diff, len, len] at h1
  linarith

/-- Step 3: `g(cx + dy) = c g(x) + d g(y)`, because the difference has the length of
`cx + dy - cx - dy`. -/
theorem linear (x y : V n) (c d : ℝ) :
    f (c • x + d • y) - f 0 = c • (f x - f 0) + d • (f y - f 0) := by
  have expand (g : V n → V n) (key : ∀ x y, ⟪g x, g y⟫ = ⟪x, y⟫) :
      g (c • x + d • y) = c • g x + d • g y := by
    generalize hz : c • x + d • y = z
    have sq : ⟪g z - (c • g x + d • g y), g z - (c • g x + d • g y)⟫ =
        ⟪z - (c • x + d • y), z - (c • x + d • y)⟫ := by
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, key]
    rw [hz, sub_self z, inner_zero_left, inner_self_eq_zero] at sq
    exact sub_eq_zero.1 sq
  exact expand (fun x => f x - f 0) (inner_preserved hf)

/-- Step 4: the matrix of `g` is orthogonal. -/
theorem exists_matrix : ∃ A : O n, ∀ x, f x = act A.1 x + f 0 := by
  let g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x => (f (WithLp.toLp 2 x) - f 0).ofLp
      map_add' := fun x y => by
        have := linear hf (WithLp.toLp 2 x) (WithLp.toLp 2 y) 1 1
        simp only [one_smul] at this
        exact congrArg WithLp.ofLp this
      map_smul' := fun c x => by
        have := linear hf (WithLp.toLp 2 x) 0 c 0
        simp only [zero_smul, add_zero] at this
        exact congrArg WithLp.ofLp this }
  let A := LinearMap.toMatrix' g
  have hA (x : V n) : act A x = f x - f 0 :=
    congrArg (WithLp.toLp 2) (LinearMap.toMatrix'_mulVec g x.ofLp)
  refine ⟨⟨A, mem_O.2 (Matrix.ext fun i j => ?_)⟩, fun x => ?_⟩
  · have := inner_preserved hf (WithLp.toLp 2 (Pi.single i 1)) (WithLp.toLp 2 (Pi.single j 1))
    rw [← hA, ← hA, inner_act, inner_eq] at this
    change Pi.single i 1 ⬝ᵥ ((Aᵀ * A) *ᵥ Pi.single j 1) = Pi.single i 1 ⬝ᵥ Pi.single j 1 at this
    rw [Matrix.mulVec_single_one, single_one_dotProduct, single_one_dotProduct] at this
    rw [Matrix.one_apply, ← Pi.single_apply]
    exact this
  · change f x = act A x + f 0
    rw [hA, sub_add_cancel]

/-- The pair `(A, b)` is unique. -/
theorem existsUnique_pair : ∃! p : O n × V n, ∀ x, f x = act p.1.1 x + p.2 := by
  obtain ⟨A, hA⟩ := exists_matrix hf
  refine ⟨(A, f 0), hA, ?_⟩
  rintro ⟨B, b⟩ hB
  have hb : f 0 = b := by rw [hB 0, map_zero, zero_add]
  refine Prod.ext (Subtype.ext (act_injective fun x => ?_)) hb.symm
  have := (hB x).symm.trans (hA x)
  rw [hb] at this
  exact add_right_cancel this

end Part1

/-- The bijection `x ↦ A x + b`, with inverse `x ↦ A⁻¹ x - A⁻¹ b`. -/
def motion (A : O n) (b : V n) : Equiv.Perm (V n) where
  toFun x := act A.1 x + b
  invFun x := act (A⁻¹).1 x - act (A⁻¹).1 b
  left_inv x := by
    have h : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    change act (A⁻¹).1 (act A.1 x + b) - act (A⁻¹).1 b = x
    rw [map_add, add_sub_cancel_right, ← act_mul, h, act_one]
  right_inv x := by
    have h : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
    change act A.1 (act (A⁻¹).1 x - act (A⁻¹).1 b) + b = x
    rw [← map_sub, ← act_mul, h, act_one, sub_add_cancel]

theorem motion_mul (A C : O n) (b d : V n) :
    motion A b * motion C d = motion (A * C) (act A.1 d + b) := by
  ext1 x
  change act A.1 (act C.1 x + d) + b = act (A.1 * C.1) x + (act A.1 d + b)
  rw [map_add, act_mul, add_assoc]

theorem motion_one : motion (1 : O n) 0 = 1 := by
  ext1 x
  exact (add_zero _).trans (act_one x)

theorem motion_injective {A C : O n} {b d : V n} (h : motion A b = motion C d) : A = C ∧ b = d := by
  obtain ⟨_, _, u⟩ := existsUnique_pair (isometry_of_orthogonal A b)
  have := (u (A, b) fun _ => rfl).trans (u (C, d) fun x => Equiv.congr_fun h x).symm
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem exists_motion {p : Equiv.Perm (V n)} (hp : Isometry p) : ∃ A b, p = motion A b := by
  obtain ⟨A, hA⟩ := exists_matrix hp
  exact ⟨A, p 0, Equiv.ext hA⟩

variable (n) in
/-- `E(n)`: the isometries, as a group of bijections of `ℝⁿ`. -/
def E : Subgroup (Equiv.Perm (V n)) where
  carrier := {p | Isometry p}
  one_mem' := isometry_id
  mul_mem' {p q} hp hq := by
    obtain ⟨A, b, rfl⟩ := exists_motion hp
    obtain ⟨C, d, rfl⟩ := exists_motion hq
    rw [motion_mul]; exact isometry_of_orthogonal _ _
  inv_mem' {p} hp := by
    obtain ⟨A, b, rfl⟩ := exists_motion hp
    have : (motion A b)⁻¹ = motion A⁻¹ (-act (A⁻¹).1 b) :=
      Equiv.ext fun x => sub_eq_add_neg _ _
    change Isometry ⇑(motion A b)⁻¹
    rw [this]; exact isometry_of_orthogonal _ _

theorem bijective_of_isometry {f : V n → V n} (hf : Isometry f) :
    Function.Bijective f ∧ ∃ p ∈ E n, ⇑p = f := by
  obtain ⟨A, hA⟩ := exists_matrix hf
  have e : ⇑(motion A (f 0)) = f := by
    funext x
    exact (hA x).symm
  refine ⟨?_, motion A (f 0), isometry_of_orthogonal A (f 0), e⟩
  rw [← e]
  exact (motion A (f 0)).bijective

/-- The action of `O(n)` on `ℝⁿ` by `b ↦ A b`. -/
def action (n : ℕ) : O n →* MulAut (Multiplicative (V n)) where
  toFun A :=
    { toFun := fun b => ofAdd (act A.1 b.toAdd)
      invFun := fun b => ofAdd (act (A⁻¹).1 b.toAdd)
      left_inv := fun b => toAdd.injective (by
        have h : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
        change act (A⁻¹).1 (act A.1 b.toAdd) = b.toAdd
        rw [← act_mul, h, act_one])
      right_inv := fun b => toAdd.injective (by
        have h : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
        change act A.1 (act (A⁻¹).1 b.toAdd) = b.toAdd
        rw [← act_mul, h, act_one])
      map_mul' := fun b d => congrArg ofAdd (map_add (act A.1) b.toAdd d.toAdd) }
  map_one' := MulEquiv.ext fun b => congrArg ofAdd (act_one b.toAdd)
  map_mul' A C := MulEquiv.ext fun b => congrArg ofAdd (act_mul A.1 C.1 b.toAdd)

/-- `(b, A) ↦ (x ↦ A x + b)`, a homomorphism. -/
def toMotion (n : ℕ) : Multiplicative (V n) ⋊[action n] O n →* Equiv.Perm (V n) where
  toFun u := motion u.right u.left.toAdd
  map_one' := motion_one
  map_mul' u w := by
    rw [motion_mul, add_comm]
    rfl

theorem toMotion_bijective (n : ℕ) :
    Function.Bijective ((toMotion n).codRestrict (E n) fun _ => isometry_of_orthogonal _ _) := by
  constructor
  · intro u w h
    obtain ⟨hA, hb⟩ := motion_injective (congrArg Subtype.val h)
    exact SemidirectProduct.ext (toAdd.injective hb) hA
  · rintro ⟨p, hp⟩
    obtain ⟨A, b, rfl⟩ := exists_motion hp
    exact ⟨⟨ofAdd b, A⟩, rfl⟩

/-- The isomorphism `ℝⁿ ⋊ O(n) → E(n)`. -/
noncomputable def coordinates (n : ℕ) : Multiplicative (V n) ⋊[action n] O n ≃* E n :=
  MulEquiv.ofBijective _ (toMotion_bijective n)

theorem coordinates_apply (u : Multiplicative (V n) ⋊[action n] O n) (x : V n) :
    (coordinates n u).1 x = act u.right.1 x + u.left.toAdd := rfl

/-- `b ↦ t_b`. -/
noncomputable def translation (n : ℕ) : Multiplicative (V n) →* E n :=
  (coordinates n).toMonoidHom.comp SemidirectProduct.inl

/-- `A ↦ (x ↦ A x)`. -/
noncomputable def rotation (n : ℕ) : O n →* E n :=
  (coordinates n).toMonoidHom.comp SemidirectProduct.inr

theorem translation_apply (b x : V n) : (translation n (ofAdd b)).1 x = x + b :=
  congrArg (· + b) (act_one x)

theorem rotation_apply (A : O n) (x : V n) : (rotation n A).1 x = act A.1 x := add_zero _

theorem translation_eq (b : Multiplicative (V n)) :
    translation n b = coordinates n (SemidirectProduct.inl b) := rfl

theorem rotation_eq (A : O n) : rotation n A = coordinates n (SemidirectProduct.inr A) := rfl

attribute [irreducible] coordinates

/-- `x ↦ A x + b` goes to `A`. -/
noncomputable def linearPart (n : ℕ) : E n →* O n :=
  SemidirectProduct.rightHom.comp (coordinates n).symm.toMonoidHom

theorem linearPart_coordinates (u : Multiplicative (V n) ⋊[action n] O n) :
    linearPart n (coordinates n u) = u.right :=
  congrArg SemidirectProduct.right ((coordinates n).symm_apply_apply u)

/-- An isometry `x ↦ A x + b` fixes `0` exactly when `b = 0`. -/
theorem fixes_zero_iff (g : E n) : g.1 0 = 0 ↔ g ∈ (rotation n).range := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := (coordinates n).surjective g
    rw [coordinates_apply, map_zero, zero_add] at h
    have left : (1 : Multiplicative (V n)) = u.left := toAdd.injective h.symm
    refine ⟨u.right, ?_⟩
    rw [rotation_eq]
    exact congrArg (coordinates n) (SemidirectProduct.ext left rfl)
  · rintro ⟨A, rfl⟩
    rw [rotation_apply, map_zero]

theorem translation_injective (n : ℕ) : Function.Injective (translation n) := by
  intro b d h
  exact SemidirectProduct.inl_injective ((coordinates n).injective h)

theorem rotation_injective (n : ℕ) : Function.Injective (rotation n) := by
  intro A C h
  exact SemidirectProduct.inr_injective ((coordinates n).injective h)

/-- `A ∘ t_b ∘ A⁻¹ = t_{Ab}`. -/
theorem conj_translation (A : O n) (b : V n) :
    rotation n A * translation n (ofAdd b) * (rotation n A)⁻¹ = translation n (ofAdd (act A.1 b)) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (Equiv.ext fun x => ?_)
  change (rotation n A).1 ((translation n (ofAdd b)).1 x) =
    (translation n (ofAdd (act A.1 b))).1 ((rotation n A).1 x)
  rw [rotation_apply, translation_apply, translation_apply, rotation_apply, map_add]

theorem ker_linearPart (n : ℕ) : (linearPart n).ker = (translation n).range := by
  ext g
  obtain ⟨u, rfl⟩ := (coordinates n).surjective g
  rw [MonoidHom.mem_ker, linearPart_coordinates]
  constructor
  · intro h
    refine ⟨u.left, ?_⟩
    rw [translation_eq]
    exact congrArg (coordinates n) (SemidirectProduct.ext rfl h.symm)
  · rintro ⟨b, h⟩
    rw [translation_eq] at h
    rw [← (coordinates n).injective h, SemidirectProduct.right_inl]

theorem linearPart_apply (g : E n) (x : V n) : g.1 x = act (linearPart n g).1 x + g.1 0 := by
  obtain ⟨u, rfl⟩ := (coordinates n).surjective g
  rw [linearPart_coordinates, coordinates_apply, coordinates_apply, map_zero, zero_add]

theorem linearPart_surjective (n : ℕ) : Function.Surjective (linearPart n) := fun A =>
  ⟨coordinates n (SemidirectProduct.inr A), linearPart_coordinates _⟩

theorem mem_E_iff_affine (p : Equiv.Perm (V n)) : p ∈ E n ↔
    ∃ (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (b : V n),
      (∀ x, p x = act M.1 x + b) ∧ M.1ᵀ * M.1 = 1 := by
  constructor
  · intro hp
    obtain ⟨A, b, rfl⟩ := exists_motion hp
    exact ⟨⟨A.1, (A⁻¹).1, congrArg Subtype.val (mul_inv_cancel A),
      congrArg Subtype.val (inv_mul_cancel A)⟩, b, fun _ => rfl, mem_O.1 A.2⟩
  · rintro ⟨M, b, h, hM⟩
    have : ⇑p = fun x => act M.1 x + b := funext h
    change Isometry ⇑p
    rw [this]
    exact isometry_of_orthogonal ⟨M.1, mem_O.2 hM⟩ b

variable (n) in
/-- The three parts of `grp.products.euclidean-group`. The statement holds for `n = 0` as well. -/
structure Statement : Prop where
  /-- Part 1. -/
  existsUnique : ∀ f : V n → V n, Isometry f → ∃! p : O n × V n, ∀ x, f x = act p.1.1 x + p.2
  offset : ∀ (f : V n → V n) (A : O n) (b : V n), (∀ x, f x = act A.1 x + b) → b = f 0
  converse : ∀ (A : O n) (b : V n), Isometry fun x => act A.1 x + b
  /-- Part 2: every isometry is a bijection and so an element of the group `E(n)`, whose elements are
  the bijective isometries. -/
  bijective : ∀ f : V n → V n, Isometry f → Function.Bijective f ∧ ∃ p ∈ E n, ⇑p = f
  mem_E : ∀ p : Equiv.Perm (V n), p ∈ E n ↔ Isometry p
  /-- Part 3: the translations. -/
  translation_apply : ∀ b x : V n, (translation n (ofAdd b)).1 x = x + b
  translation_injective : Function.Injective (translation n)
  translation_normal : (translation n).range.Normal
  /-- The isometries that fix `0`. -/
  rotation_apply : ∀ (A : O n) (x : V n), (rotation n A).1 x = act A.1 x
  rotation_injective : Function.Injective (rotation n)
  stabiliser : ∀ g : E n, g.1 0 = 0 ↔ g ∈ (rotation n).range
  /-- `E(n) = T ⋊ O(n)`: every element is a product in exactly one way. -/
  complement : (translation n).range.IsComplement' (rotation n).range
  conj : ∀ (A : O n) (b : V n),
    rotation n A * translation n (ofAdd b) * (rotation n A)⁻¹ = translation n (ofAdd (act A.1 b))
  /-- `E(n) ≅ ℝⁿ ⋊ O(n)`, with the action `b ↦ A b`. -/
  action_apply : ∀ (A : O n) (b : V n), action n A (ofAdd b) = ofAdd (act A.1 b)
  coordinates : ∃ e : Multiplicative (V n) ⋊[action n] O n ≃* E n,
    ∀ u x, (e u).1 x = act u.right.1 x + u.left.toAdd
  /-- The linear part. -/
  linearPart : ∃ l : E n →* O n, Function.Surjective l ∧ l.ker = (translation n).range ∧
    ∀ (g : E n) (x : V n), g.1 x = act (l g).1 x + g.1 0
  /-- `E(n)` in the group of the affine maps `x ↦ M x + b` with `M` invertible. -/
  affine : ∀ p : Equiv.Perm (V n), p ∈ E n ↔
    ∃ (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (b : V n),
      (∀ x, p x = act M.1 x + b) ∧ M.1ᵀ * M.1 = 1

/-- Certifies `grp.products.euclidean-group.proof-subtract-the-image-of-the-origin`. -/
theorem subtractTheImageOfTheOrigin (n : ℕ) : Statement n where
  existsUnique _ hf := existsUnique_pair hf
  offset f A b h := by rw [h 0, map_zero, zero_add]
  converse := isometry_of_orthogonal
  bijective f hf := bijective_of_isometry hf
  mem_E _ := Iff.rfl
  translation_apply := translation_apply
  translation_injective := translation_injective n
  translation_normal := (Shared.transport (EuclideanIsometries.coordinates n)).1
  rotation_apply := rotation_apply
  rotation_injective := rotation_injective n
  stabiliser := fixes_zero_iff
  complement := (Shared.transport (EuclideanIsometries.coordinates n)).2
  conj := conj_translation
  action_apply _ _ := rfl
  coordinates := ⟨EuclideanIsometries.coordinates n, coordinates_apply⟩
  linearPart := ⟨EuclideanIsometries.linearPart n, linearPart_surjective n, ker_linearPart n,
    linearPart_apply⟩
  affine := mem_E_iff_affine

end Arche.Lessons.GroupProofs.ProductsSemidirect2.EuclideanIsometries
