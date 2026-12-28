import Arche.Lessons.LowDegree.BaerSum
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.GroupWithZero.Action.Basic

set_option autoImplicit false

/-! The group of a cocycle: expand both bracketings of a product of three pairs. Only the notions
of extension, section, factor set (`factor`), given action (`Acts`) and normalised cocycle (`Z2`)
are taken from earlier files; the group and the extension are built here. -/

namespace Arche.Lessons.GroupProofs.ExtensionsCohomology2.GroupFromCocycle

open Arche.Sections Arche.Lessons.LowDegree.BaerSum Multiplicative

variable {Q A : Type*} [Group Q] [AddCommGroup A] [DistribMulAction Q A]

/-- `(a, x)(b, y) = (a + x • b + f(x, y), xy)`, for any function `f`. -/
def product (f : Q → Q → A) (u v : A × Q) : A × Q :=
  (u.1 + u.2 • v.1 + f u.2 v.2, u.2 * v.2)

theorem bracket_left (f : Q → Q → A) (a b c : A) (x y z : Q) :
    product f (product f (a, x) (b, y)) (c, z) =
      (a + x • b + (x * y) • c + (f x y + f (x * y) z), x * y * z) := by
  refine Prod.ext ?_ rfl
  change a + x • b + f x y + (x * y) • c + f (x * y) z = _
  abel_nf

theorem bracket_right (f : Q → Q → A) (a b c : A) (x y z : Q) :
    product f (a, x) (product f (b, y) (c, z)) =
      (a + x • b + (x * y) • c + (x • f y z + f x (y * z)), x * y * z) := by
  refine Prod.ext ?_ (mul_assoc x y z).symm
  change a + x • (b + y • c + f y z) + f x (y * z) = _
  rw [smul_add, smul_add, smul_smul]
  abel_nf

/-- Item 1. -/
theorem associative_iff (f : Q → Q → A) :
    (∀ u v w, product f (product f u v) w = product f u (product f v w)) ↔
      ∀ x y z, x • f y z + f x (y * z) = f x y + f (x * y) z := by
  constructor
  · intro h x y z
    have := h (0, x) (0, y) (0, z)
    rw [bracket_left, bracket_right] at this
    exact (add_left_cancel (congrArg Prod.fst this)).symm
  · rintro h ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    rw [bracket_left, bracket_right, h]

/-- The set `A × Q` with the product of the cocycle `f`. -/
def Middle (_ : Z2 Q A) := A × Q

variable (f : Z2 Q A)

/-- The cocycle identity at `(x, x⁻¹, x)`. -/
theorem inverse_identity (x : Q) : x • f.1 x⁻¹ x = f.1 x x⁻¹ := by
  have h := f.2.2 x x⁻¹ x
  rwa [inv_mul_cancel, mul_inv_cancel, (f.2.1 _).1, (f.2.1 _).2, add_zero, add_zero] at h

/-- Item 2: the group `G_f`. -/
instance : Group (Middle f) where
  mul u v := product f.1 u v
  one := ((0 : A), (1 : Q))
  inv u := (-(u.2⁻¹ • u.1) - f.1 u.2⁻¹ u.2, u.2⁻¹)
  mul_assoc := (associative_iff f.1).2 f.2.2
  one_mul u := Prod.ext (by
    change 0 + (1 : Q) • u.1 + f.1 1 u.2 = u.1
    rw [(f.2.1 _).1, one_smul, zero_add, add_zero]) (one_mul u.2)
  mul_one u := Prod.ext (by
    change u.1 + u.2 • (0 : A) + f.1 u.2 1 = u.1
    rw [(f.2.1 _).2, smul_zero, add_zero, add_zero]) (mul_one u.2)
  inv_mul_cancel u := Prod.ext (by
    change -(u.2⁻¹ • u.1) - f.1 u.2⁻¹ u.2 + u.2⁻¹ • u.1 + f.1 u.2⁻¹ u.2 = 0
    abel) (inv_mul_cancel u.2)

/-- The pair `(a, x)` as an element of `G_f`. -/
def pt (a : A) (x : Q) : Middle f := (a, x)

theorem pt_mul (a b : A) (x y : Q) :
    pt f a x * pt f b y = pt f (a + x • b + f.1 x y) (x * y) := rfl

theorem pt_one : (1 : Middle f) = pt f 0 1 := rfl

theorem pt_inv (a : A) (x : Q) :
    (pt f a x)⁻¹ = pt f (-(x⁻¹ • a) - f.1 x⁻¹ x) x⁻¹ := rfl

/-- The second product with the inverse, computed as in the text. -/
theorem mul_inverse (a : A) (x : Q) :
    pt f a x * pt f (-(x⁻¹ • a) - f.1 x⁻¹ x) x⁻¹ = 1 := by
  rw [pt_mul, smul_sub, smul_neg, smul_inv_smul, inverse_identity, mul_inv_cancel, pt_one]
  congr 1
  abel_nf

/-- Item 3: the extension `ι(a) = (a, e)`, `π(a, x) = x`. -/
def extension : GroupExtension (Multiplicative A) (Middle f) Q where
  inl :=
    { toFun := fun a => pt f a.toAdd 1
      map_one' := rfl
      map_mul' := fun a b => by
        rw [pt_mul, (f.2.1 1).1, one_smul, add_zero, mul_one, toAdd_mul] }
  rightHom := { toFun := fun u => u.2, map_one' := rfl, map_mul' := fun _ _ => rfl }
  inl_injective a b h := toAdd.injective (congrArg Prod.fst h)
  range_inl_eq_ker_rightHom := by
    ext u
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · intro h
      exact ⟨ofAdd u.1, Prod.ext rfl (Eq.symm h)⟩
  rightHom_surjective x := ⟨pt f 0 x, rfl⟩

/-- The section `s(x) = (0, x)`. -/
def zeroSection : (extension f).Section := ⟨fun x => pt f 0 x, fun _ => rfl⟩

theorem inc_mul (a b : A) (x : Q) : inc (extension f) a * pt f b x = pt f (a + b) x := by
  change pt f a 1 * pt f b x = _
  rw [pt_mul, (f.2.1 x).1, one_smul, add_zero, one_mul]

theorem factor_zeroSection (x y : Q) : factor (zeroSection f) x y = f.1 x y := by
  apply inj (S := extension f)
  apply mul_right_cancel (b := zeroSection f (x * y))
  rw [← Arche.Sections.pair]
  change pt f 0 x * pt f 0 y = inc _ _ * pt f 0 (x * y)
  rw [inc_mul, pt_mul, smul_zero, add_zero, zero_add, add_zero]

/-- The action of the extension: first for the lift `s(x)`, then for every lift. -/
instance acts : Acts (extension f) where
  conj u a := by
    have h (x : Q) : pt f 0 x * inc (extension f) a = inc (extension f) (x • a) * pt f 0 x := by
      rw [inc_mul]
      change pt f 0 x * pt f a 1 = _
      rw [pt_mul, (f.2.1 x).2, mul_one, zero_add]
    have hu : u = inc (extension f) u.1 * pt f 0 u.2 := by rw [inc_mul, add_zero]; rfl
    have hc : inc (extension f) u.1 * inc (extension f) (u.2 • a) =
        inc (extension f) (u.2 • a) * inc (extension f) u.1 := by
      rw [← inc_add, ← inc_add, add_comm]
    change _ = inc (extension f) (u.2 • a)
    rw [mul_inv_eq_iff_eq_mul]
    conv_lhs => rw [hu, mul_assoc, h, ← mul_assoc, hc, mul_assoc, ← hu]

/-- The homomorphism `Q → Aut(A)` of the module. -/
def actionHom (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] :
    Q →* MulAut (Multiplicative A) where
  toFun x := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv A x)
  map_one' := by ext a; exact one_smul Q a.toAdd
  map_mul' x y := by ext a; exact mul_smul x y a.toAdd

/-- grp.extensions.group-from-cocycle.proof-expand-both-bracketings. The clauses are item 1 for a
normalised function `f`; and for a normalised cocycle `f`, item 2 with the formulas in the group
`G_f = Middle f`, whose elements are the pairs `pt f a x`, item 3 for the extension `extension f`;
and the case `f = 0`. -/
theorem group_from_cocycle :
    (∀ f : Q → Q → A, (∀ x, f 1 x = 0 ∧ f x 1 = 0) →
      ((∀ u v w, product f (product f u v) w = product f u (product f v w)) ↔ f ∈ Z2 Q A)) ∧
    (∀ f : Z2 Q A,
      ((∀ u v : Middle f, u * v = product f.1 u v) ∧ (1 : Middle f) = pt f 0 1 ∧
        ∀ (a : A) (x : Q), (pt f a x)⁻¹ = pt f (-(x⁻¹ • a) - f.1 x⁻¹ x) x⁻¹) ∧
      (∀ a : A, inc (extension f) a = pt f a 1) ∧
      (∀ (a : A) (x : Q), (extension f).rightHom (pt f a x) = x) ∧
      Acts (extension f) ∧
      ∃ s : (extension f).Section, (∀ x, s x = pt f 0 x) ∧ s 1 = 1 ∧
        (∀ x y, factor s x y = f.1 x y) ∧
        ∀ (a : A) (x : Q), pt f a x = inc (extension f) a * s x) ∧
    (∀ (a b : A) (x y : Q), product (fun _ _ => 0) (a, x) (b, y) = (a + x • b, x * y) ∧
      (⟨ofAdd (a + x • b), x * y⟩ : Multiplicative A ⋊[actionHom Q A] Q) =
        ⟨ofAdd a, x⟩ * ⟨ofAdd b, y⟩) := by
  refine ⟨fun f hf => (associative_iff f).trans ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩,
    fun f => ⟨⟨fun _ _ => rfl, rfl, fun a x => ?_⟩, fun _ => rfl, fun _ _ => rfl, acts f,
      zeroSection f, fun _ => rfl, rfl, factor_zeroSection f, fun a x => ?_⟩,
    fun a b x y => ⟨Prod.ext (add_zero _) rfl, rfl⟩⟩
  · exact inv_eq_of_mul_eq_one_right (mul_inverse f a x)
  · change _ = _ * pt f 0 x
    rw [inc_mul, add_zero]

end Arche.Lessons.GroupProofs.ExtensionsCohomology2.GroupFromCocycle
