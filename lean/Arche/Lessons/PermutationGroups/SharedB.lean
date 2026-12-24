import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Tactic

/-!
# Shared definitions: regular actions, lists of points, wreath products

The wreath product and its two actions follow `grp.products.wreath-product` and
`grp.permutation-groups.wreath-actions`.
-/
namespace Arche.Lessons.PermutationGroups.SharedB
open MulAction

/-- A regular (sharply 1-transitive) action: exactly one element carries `x` to `y`. -/
def Regular (G X : Type*) [Group G] [MulAction G X] : Prop := ∀ x y : X, ∃! g : G, g • x = y

section Lists
variable {G X : Type*} [Group G] [MulAction G X]

/-- `k`-transitivity in terms of lists of different points. -/
lemma lists_iff {k : ℕ} : IsMultiplyPretransitive G X k ↔
    ∀ x y : Fin k → X, x.Injective → y.Injective → ∃ g : G, ∀ i, g • x i = y i := by
  rw [isMultiplyPretransitive_iff]
  constructor
  · intro h x y hx hy
    obtain ⟨g, hg⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨g, fun i => DFunLike.congr_fun hg i⟩
  · intro h x y
    obtain ⟨g, hg⟩ := h x y x.injective y.injective
    exact ⟨g, DFunLike.ext _ _ hg⟩

lemma injective_three {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

lemma injective_four {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- A `3`-transitive action, with the points named. -/
lemma three (h : IsMultiplyPretransitive G X 3) {a b c a' b' c' : X} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ g : G, g • a = a' ∧ g • b = b' ∧ g • c = c' := by
  obtain ⟨g, hg⟩ := lists_iff.mp h _ _ (injective_three hab hac hbc) (injective_three hab' hac' hbc')
  exact ⟨g, hg 0, hg 1, hg 2⟩
end Lists

section Wreath
variable (K H I Y : Type*) [Group K] [Group H] [MulAction H I]

/-- `H` acts on the functions `I → K` by `(h f)(i) = f(h⁻¹ i)`. -/
def shift : H →* MulAut (I → K) where
  toFun h :=
    { toFun := fun f i => f (h⁻¹ • i)
      invFun := fun f i => f (h • i)
      left_inv := fun f => by ext i; simp
      right_inv := fun f => by ext i; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext f i; simp
  map_mul' h h' := by ext f i; simp [mul_smul]

@[simp] lemma shift_apply (h : H) (f : I → K) (i : I) : shift K H I h f i = f (h⁻¹ • i) := rfl

/-- The wreath product `K^I ⋊ H`. -/
abbrev Wreath := (I → K) ⋊[shift K H I] H

variable {K H I Y}

/-- The rule for the product in the text. -/
lemma mul_rule (f f' : I → K) (h h' : H) :
    (⟨f, h⟩ * ⟨f', h'⟩ : Wreath K H I) = ⟨fun i => f i * f' (h⁻¹ • i), h * h'⟩ := rfl

lemma inl_eq (f : I → K) : (SemidirectProduct.inl f : Wreath K H I) = ⟨f, 1⟩ := rfl
lemma inr_eq (h : H) : (SemidirectProduct.inr h : Wreath K H I) = ⟨1, h⟩ := rfl

variable (I Y) in
/-- The set `I × Y`, with the imprimitive action. -/
def Copies := I × Y

/-- The point `y` in the copy with the number `i`. -/
def pt (i : I) (y : Y) : Copies I Y := (i, y)

variable (I Y) in
/-- The set `Y^I`, with the product action. -/
def Choices := I → Y

variable [MulAction K Y]

/-- The imprimitive action `(f,h)(i,y) = (h i, f(h i) y)`. -/
instance imprimitive : MulAction (Wreath K H I) (Copies I Y) where
  smul w a := (w.right • a.1, w.left (w.right • a.1) • a.2)
  one_smul a := Prod.ext (one_smul H a.1) (one_smul K a.2)
  mul_smul w w' a := by
    refine Prod.ext (mul_smul w.right w'.right a.1) ?_
    change (w.left ((w.right * w'.right) • a.1) *
      w'.left (w.right⁻¹ • (w.right * w'.right) • a.1)) • a.2 =
      w.left (w.right • w'.right • a.1) • w'.left (w'.right • a.1) • a.2
    simp [mul_smul]

lemma imprimitive_rule (f : I → K) (h : H) (i : I) (y : Y) :
    (⟨f, h⟩ : Wreath K H I) • pt i y = pt (h • i) (f (h • i) • y) := rfl

/-- The product action `((f,h) φ)(i) = f(i) φ(h⁻¹ i)`. -/
instance productAction : MulAction (Wreath K H I) (Choices I Y) where
  smul w φ := fun i => w.left i • φ (w.right⁻¹ • i)
  one_smul φ := by
    funext i
    change (1 : K) • φ ((1 : H)⁻¹ • i) = φ i
    simp
  mul_smul w w' φ := by
    funext i
    change (w.left i * w'.left (w.right⁻¹ • i)) • φ ((w.right * w'.right)⁻¹ • i) =
      w.left i • w'.left (w.right⁻¹ • i) • φ (w'.right⁻¹ • w.right⁻¹ • i)
    simp [mul_smul]

lemma product_rule (w : Wreath K H I) (φ : Choices I Y) (i : I) :
    (w • φ) i = w.left i • φ (w.right⁻¹ • i) := rfl
end Wreath
end Arche.Lessons.PermutationGroups.SharedB
