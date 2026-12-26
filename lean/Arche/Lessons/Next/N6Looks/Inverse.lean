import Arche.Lessons.Category.InternalGroups
import Mathlib.Algebra.Group.Hom.Defs

/-!
A multiplication that makes the arrows from every object a group gives an internal group, and
conversely. In Lean `f ≫ g` is the prose `g ∘ f`. `Products C` is a choice of binary products and of a
terminal object, and `Internal` is the conjunction of the five equations of `cat.internal.group`.
Mathlib's group objects and its Yoneda theorems for them are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Looks.Inverse

open CategoryTheory Arche.InternalGroups

universe u v

variable {C : Type u} [Category.{v} C] (P : Products C) {M : C} (m : P.prod M M ⟶ M)

/-- `x ∗ y = m ∘ ⟨x, y⟩` for arrows `x, y : S → M`. -/
def star {S : C} (x y : S ⟶ M) : S ⟶ M := P.pair x y ≫ m

/-- Step 1, which is (a). `(x ∗ y) ∘ w = (x ∘ w) ∗ (y ∘ w)`. -/
theorem star_comp {S T : C} (w : T ⟶ S) (x y : S ⟶ M) :
    w ≫ star P m x y = star P m (w ≫ x) (w ≫ y) := by
  -- both sides are `m` after the arrow with the components `x ∘ w` and `y ∘ w`
  have parts : w ≫ P.pair x y = P.pair (w ≫ x) (w ≫ y) :=
    P.unique _ _ _ (by rw [Category.assoc, P.first]) (by rw [Category.assoc, P.second])
  unfold star
  rw [← Category.assoc, parts]

/-- The only arrow `S → 1` after an arrow `T → S` is the only arrow `T → 1`. -/
theorem comp_erase {S T : C} (w : T ⟶ S) : w ≫ P.erase S = P.erase T := P.terminal _

section Groups

variable [∀ S : C, Group (S ⟶ M)] (mul : ∀ (S : C) (x y : S ⟶ M), x * y = star P m x y)

include mul

/-- Step 2. By (a) the map `x ↦ x ∘ w` is a homomorphism of groups. -/
def carry {S T : C} (w : T ⟶ S) : (S ⟶ M) →* (T ⟶ M) :=
  MonoidHom.mk' (fun x => w ≫ x) fun x y => by rw [mul S, mul T, star_comp]

/-- Step 2. `u_S ∘ w = u_T`. -/
theorem one_comp {S T : C} (w : T ⟶ S) : w ≫ (1 : S ⟶ M) = 1 := map_one (carry P m mul w)

/-- Step 2. `x⁻¹ ∘ w = (x ∘ w)⁻¹`. -/
theorem inv_comp {S T : C} (w : T ⟶ S) (x : S ⟶ M) : w ≫ x⁻¹ = (w ≫ x)⁻¹ :=
  map_inv (carry P m mul w) x

/-- Step 3. `e = u_1` gives every neutral element. -/
theorem neutral (S : C) : (1 : S ⟶ M) = P.erase S ≫ (1 : P.one ⟶ M) :=
  (one_comp P m mul (P.erase S)).symm

/-- Step 3. `i = (1_M)⁻¹` gives every inverse. -/
theorem inverse (S : C) (x : S ⟶ M) : x⁻¹ = x ≫ (𝟙 M)⁻¹ := by
  rw [inv_comp P m mul x (𝟙 M), Category.comp_id]

omit mul in
/-- Step 3, uniqueness. The case `S = 1` determines `e`. -/
theorem neutral_unique (e : P.one ⟶ M) (he : ∀ S : C, (1 : S ⟶ M) = P.erase S ≫ e) : e = 1 := by
  have only : P.erase P.one = 𝟙 P.one := (P.terminal (𝟙 P.one)).symm
  rw [he P.one, only, Category.id_comp]

omit mul in
/-- Step 3, uniqueness. The case `x = 1_M` determines `i`. -/
theorem inverse_unique (i : M ⟶ M) (hi : ∀ (S : C) (x : S ⟶ M), x⁻¹ = x ≫ i) : i = (𝟙 M)⁻¹ := by
  rw [hi M (𝟙 M), Category.id_comp]

/-- Step 4. The arrows `m, e, i` satisfy the five equations of an internal group. -/
theorem internal (e : P.one ⟶ M) (i : M ⟶ M) (he : ∀ S : C, (1 : S ⟶ M) = P.erase S ≫ e)
    (hi : ∀ (S : C) (x : S ⟶ M), x⁻¹ = x ≫ i) : P.Internal m e i := by
  have hi' : i = (𝟙 M)⁻¹ := inverse_unique i hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the three projections of `(M × M) × M`
    let a : P.prod (P.prod M M) M ⟶ M := P.fst ≫ P.fst
    let b : P.prod (P.prod M M) M ⟶ M := P.fst ≫ P.snd
    let c : P.prod (P.prod M M) M ⟶ M := P.snd
    have law : star P m (star P m a b) c = star P m a (star P m b c) := by
      rw [← mul, ← mul, ← mul, ← mul, mul_assoc]
    have left : P.leftStep m ≫ m = star P m (star P m a b) c := by
      have ab : star P m a b = P.fst ≫ m :=
        congrArg (· ≫ m) (P.unique a b P.fst rfl rfl).symm
      rw [ab]
      rfl
    have right : P.regroup M ≫ P.rightStep m ≫ m = star P m a (star P m b c) := by
      have parts : P.regroup M ≫ P.rightStep m = P.pair a (star P m b c) := by
        apply P.unique
        · unfold Products.rightStep Products.regroup
          rw [Category.assoc, P.first, P.first]
        · unfold Products.rightStep Products.regroup
          rw [Category.assoc, P.second, ← Category.assoc, P.second]
          rfl
      rw [← Category.assoc, parts]
      rfl
    rw [left, right, law]
  · change star P m (𝟙 M) (P.erase M ≫ e) = 𝟙 M
    rw [← he, ← mul, mul_one]
  · change star P m (P.erase M ≫ e) (𝟙 M) = 𝟙 M
    rw [← he, ← mul, one_mul]
  · change star P m (𝟙 M) i = P.erase M ≫ e
    rw [← he, hi', ← mul, mul_inv_cancel]
  · change star P m i (𝟙 M) = P.erase M ≫ e
    rw [← he, hi', ← mul, inv_mul_cancel]

end Groups

/-! ### Step 5, the converse -/

section Converse

variable {m} {e : P.one ⟶ M} {i : M ⟶ M}

/-- Step 5. The equation for associativity, composed with `⟨⟨x, y⟩, z⟩`. -/
theorem star_assoc (h : P.Internal m e i) {S : C} (x y z : S ⟶ M) :
    star P m (star P m x y) z = star P m x (star P m y z) := by
  let t : S ⟶ P.prod (P.prod M M) M := P.pair (P.pair x y) z
  have t₁ : t ≫ P.fst = P.pair x y := P.first _ _
  have t₂ : t ≫ P.snd = z := P.second _ _
  have left : t ≫ P.leftStep m ≫ m = star P m (star P m x y) z := by
    unfold Products.leftStep
    rw [← Category.assoc, P.feed, ← Category.assoc, t₁, t₂]
    rfl
  have right : t ≫ P.regroup M ≫ P.rightStep m ≫ m = star P m x (star P m y z) := by
    have back : t ≫ P.regroup M = P.pair x (P.pair y z) := by
      unfold Products.regroup
      rw [P.feed, P.feed, ← Category.assoc, ← Category.assoc, t₁, t₂, P.first, P.second]
    have next : P.pair x (P.pair y z) ≫ P.rightStep m = P.pair x (star P m y z) := by
      unfold Products.rightStep
      rw [P.feed, P.first, ← Category.assoc, P.second]
      rfl
    rw [← Category.assoc, back, ← Category.assoc, next]
    rfl
  rw [← left, ← right, h.1]

/-- Step 5. The other four equations, composed with `x`, by (a). -/
theorem star_laws (h : P.Internal m e i) {S : C} (x : S ⟶ M) :
    star P m x (P.erase S ≫ e) = x ∧ star P m (P.erase S ≫ e) x = x ∧
    star P m x (x ≫ i) = P.erase S ≫ e ∧ star P m (x ≫ i) x = P.erase S ≫ e := by
  have unit : x ≫ P.erase M ≫ e = P.erase S ≫ e := by rw [← Category.assoc, comp_erase]
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := h
  have k₁ := congrArg (x ≫ ·) h₁
  have k₂ := congrArg (x ≫ ·) h₂
  have k₃ := congrArg (x ≫ ·) h₃
  have k₄ := congrArg (x ≫ ·) h₄
  change x ≫ star P m _ _ = _ at k₁ k₂ k₃ k₄
  rw [star_comp, Category.comp_id, unit] at k₁ k₂ k₃ k₄
  exact ⟨k₁, k₂, k₃, k₄⟩

/-- Step 5. The group of the arrows `S → M`: `S → 1 → M` is neutral and `i ∘ x` is inverse to `x`. -/
abbrev groupOf (h : P.Internal m e i) (S : C) : Group (S ⟶ M) where
  mul := star P m
  mul_assoc := star_assoc P h
  one := P.erase S ≫ e
  mul_one x := (star_laws P h x).1
  one_mul x := (star_laws P h x).2.1
  inv x := x ≫ i
  inv_mul_cancel x := (star_laws P h x).2.2.2

end Converse

/-- **`cat.looks.inverse.proof`.** Let `x ∗ y = m ∘ ⟨x, y⟩` for arrows `x, y : S → M`.
(a) `(x ∗ y) ∘ w = (x ∘ w) ∗ (y ∘ w)`. (b) If for every `S` the arrows `S → M` form a group under `∗`,
then there are exactly one `e : 1 → M` that gives all neutral elements as `S → 1 → M` and exactly one
`i : M → M` that gives all inverses as `i ∘ x`, and with these arrows `(M, m, e, i)` is an internal
group. (c) If `(M, m, e, i)` is an internal group, then for every `S` the arrows `S → M` form a group
under `∗` (with the neutral element `S → 1 → M` and the inverses `i ∘ x`). -/
theorem inverses_make_an_arrow :
    (∀ (S T : C) (w : T ⟶ S) (x y : S ⟶ M),
      w ≫ star P m x y = star P m (w ≫ x) (w ≫ y)) ∧
    (∀ [∀ S : C, Group (S ⟶ M)], (∀ (S : C) (x y : S ⟶ M), x * y = star P m x y) →
      (∃! e : P.one ⟶ M, ∀ S : C, (1 : S ⟶ M) = P.erase S ≫ e) ∧
      (∃! i : M ⟶ M, ∀ (S : C) (x : S ⟶ M), x⁻¹ = x ≫ i) ∧
      ∀ (e : P.one ⟶ M) (i : M ⟶ M), (∀ S : C, (1 : S ⟶ M) = P.erase S ≫ e) →
        (∀ (S : C) (x : S ⟶ M), x⁻¹ = x ≫ i) → P.Internal m e i) ∧
    (∀ (e : P.one ⟶ M) (i : M ⟶ M), P.Internal m e i → ∀ S : C, ∃ _ : Group (S ⟶ M),
      (∀ x y : S ⟶ M, x * y = star P m x y) ∧ (1 : S ⟶ M) = P.erase S ≫ e ∧
      ∀ x : S ⟶ M, x⁻¹ = x ≫ i) := by
  refine ⟨fun _ _ w x y => star_comp P m w x y, ?_, ?_⟩
  · intro _ mul
    exact ⟨⟨1, neutral P m mul, fun e he => neutral_unique P e he⟩,
      ⟨(𝟙 M)⁻¹, inverse P m mul, fun i hi => inverse_unique i hi⟩, internal P m mul⟩
  · intro e i h S
    exact ⟨groupOf P h S, fun _ _ => rfl, rfl, fun _ => rfl⟩

end Arche.Lessons.Next.N6Looks.Inverse
