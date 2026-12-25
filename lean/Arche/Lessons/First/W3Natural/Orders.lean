import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.Fintype.Sort
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
Permutations, linear orders and lists of a finite set, as functors on the category of finite sets
with the bijections as arrows. A linear order is a relation `r`, where `r x y` means `x ≤ y`. The
Lean composite `f ≫ g` is the `g ∘ f` of the prose.
-/

set_option autoImplicit false

open CategoryTheory

namespace Arche.Lessons.First.W3Natural.Orders

universe u

/-- A finite set. -/
structure FinBij : Type (u + 1) where
  carrier : Type u
  finite : Finite carrier

instance (X : FinBij.{u}) : Finite X.carrier := X.finite

/-- The arrows are the bijections. -/
instance : Category.{u} FinBij.{u} where
  Hom X Y := X.carrier ≃ Y.carrier
  id X := Equiv.refl X.carrier
  comp f g := f.trans g

/-- The linear orders of a set. -/
def Ord (A : Type u) : Type u := {r : A → A → Prop // IsLinearOrder A r}

/-- The order on `B` with `f(x) ≤ f(y)` exactly if `x ≤ y`. -/
def carry {A B : Type u} (f : A ≃ B) (r : Ord A) : Ord B :=
  ⟨fun a b => r.1 (f.symm a) (f.symm b),
    { refl := fun _ => r.2.refl _
      trans := fun _ _ _ h k => r.2.trans _ _ _ h k
      antisymm := fun _ _ h k => f.symm.injective (r.2.antisymm _ _ h k)
      total := fun _ _ => r.2.total _ _ }⟩

theorem carry_spec {A B : Type u} (f : A ≃ B) (r : Ord A) (x y : A) :
    (carry f r).1 (f x) (f y) ↔ r.1 x y := by
  simp [carry]

/-- `S(f)(σ) = f ∘ σ ∘ f⁻¹`. -/
def S : FinBij.{u} ⥤ Type u where
  obj X := X.carrier ≃ X.carrier
  map f := ↾fun σ => (f.symm.trans σ).trans f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `L(f)` carries each order along. -/
def L : FinBij.{u} ⥤ Type u where
  obj X := Ord X.carrier
  map f := ↾carry f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `N(X)` is the set of the bijections `{1, …, n} → X`, where `X` has `n` elements, and
`N(f)(q) = f ∘ q`. The sets `X` and `Y` have the same number of elements, and `finCongr` only
rewrites this number. -/
noncomputable def N : FinBij.{u} ⥤ Type u where
  obj X := ULift.{u} (Fin (Nat.card X.carrier) ≃ X.carrier)
  map f := ↾fun q => ⟨((finCongr (Nat.card_congr f).symm).trans q.down).trans f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Lists and orders -/

/-- The order with `q(1) < q(2) < … < q(n)`. -/
def orderOf {A : Type u} {n : ℕ} (q : Fin n ≃ A) : Ord A :=
  ⟨fun a b => q.symm a ≤ q.symm b,
    { refl := fun _ => le_rfl
      trans := fun _ _ _ h k => le_trans h k
      antisymm := fun _ _ h k => q.symm.injective (le_antisymm h k)
      total := fun _ _ => le_total _ _ }⟩

theorem orderOf_spec {A : Type u} {n : ℕ} (q : Fin n ≃ A) (i j : Fin n) :
    (orderOf q).1 (q i) (q j) ↔ i ≤ j := by
  simp [orderOf]

/-- Every linear order on a set with `n` elements lists the elements from the smallest to the
largest in exactly one way. -/
theorem orderOf_bijective {A : Type u} [Finite A] {n : ℕ} (hn : Nat.card A = n) :
    Function.Bijective (orderOf : (Fin n ≃ A) → Ord A) := by
  classical
  constructor
  · intro q q' h
    -- `q'⁻¹ ∘ q` keeps the order of `{1, …, n}`, so it is the identity.
    have key : ∀ i j, q'.symm (q i) ≤ q'.symm (q j) ↔ i ≤ j := by
      intro i j
      have h1 : (orderOf q').1 (q i) (q j) ↔ (orderOf q).1 (q i) (q j) := by rw [h]
      exact h1.trans (orderOf_spec q i j)
    let e : Fin n ≃o Fin n := ⟨q.trans q'.symm, fun {i j} => key i j⟩
    have he : e = OrderIso.refl _ := Subsingleton.elim _ _
    ext i
    have hi : q'.symm (q i) = i := congrArg (fun k : Fin n ≃o Fin n => k i) he
    exact (q'.symm_apply_eq.mp hi)
  · intro r
    let _ : LinearOrder A :=
      { le := r.1
        le_refl := r.2.refl
        le_trans := r.2.trans
        le_antisymm := r.2.antisymm
        le_total := r.2.total
        toDecidableLE := Classical.decRel _ }
    let _ : Fintype A := Fintype.ofFinite A
    let e : Fin n ≃o A := Fintype.orderIsoFinOfCardEq A (Nat.card_eq_fintype_card.symm.trans hn)
    refine ⟨e.toEquiv, Subtype.ext ?_⟩
    funext a b
    exact propext (e.symm.le_iff_le (x := a) (y := b))

/-- If `X` has `n` elements, `L(X)` has `n!` elements: count the lists. -/
theorem card_L (X : FinBij.{u}) : Nat.card (L.obj X) = (Nat.card X.carrier).factorial := by
  classical
  have e : (Fin (Nat.card X.carrier) ≃ X.carrier) ≃ L.obj X :=
    Equiv.ofBijective _ (orderOf_bijective rfl)
  rw [← Nat.card_congr e,
    Nat.card_congr (Equiv.equivCongr (Equiv.refl _) (Finite.equivFin X.carrier))]
  exact (Nat.card_perm (α := Fin (Nat.card X.carrier))).trans (by rw [Nat.card_fin])

theorem card_S (X : FinBij.{u}) : Nat.card (S.obj X) = (Nat.card X.carrier).factorial :=
  Nat.card_perm

instance (X : FinBij.{u}) : Finite (S.obj X) :=
  inferInstanceAs (Finite (X.carrier ≃ X.carrier))

instance (X : FinBij.{u}) : Finite (L.obj X) :=
  inferInstanceAs (Finite {r : X.carrier → X.carrier → Prop // IsLinearOrder X.carrier r})

/-- `S(X) ≅ L(X)` for every `X`, because both have `n!` elements. -/
theorem pointwise (X : FinBij.{u}) : Nonempty (S.obj X ≅ L.obj X) :=
  ⟨((Finite.card_eq.mp ((card_S X).trans (card_L X).symm)).some).toIso⟩

/-! ### The false statement -/

/-- The set `{1, 2}`, written `{0, 1}`. -/
def two : FinBij.{u} := ⟨ULift (Fin 2), inferInstance⟩

/-- The exchange of the two elements. -/
def exchange : (two.{u}) ⟶ two := Equiv.ulift.trans ((Equiv.swap 0 1).trans Equiv.ulift.symm)

/-- There is no natural transformation `S ⇒ L` at all. -/
theorem no_transformation : IsEmpty (S.{u} ⟶ L) := by
  refine ⟨fun α => ?_⟩
  let one : S.obj two.{u} := Equiv.refl _
  let r : Ord (ULift.{u} (Fin 2)) := α.app two one
  have fixed : S.map exchange one = one := by
    apply Equiv.ext
    intro a
    exact Equiv.apply_symm_apply exchange a
  -- Naturality: `L(f)(α(1)) = α(S(f)(1)) = α(1)`.
  have natural : α.app two (S.map exchange one) = carry exchange r :=
    ConcreteCategory.congr_hom (α.naturality exchange) one
  have unchanged : carry exchange r = r := natural.symm.trans (congrArg (α.app two) fixed)
  -- One of the two elements is the smaller one, and after the exchange it is the other.
  have turn : r.1 ⟨0⟩ ⟨1⟩ ↔ r.1 ⟨1⟩ ⟨0⟩ := by
    have h := carry_spec exchange r ⟨0⟩ ⟨1⟩
    rw [unchanged] at h
    exact h.symm
  have both : r.1 ⟨0⟩ ⟨1⟩ ∧ r.1 ⟨1⟩ ⟨0⟩ := by
    rcases r.2.total ⟨0⟩ ⟨1⟩ with h | h
    · exact ⟨h, turn.mp h⟩
    · exact ⟨turn.mpr h, h⟩
  have h01 := r.2.antisymm _ _ both.1 both.2
  exact absurd (congrArg ULift.down h01) (by decide)

/-- `cat.natural.false-pointwise.witness`, against the claim `cat.natural.false-pointwise`.

`S(X)` and `L(X)` have `n!` elements each and are isomorphic for every finite set `X`; there is no
natural transformation `S ⇒ L`, so no natural isomorphism; and so the claim is false. -/
theorem pointwise_not_natural :
    (∀ X : FinBij.{u}, Nat.card (S.obj X) = (Nat.card X.carrier).factorial ∧
      Nat.card (L.obj X) = (Nat.card X.carrier).factorial ∧ Nonempty (S.obj X ≅ L.obj X)) ∧
    IsEmpty (S.{u} ⟶ L) ∧ IsEmpty (S.{u} ≅ L) ∧
    ¬ ∀ (C : Type (u + 1)) [Category.{u} C] (D : Type (u + 1)) [Category.{u} D] (F G : C ⥤ D),
        (∀ X, Nonempty (F.obj X ≅ G.obj X)) → Nonempty (F ≅ G) := by
  have none : IsEmpty (S.{u} ≅ L) := ⟨fun α => no_transformation.false α.hom⟩
  refine ⟨fun X => ⟨card_S X, card_L X, pointwise X⟩, no_transformation, none, fun h => ?_⟩
  obtain ⟨α⟩ := h FinBij.{u} (Type u) S L pointwise
  exact none.false α

/-! ### The exercise -/

/-- Step 1. `β_X` is natural: `L(f)(β_X(q)) = β_Y(f ∘ q)`. -/
noncomputable def β : N.{u} ⟶ L where
  app _ := ↾fun q => orderOf q.down
  naturality _ _ _ := rfl

/-- Step 1. Each `β_X` is bijective. -/
theorem β_bijective (X : FinBij.{u}) : Function.Bijective (β.app X) :=
  (orderOf_bijective (A := X.carrier) rfl).comp Equiv.ulift.bijective

/-- Step 1. The maps `β_X` form a natural isomorphism. -/
noncomputable def βIso : N.{u} ≅ L :=
  NatIso.ofComponents (fun X => (Equiv.ofBijective _ (β_bijective X)).toIso)
    (fun f => β.naturality f)

/-- The full subcategory of the sets with exactly `n` elements. -/
abbrev Size (n : ℕ) := ObjectProperty.FullSubcategory fun X : FinBij.{u} => Nat.card X.carrier = n

/-- `S`, considered only on the sets with `n` elements. -/
abbrev Sₙ (n : ℕ) : Size.{u} n ⥤ Type u := ObjectProperty.ι _ ⋙ S

/-- `L`, considered only on the sets with `n` elements. -/
abbrev Lₙ (n : ℕ) : Size.{u} n ⥤ Type u := ObjectProperty.ι _ ⋙ L

/-- Step 2. For `n ≥ 2` there is no natural isomorphism: exchange two elements `x ≠ y`. -/
theorem at_least_two {n : ℕ} (hn : 2 ≤ n) (α : Sₙ.{u} n ≅ Lₙ n) : False := by
  classical
  let X : Size.{u} n := ⟨⟨ULift (Fin n), inferInstance⟩, by simp⟩
  let x : ULift.{u} (Fin n) := ⟨⟨0, by omega⟩⟩
  let y : ULift.{u} (Fin n) := ⟨⟨1, by omega⟩⟩
  have hxy : x ≠ y := fun h => by
    have h' : (0 : ℕ) = 1 := congrArg (fun z : ULift.{u} (Fin n) => z.down.val) h
    omega
  let f : ULift.{u} (Fin n) ≃ ULift.{u} (Fin n) := Equiv.swap x y
  let f' : X ⟶ X := ObjectProperty.homMk f
  let one : S.obj X.obj := Equiv.refl _
  let r : Ord (ULift.{u} (Fin n)) := α.hom.app X one
  have fixed : S.map f'.hom one = one := Equiv.ext fun a => f.apply_symm_apply a
  have natural : α.hom.app X (S.map f'.hom one) = carry f r :=
    ConcreteCategory.congr_hom (α.hom.naturality f') one
  have unchanged : carry f r = r := natural.symm.trans (congrArg (α.hom.app X) fixed)
  have turn : ∀ a b, r.1 a b → r.1 (f a) (f b) := fun a b h => by
    have h' := (carry_spec f r a b).mpr h
    rwa [unchanged] at h'
  have fx : f x = y := Equiv.swap_apply_left x y
  have fy : f y = x := Equiv.swap_apply_right x y
  rcases r.2.total x y with h | h
  · have h' := turn _ _ h
    rw [fx, fy] at h'
    exact hxy (r.2.antisymm _ _ h h')
  · have h' := turn _ _ h
    rw [fx, fy] at h'
    exact hxy (r.2.antisymm _ _ h' h)

/-- Step 3. A set with at most one element has exactly one linear order. -/
theorem one_order {A : Type u} [Subsingleton A] : Nonempty (Unique (Ord A)) := by
  refine ⟨⟨⟨⟨fun _ _ => True, ?_⟩⟩, fun r => Subtype.ext ?_⟩⟩
  · exact
      { refl := fun _ => trivial
        trans := fun _ _ _ _ _ => trivial
        antisymm := fun _ _ _ _ => Subsingleton.elim _ _
        total := fun _ _ => Or.inl trivial }
  · funext a b
    rw [Subsingleton.elim b a]
    exact propext ⟨fun _ => trivial, fun _ => r.2.refl a⟩

/-- Step 3. For `n ≤ 1` there is a natural isomorphism: all the sets have exactly one element. -/
theorem at_most_one {n : ℕ} (hn : n ≤ 1) : Nonempty (Sₙ.{u} n ≅ Lₙ n) := by
  have small (X : Size.{u} n) : Subsingleton X.obj.carrier :=
    Finite.card_le_one_iff_subsingleton.mp (X.property.le.trans hn)
  have oneL (X : Size.{u} n) : Nonempty (Unique ((Lₙ n).obj X)) := by
    have := small X
    exact one_order (A := X.obj.carrier)
  have oneS (X : Size.{u} n) : Nonempty (Unique ((Sₙ n).obj X)) := by
    have := small X
    exact ⟨⟨⟨Equiv.refl _⟩, fun _ => Equiv.ext fun _ => (small X).elim _ _⟩⟩
  let uL X := (oneL X).some
  let uS X := (oneS X).some
  refine ⟨NatIso.ofComponents (fun X => (@Equiv.ofUnique _ _ (uS X) (uL X)).toIso) ?_⟩
  intro X Y f
  ext σ
  exact (@Unique.instSubsingleton _ (uL Y)).elim _ _

/-- `x.cat.natural.orders.solution`, for the exercise `x.cat.natural.orders`.

(a) The maps `β_X`, which send a list `q` to the order with `q(i) ≤ q(j)` exactly if `i ≤ j`, form a
natural isomorphism from `N` to `L`.
(b) On the sets with exactly `n` elements, `S` and `L` are naturally isomorphic exactly for `n = 0`
and `n = 1`. -/
theorem orders :
    (∃ b : N.{u} ≅ L, ∀ (X : FinBij.{u}) (q : N.obj X) (i j : Fin (Nat.card X.carrier)),
      (b.hom.app X q : Ord X.carrier).1 (q.down i) (q.down j) ↔ i ≤ j) ∧
    ∀ n : ℕ, Nonempty (Sₙ.{u} n ≅ Lₙ n) ↔ n = 0 ∨ n = 1 := by
  refine ⟨⟨βIso, fun X q i j => orderOf_spec q.down i j⟩, fun n => ⟨fun ⟨α⟩ => ?_, fun h => ?_⟩⟩
  · by_contra h
    exact at_least_two (by omega) α
  · exact at_most_one (by omega)

end Arche.Lessons.First.W3Natural.Orders
