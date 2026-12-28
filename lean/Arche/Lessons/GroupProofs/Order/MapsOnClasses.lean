import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic

/-!
# Maps and operations on classes

A map on classes is built from a right inverse of the projection, that is, from a choice of one
representative in each class. The theorem is then applied to the pairs `(x, y)` to decide when a
binary operation passes to the classes.
-/

namespace Arche.Lessons.GroupProofs.Order.MapsOnClasses

variable {X Y : Type*}

/-- The projection `x ↦ [x]`. -/
def proj (r : Setoid X) (x : X) : Quotient r := Quotient.mk r x

theorem proj_eq {r : Setoid X} {x y : X} : proj r x = proj r y ↔ r x y := Quotient.eq

theorem proj_surjective (r : Setoid X) : Function.Surjective (proj r) := Quotient.exists_rep

/-- `f` is constant on the classes of `r`. -/
def ConstantOnClasses (r : Setoid X) (f : X → Y) : Prop := ∀ x y, r x y → f x = f y

/-- The theorem on maps on classes: existence, uniqueness, image and surjectivity, injectivity. -/
def MapsOnClassesClaim (r : Setoid X) (f : X → Y) : Prop :=
  ((∃ φ : Quotient r → Y, ∀ x, φ (proj r x) = f x) ↔ ConstantOnClasses r f) ∧
  (∀ φ φ' : Quotient r → Y, φ ∘ proj r = f → φ' ∘ proj r = f → φ = φ') ∧
  ∀ φ : Quotient r → Y, φ ∘ proj r = f →
    Set.range φ = Set.range f ∧ (Function.Surjective φ ↔ Function.Surjective f) ∧
    (Function.Injective φ ↔ ∀ x y, f x = f y → r x y) ∧
    (Function.Injective φ ↔ ∀ x y, r x y ↔ f x = f y)

/-- Atom `grp.order.well-defined-map.proof-compose-with-a-section`. A right inverse `s` of the
projection is chosen; its image contains exactly one element of each class. If `f` is constant on
classes, `f ∘ s` is the induced map, whatever `s` was chosen. -/
theorem maps_on_classes (r : Setoid X) (f : X → Y) :
    MapsOnClassesClaim r f ∧
    (∃ s : Quotient r → X, ∀ C, proj r (s C) = C) ∧
    (∀ s : Quotient r → X, (∀ C, proj r (s C) = C) →
      (∀ C, ∃! x, x ∈ Set.range s ∧ proj r x = C) ∧
      (ConstantOnClasses r f → (f ∘ s) ∘ proj r = f)) ∧
    (∀ s s' : Quotient r → X, (∀ C, proj r (s C) = C) → (∀ C, proj r (s' C) = C) →
      ConstantOnClasses r f → f ∘ s = f ∘ s') := by
  have hsec : ∃ s : Quotient r → X, ∀ C, proj r (s C) = C := (proj_surjective r).hasRightInverse
  -- `f ∘ s` satisfies the equation
  have hcomp : ∀ s : Quotient r → X, (∀ C, proj r (s C) = C) → ConstantOnClasses r f →
      (f ∘ s) ∘ proj r = f := by
    intro s hs hf
    funext x
    exact hf _ _ (proj_eq.mp (hs (proj r x)))
  -- a surjection can be cancelled on the right
  have huniq : ∀ φ φ' : Quotient r → Y, φ ∘ proj r = f → φ' ∘ proj r = f → φ = φ' := by
    intro φ φ' h h'
    funext C
    obtain ⟨x, rfl⟩ := proj_surjective r C
    exact (congrFun h x).trans (congrFun h' x).symm
  refine ⟨⟨⟨?_, ?_⟩, huniq, ?_⟩, hsec, fun s hs => ⟨?_, hcomp s hs⟩, ?_⟩
  · rintro ⟨φ, hφ⟩ x y hxy
    rw [← hφ x, ← hφ y, proj_eq.mpr hxy]
  · intro hf
    obtain ⟨s, hs⟩ := hsec
    exact ⟨f ∘ s, fun x => congrFun (hcomp s hs hf) x⟩
  · intro φ hφ
    have hφ' : ∀ x, φ (proj r x) = f x := congrFun hφ
    have hrange : Set.range φ = Set.range f := by
      ext y
      constructor
      · rintro ⟨C, rfl⟩
        obtain ⟨x, rfl⟩ := proj_surjective r C
        exact ⟨x, (hφ' x).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨proj r x, hφ' x⟩
    have hinj : Function.Injective φ ↔ ∀ x y, f x = f y → r x y := by
      constructor
      · intro h x y hxy
        exact proj_eq.mp (h (by rw [hφ', hφ', hxy]))
      · intro h C D hCD
        obtain ⟨x, rfl⟩ := proj_surjective r C
        obtain ⟨y, rfl⟩ := proj_surjective r D
        rw [hφ', hφ'] at hCD
        exact proj_eq.mpr (h x y hCD)
    have hconst : ∀ x y, r x y → f x = f y := by
      intro x y hxy
      rw [← hφ', ← hφ', proj_eq.mpr hxy]
    refine ⟨hrange, ?_, hinj, hinj.trans ⟨fun h x y => ⟨hconst x y, h x y⟩, fun h x y => (h x y).mpr⟩⟩
    rw [← Set.range_eq_univ, hrange, Set.range_eq_univ]
  · intro C
    refine ⟨s C, ⟨⟨C, rfl⟩, hs C⟩, ?_⟩
    rintro _ ⟨⟨D, rfl⟩, hD⟩
    rw [hs D] at hD
    rw [hD]
  · intro s s' hs hs' hf
    exact huniq _ _ (hcomp s hs hf) (hcomp s' hs' hf)

/-! ### A binary operation on classes -/

/-- The relation `(x, y) ≈ (x', y')` when `x ∼ x'` and `y ∼ y'`. -/
def pairRelation (r : Setoid X) : Setoid (X × X) where
  r a b := r a.1 b.1 ∧ r a.2 b.2
  iseqv := ⟨fun _ => ⟨r.refl _, r.refl _⟩, fun h => ⟨r.symm h.1, r.symm h.2⟩,
    fun h h' => ⟨r.trans h.1 h'.1, r.trans h.2 h'.2⟩⟩

/-- The map `p (x, y) = ([x], [y])`. -/
def pairProj (r : Setoid X) (a : X × X) : Quotient r × Quotient r := (proj r a.1, proj r a.2)

/-- `p` induces a bijection from the classes of `≈` to the pairs of classes. -/
theorem exists_theta (r : Setoid X) : ∃ θ : Quotient (pairRelation r) → Quotient r × Quotient r,
    (∀ a, θ (proj (pairRelation r) a) = pairProj r a) ∧ Function.Bijective θ := by
  -- `≈` is the kernel of `p`
  have hker : ∀ a b, pairRelation r a b ↔ pairProj r a = pairProj r b := by
    intro a b
    rw [pairProj, pairProj, Prod.mk.injEq, proj_eq, proj_eq]
    rfl
  have hsurj : Function.Surjective (pairProj r) := by
    rintro ⟨C, D⟩
    obtain ⟨x, rfl⟩ := proj_surjective r C
    obtain ⟨y, rfl⟩ := proj_surjective r D
    exact ⟨(x, y), rfl⟩
  obtain ⟨h1, -, h3⟩ := (maps_on_classes (pairRelation r) (pairProj r)).1
  obtain ⟨θ, hθ⟩ := h1.mpr fun a b h => (hker a b).mp h
  obtain ⟨-, hs, -, hi⟩ := h3 θ (funext hθ)
  exact ⟨θ, hθ, hi.mpr hker, hs.mpr hsurj⟩

/-- Atom `grp.order.well-defined-operation.proof-product-relation`. With `h (x, y) = [x y]`, an
operation `μ` on the classes corresponds to the map `ν = μ ∘ θ` on the classes of `≈` with
`ν ∘ π = h`. By the theorem on maps on classes `ν` exists, and is unique, exactly when `h` is
constant on the classes of `≈`, which is compatibility. -/
theorem operation_on_classes (r : Setoid X) (op : X → X → X) :
    ((∃ μ : Quotient r → Quotient r → Quotient r,
        ∀ x y, μ (proj r x) (proj r y) = proj r (op x y)) ↔
      ∀ x x' y y', r x x' → r y y' → r (op x y) (op x' y')) ∧
    ∀ μ μ' : Quotient r → Quotient r → Quotient r,
      (∀ x y, μ (proj r x) (proj r y) = proj r (op x y)) →
      (∀ x y, μ' (proj r x) (proj r y) = proj r (op x y)) → μ = μ' := by
  obtain ⟨θ, hθ, hbij⟩ := exists_theta r
  let h : X × X → Quotient r := fun a => proj r (op a.1 a.2)
  obtain ⟨hex, huniq, -⟩ := (maps_on_classes (pairRelation r) h).1
  -- constancy of `h` on the classes of `≈` is compatibility
  have hb : ConstantOnClasses (pairRelation r) h ↔
      ∀ x x' y y', r x x' → r y y' → r (op x y) (op x' y') :=
    ⟨fun H x x' y y' hx hy => proj_eq.mp (H (x, y) (x', y') ⟨hx, hy⟩),
      fun H a b hab => proj_eq.mpr (H _ _ _ _ hab.1 hab.2)⟩
  -- `μ` satisfies its equation exactly when `ν = μ ∘ θ` satisfies `ν ∘ π = h`
  have htrans : ∀ μ : Quotient r → Quotient r → Quotient r,
      (∀ x y, μ (proj r x) (proj r y) = proj r (op x y)) ↔
        ∀ a, (Function.uncurry μ ∘ θ) (proj (pairRelation r) a) = h a := by
    intro μ
    constructor
    · intro H a
      rw [Function.comp_apply, hθ]
      exact H a.1 a.2
    · intro H x y
      have := H (x, y)
      rw [Function.comp_apply, hθ] at this
      exact this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨μ, hμ⟩
    exact hb.mp (hex.mp ⟨_, (htrans μ).mp hμ⟩)
  · intro H
    obtain ⟨ν, hν⟩ := hex.mpr (hb.mpr H)
    obtain ⟨θ', hθ'θ, -⟩ := Function.bijective_iff_has_inverse.mp hbij
    refine ⟨fun C D => ν (θ' (C, D)), (htrans fun C D => ν (θ' (C, D))).mpr fun a => ?_⟩
    change ν (θ' (θ (proj (pairRelation r) a))) = h a
    rw [hθ'θ, hν]
  · intro μ μ' hμ hμ'
    have heq := huniq (Function.uncurry μ ∘ θ) (Function.uncurry μ' ∘ θ)
      (funext ((htrans μ).mp hμ)) (funext ((htrans μ').mp hμ'))
    have hun : Function.uncurry μ = Function.uncurry μ' := hbij.2.injective_comp_right heq
    funext C D
    exact congrFun hun (C, D)

end Arche.Lessons.GroupProofs.Order.MapsOnClasses
