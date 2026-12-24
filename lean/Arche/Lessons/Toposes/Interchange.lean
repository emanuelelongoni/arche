import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Tactic

/-!
The interchange law. In Lean `f ≫ g` is the prose `g ∘ f`, so the vertical composition `β · α` is `α ≫ β`.
Mathlib's horizontal composition, its interchange law, its bicategories and its strict bicategory of
categories are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Toposes.Interchange

open CategoryTheory

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

/-! ### Two-categories -/

/-- cat.two.category. The laws for two-cells compare two-cells between arrows that are equal by the laws
for arrows, so they are stated with `HEq`. -/
structure TwoCategory (O : Type u) where
  Hom : O → O → Type u₁
  cat : ∀ A B, Category.{v} (Hom A B)
  comp : ∀ A B C, Hom B C × Hom A B ⥤ Hom A C
  one : ∀ A, Hom A A
  assoc : ∀ {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    (comp A B D).obj ((comp B C D).obj (h, g), f) = (comp A C D).obj (h, (comp A B C).obj (g, f))
  assoc_cell : ∀ {A B C D} {h h' : Hom C D} {g g' : Hom B C} {f f' : Hom A B}
    (γ : h ⟶ h') (β : g ⟶ g') (α : f ⟶ f'),
    HEq ((comp A B D).map (X := ((comp B C D).obj (h, g), f)) (Y := ((comp B C D).obj (h', g'), f'))
        ((comp B C D).map (X := (h, g)) (Y := (h', g')) (γ, β), α))
      ((comp A C D).map (X := (h, (comp A B C).obj (g, f))) (Y := (h', (comp A B C).obj (g', f')))
        (γ, (comp A B C).map (X := (g, f)) (Y := (g', f')) (β, α)))
  one_comp : ∀ {A B} (f : Hom A B), (comp A B B).obj (one B, f) = f
  comp_one : ∀ {A B} (f : Hom A B), (comp A A B).obj (f, one A) = f
  one_cell : ∀ {A B} {f f' : Hom A B} (α : f ⟶ f'),
    HEq ((comp A B B).map (X := (one B, f)) (Y := (one B, f')) (𝟙 (one B), α)) α
  cell_one : ∀ {A B} {f f' : Hom A B} (α : f ⟶ f'),
    HEq ((comp A A B).map (X := (f, one A)) (Y := (f', one A)) (α, 𝟙 (one A))) α

attribute [instance] TwoCategory.cat

/-! ### Steps 1 and 2 -/

section Functors

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
  {D : Type u₄} [Category.{v₄} D]
  {F F' F'' : A ⥤ B} {G G' G'' : B ⥤ C} {K K' : C ⥤ D}

/-- Step 1. The two expressions in (a) are equal: the naturality square of `β` at `α_a`. -/
theorem two_values (α : F ⟶ F') (β : G ⟶ G') (a : A) :
    G.map (α.app a) ≫ β.app (F'.obj a) = β.app (F.obj a) ≫ G'.map (α.app a) :=
  β.naturality (α.app a)

/-- Step 1. The transformation `β * α : GF ⟹ G'F'`. -/
def side (β : G ⟶ G') (α : F ⟶ F') : F ⋙ G ⟶ F' ⋙ G' where
  app a := G.map (α.app a) ≫ β.app (F'.obj a)
  naturality a b u := by
    change G.map (F.map u) ≫ G.map (α.app b) ≫ β.app (F'.obj b) =
      (G.map (α.app a) ≫ β.app (F'.obj a)) ≫ G'.map (F'.map u)
    calc
      _ = G.map (F.map u ≫ α.app b) ≫ β.app (F'.obj b) := by rw [G.map_comp, Category.assoc]
      _ = G.map (α.app a ≫ F'.map u) ≫ β.app (F'.obj b) := by rw [α.naturality]
      _ = G.map (α.app a) ≫ G.map (F'.map u) ≫ β.app (F'.obj b) := by rw [G.map_comp, Category.assoc]
      _ = _ := by rw [β.naturality, Category.assoc]

/-- Step 2. The interchange law. -/
theorem interchange (α : F ⟶ F') (α' : F' ⟶ F'') (β : G ⟶ G') (β' : G' ⟶ G'') :
    side (β ≫ β') (α ≫ α') = side β α ≫ side β' α' := by
  ext a
  change G.map (α.app a ≫ α'.app a) ≫ β.app (F''.obj a) ≫ β'.app (F''.obj a) =
    (G.map (α.app a) ≫ β.app (F'.obj a)) ≫ G'.map (α'.app a) ≫ β'.app (F''.obj a)
  -- The two arrows in the middle.
  have middle := two_values α' β a
  calc
    _ = G.map (α.app a) ≫ (G.map (α'.app a) ≫ β.app (F''.obj a)) ≫ β'.app (F''.obj a) := by
      rw [G.map_comp]; simp only [Category.assoc]
    _ = _ := by rw [middle]; simp only [Category.assoc]

theorem side_one : side (𝟙 G) (𝟙 F) = 𝟙 (F ⋙ G) := by
  ext a
  change G.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
  rw [G.map_id, Category.comp_id]

/-- Step 3. Both ways to compose three transformations have the same value at `a`. -/
theorem side_assoc (α : F ⟶ F') (β : G ⟶ G') (γ : K ⟶ K') : side (side γ β) α = side γ (side β α) := by
  ext a
  change K.map (G.map (α.app a)) ≫ K.map (β.app (F'.obj a)) ≫ γ.app (G'.obj (F'.obj a)) =
    K.map (G.map (α.app a) ≫ β.app (F'.obj a)) ≫ γ.app (G'.obj (F'.obj a))
  rw [K.map_comp, Category.assoc]

theorem one_side (α : F ⟶ F') : side (𝟙 (𝟭 B)) α = α := by
  ext a
  exact Category.comp_id _

theorem side_one' (α : F ⟶ F') : side α (𝟙 (𝟭 A)) = α := by
  ext a
  change F.map (𝟙 a) ≫ α.app a = α.app a
  rw [F.map_id, Category.id_comp]

end Functors

/-! ### Step 3 -/

/-- Step 3. Small categories, functors and natural transformations. -/
def small : TwoCategory.{max u v, max (u + 1) (v + 1), max u v} Cat.{v, u} where
  Hom A B := A ⥤ B
  cat _ _ := inferInstance
  comp _ _ _ :=
    { obj p := p.2 ⋙ p.1
      map t := side t.1 t.2
      map_id _ := side_one
      map_comp s t := interchange s.2 t.2 s.1 t.1 }
  one A := 𝟭 A
  assoc _ _ _ := rfl
  assoc_cell γ β α := heq_of_eq (side_assoc α β γ)
  one_comp _ := rfl
  comp_one _ := rfl
  one_cell α := heq_of_eq (one_side α)
  cell_one α := heq_of_eq (side_one' α)

/-! ### Step 4 -/

section Cells

variable {O : Type u} (T : TwoCategory.{v, u, u₁} O) (A : O)

/-- The two-cells `1_A ⟹ 1_A`. -/
abbrev Cells := T.one A ⟶ T.one A

/-- The arrow `1_A 1_A` is `1_A`. -/
theorem square_one : (T.comp A A A).obj (T.one A, T.one A) = T.one A := T.one_comp _

/-- `α * β` for two-cells of `1_A`, read as a two-cell of `1_A` through `1_A 1_A = 1_A`. -/
def star (α β : Cells T A) : Cells T A :=
  eqToHom (square_one T A).symm ≫
    (T.comp A A A).map (X := (T.one A, T.one A)) (Y := (T.one A, T.one A)) (α, β) ≫
    eqToHom (square_one T A)

theorem star_heq (α β : Cells T A) :
    HEq (star T A α β)
      ((T.comp A A A).map (X := (T.one A, T.one A)) (Y := (T.one A, T.one A)) (α, β)) := by
  simp [star]

/-- The interchange law for `1_A`. -/
theorem star_interchange (α α' β β' : Cells T A) :
    star T A (α ≫ α') (β ≫ β') = star T A α β ≫ star T A α' β' := by
  have law : (T.comp A A A).map (X := (T.one A, T.one A)) (Y := (T.one A, T.one A)) (α ≫ α', β ≫ β') =
      (T.comp A A A).map (X := (T.one A, T.one A)) (Y := (T.one A, T.one A)) (α, β) ≫
        (T.comp A A A).map (X := (T.one A, T.one A)) (Y := (T.one A, T.one A)) (α', β') :=
    (T.comp A A A).map_comp (X := (T.one A, T.one A)) (Y := (T.one A, T.one A)) (Z := (T.one A, T.one A))
      (α, β) (α', β')
  unfold star
  rw [law]
  simp

/-- The identity two-cell is neutral for `*`. -/
theorem star_one (α : Cells T A) : star T A α (𝟙 _) = α :=
  eq_of_heq ((star_heq T A _ _).trans (T.cell_one α))

theorem one_star (α : Cells T A) : star T A (𝟙 _) α = α :=
  eq_of_heq ((star_heq T A _ _).trans (T.one_cell α))

/-- Step 4, the first chain of equations: `α * β = α · β`. -/
theorem star_first (α β : Cells T A) : star T A α β = β ≫ α := by
  calc
    star T A α β = star T A (𝟙 _ ≫ α) (β ≫ 𝟙 _) := by rw [Category.id_comp, Category.comp_id]
    _ = star T A (𝟙 _) β ≫ star T A α (𝟙 _) := star_interchange T A _ _ _ _
    _ = β ≫ α := by rw [one_star, star_one]

/-- Step 4, the second chain of equations: `α * β = β · α`. -/
theorem star_second (α β : Cells T A) : star T A α β = α ≫ β := by
  calc
    star T A α β = star T A (α ≫ 𝟙 _) (𝟙 _ ≫ β) := by rw [Category.id_comp, Category.comp_id]
    _ = star T A α (𝟙 _) ≫ star T A (𝟙 _) β := star_interchange T A _ _ _ _
    _ = α ≫ β := by rw [one_star, star_one]

/-- The commutative monoid of (d), with `α β = β · α` the vertical composition. -/
@[reducible] def monoid : CommMonoid (Cells T A) where
  mul α β := β ≫ α
  one := 𝟙 _
  mul_assoc _ _ _ := (Category.assoc _ _ _).symm
  one_mul := Category.comp_id
  mul_one := Category.id_comp
  mul_comm α β := (star_first T A α β).symm.trans (star_second T A α β)

end Cells

/-- cat.two.interchange.proof, parts (a) to (d). -/
theorem interchange_law :
    -- (a)
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
      {F F' : A ⥤ B} {G G' : B ⥤ C} (α : F ⟶ F') (β : G ⟶ G'), ∃ t : F ⋙ G ⟶ F' ⋙ G', ∀ a,
        t.app a = G.map (α.app a) ≫ β.app (F'.obj a) ∧ t.app a = β.app (F.obj a) ≫ G'.map (α.app a)) ∧
    -- (b)
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
      {F F' F'' : A ⥤ B} {G G' G'' : B ⥤ C},
      (∀ (α : F ⟶ F') (α' : F' ⟶ F'') (β : G ⟶ G') (β' : G' ⟶ G''),
        side (β ≫ β') (α ≫ α') = side β α ≫ side β' α') ∧ side (𝟙 G) (𝟙 F) = 𝟙 (F ⋙ G)) ∧
    -- (c)
    (∃ T : TwoCategory.{max u v, max (u + 1) (v + 1), max u v} Cat.{v, u}, T = small ∧
      ∀ A B : Cat.{v, u}, T.Hom A B = (A ⥤ B)) ∧
    -- (d)
    ∀ {O : Type u} (T : TwoCategory.{v, u, u₁} O) (A : O), ∃ M : CommMonoid (Cells T A),
      M.one = 𝟙 (T.one A) ∧ ∀ α β : Cells T A, M.mul α β = β ≫ α ∧
        HEq ((T.comp A A A).map (X := (T.one A, T.one A)) (Y := (T.one A, T.one A)) (α, β)) (β ≫ α) :=
  ⟨fun α β => ⟨side β α, fun a => ⟨rfl, two_values α β a⟩⟩, fun {_ _ _ _ _ _ _ _ _ _ _ _} =>
    ⟨interchange, side_one⟩, ⟨small, rfl, fun _ _ => rfl⟩, fun T A => ⟨monoid T A, rfl, fun α β =>
      ⟨rfl, (star_heq T A α β).symm.trans (heq_of_eq (star_first T A α β))⟩⟩⟩

end Arche.Lessons.Toposes.Interchange
