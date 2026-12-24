import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic

/-! Day's convolution of functors `𝓒ᵒᵖ ⥤ Set` for a small monoidal category `𝓒`, by explicit
quotient sets. Mathlib's Day convolution is not used. -/

set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite
namespace Arche.Lessons.Monoidal.Day
universe u
variable {C : Type u} [SmallCategory C]

/-! ### Functors to sets, written with elements -/

/-- The action `F(f) : F(Y) → F(X)` of an arrow `f : X ⟶ Y`. -/
def act (F : Cᵒᵖ ⥤ Type u) {X Y : C} (f : X ⟶ Y) (y : F.obj (op Y)) : F.obj (op X) := F.map f.op y

/-- The value of a natural transformation at an element. -/
def ap {F G : Cᵒᵖ ⥤ Type u} (θ : F ⟶ G) {X : C} (x : F.obj (op X)) : G.obj (op X) := θ.app (op X) x

lemma act_id (F : Cᵒᵖ ⥤ Type u) {X : C} (x : F.obj (op X)) : act F (𝟙 X) x = x := by simp [act]
lemma act_comp (F : Cᵒᵖ ⥤ Type u) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (z : F.obj (op Z)) :
    act F (f ≫ g) z = act F f (act F g z) := by simp [act]
lemma act_yoneda {A X Y : C} (f : X ⟶ Y) (s : Y ⟶ A) : act (yoneda.obj A) f s = f ≫ s := rfl

lemma ap_act {F G : Cᵒᵖ ⥤ Type u} (θ : F ⟶ G) {X Y : C} (f : X ⟶ Y) (y : F.obj (op Y)) :
    ap θ (act F f y) = act G f (ap θ y) :=
  ConcreteCategory.congr_hom (θ.naturality f.op) y
lemma ap_id {F : Cᵒᵖ ⥤ Type u} {X : C} (x : F.obj (op X)) : ap (𝟙 F) x = x := rfl
lemma ap_comp {F G H : Cᵒᵖ ⥤ Type u} (θ : F ⟶ G) (η : G ⟶ H) {X : C} (x : F.obj (op X)) :
    ap (θ ≫ η) x = ap η (ap θ x) := rfl

lemma nat_ext {F G : Cᵒᵖ ⥤ Type u} {θ η : F ⟶ G}
    (h : ∀ (X : C) (x : F.obj (op X)), ap θ x = ap η x) : θ = η := by
  ext X x
  exact h X.unop x

/-- A natural transformation from its values. -/
def mkHom {F G : Cᵒᵖ ⥤ Type u} (φ : ∀ X : C, F.obj (op X) → G.obj (op X))
    (h : ∀ {X Y : C} (f : X ⟶ Y) (y : F.obj (op Y)), φ X (act F f y) = act G f (φ Y y)) :
    F ⟶ G where
  app X := TypeCat.ofHom (φ X.unop)
  naturality X Y f := by ext x; exact h f.unop x

/-- A natural isomorphism from a natural family of bijections. -/
def mkIso {F G : Cᵒᵖ ⥤ Type u} (φ : ∀ X : C, F.obj (op X) ≃ G.obj (op X))
    (h : ∀ {X Y : C} (f : X ⟶ Y) (y : F.obj (op Y)), φ X (act F f y) = act G f (φ Y y)) :
    F ≅ G where
  hom := mkHom (fun X => φ X) h
  inv := mkHom (fun X => (φ X).symm) fun {X Y} f y => by
    rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]
  hom_inv_id := nat_ext fun X x => (φ X).symm_apply_apply x
  inv_hom_id := nat_ext fun X x => (φ X).apply_symm_apply x

lemma ap_mkIso {F G : Cᵒᵖ ⥤ Type u} (φ : ∀ X : C, F.obj (op X) ≃ G.obj (op X)) (h) {X : C}
    (x : F.obj (op X)) : ap (mkIso φ h).hom x = φ X x := rfl

/-! ### The convolution -/

variable [MonoidalCategory C]

/-- The tuples `(A, B, f, a, b)`. -/
structure Tuple (F G : Cᵒᵖ ⥤ Type u) (X : C) where
  A : C
  B : C
  f : X ⟶ A ⊗ B
  a : F.obj (op A)
  b : G.obj (op B)

/-- The relation that generates the equivalence relation. -/
inductive Rel (F G : Cᵒᵖ ⥤ Type u) (X : C) : Tuple F G X → Tuple F G X → Prop
  | move {A A' B B' : C} (f : X ⟶ A ⊗ B) (u : A ⟶ A') (v : B ⟶ B') (a' : F.obj (op A'))
      (b' : G.obj (op B')) :
      Rel F G X ⟨A', B', f ≫ (u ⊗ₘ v), a', b'⟩ ⟨A, B, f, act F u a', act G v b'⟩

/-- The set `(F ⋆ G)(X)`: tuples modulo the equivalence relation that is generated. -/
def Conv (F G : Cᵒᵖ ⥤ Type u) (X : C) : Type u := Quot (Rel F G X)

/-- The convolution `F ⋆ G`. An arrow `g` acts by `[f; a, b] ↦ [fg; a, b]`. -/
def conv (F G : Cᵒᵖ ⥤ Type u) : Cᵒᵖ ⥤ Type u where
  obj X := Conv F G X.unop
  map {X Y} g := TypeCat.ofHom (Quot.lift
    (fun t => (Quot.mk _ ⟨t.A, t.B, g.unop ≫ t.f, t.a, t.b⟩ : Conv F G Y.unop)) fun _ _ r => by
      obtain ⟨f, u, v, a', b'⟩ := r
      dsimp only
      rw [← Category.assoc]
      exact Quot.sound (.move _ u v a' b'))
  map_id X := by
    ext x
    obtain ⟨A, B, f, a, b⟩ := x
    exact congrArg (fun f => (Quot.mk _ ⟨A, B, f, a, b⟩ : Conv F G X.unop)) (Category.id_comp f)
  map_comp {X Y Z} g h := by
    ext x
    obtain ⟨A, B, f, a, b⟩ := x
    exact congrArg (fun f => (Quot.mk _ ⟨A, B, f, a, b⟩ : Conv F G Z.unop))
      (Category.assoc h.unop g.unop f)

variable {F G H K F' G' H' : Cᵒᵖ ⥤ Type u}

/-- The class `[f; a, b]`. -/
def cls {X A B : C} (f : X ⟶ A ⊗ B) (a : F.obj (op A)) (b : G.obj (op B)) :
    (conv F G).obj (op X) := Quot.mk (Rel F G X) ⟨A, B, f, a, b⟩

lemma sound {X A A' B B' : C} (f : X ⟶ A ⊗ B) (u : A ⟶ A') (v : B ⟶ B') (a' : F.obj (op A'))
    (b' : G.obj (op B')) : cls (f ≫ (u ⊗ₘ v)) a' b' = cls f (act F u a') (act G v b') :=
  Quot.sound (.move f u v a' b')

lemma sound_left {X A A' B : C} (f : X ⟶ A ⊗ B) (u : A ⟶ A') (a' : F.obj (op A'))
    (b : G.obj (op B)) : cls (f ≫ (u ⊗ₘ 𝟙 B)) a' b = cls f (act F u a') b := by
  rw [sound, act_id]

lemma sound_right {X A B B' : C} (f : X ⟶ A ⊗ B) (v : B ⟶ B') (a : F.obj (op A))
    (b' : G.obj (op B')) : cls (f ≫ (𝟙 A ⊗ₘ v)) a b' = cls f a (act G v b') := by
  rw [sound, act_id]

/-- A map on classes from a map on tuples. -/
def desc {X : C} {T : Type u}
    (φ : ∀ {A B : C}, (X ⟶ A ⊗ B) → F.obj (op A) → G.obj (op B) → T)
    (h : ∀ {A A' B B' : C} (f : X ⟶ A ⊗ B) (u : A ⟶ A') (v : B ⟶ B') (a' : F.obj (op A'))
      (b' : G.obj (op B')), φ (f ≫ (u ⊗ₘ v)) a' b' = φ f (act F u a') (act G v b')) :
    (conv F G).obj (op X) → T :=
  Quot.lift (fun t => φ t.f t.a t.b) fun _ _ r => by
    obtain ⟨f, u, v, a', b'⟩ := r
    exact h f u v a' b'

@[elab_as_elim]
lemma conv_ind {X : C} {p : (conv F G).obj (op X) → Prop} (x : (conv F G).obj (op X))
    (h : ∀ {A B : C} (f : X ⟶ A ⊗ B) (a : F.obj (op A)) (b : G.obj (op B)), p (cls f a b)) : p x :=
  Quot.ind (fun t => h t.f t.a t.b) x

lemma act_cls {X Y A B : C} (g : Y ⟶ X) (f : X ⟶ A ⊗ B) (a : F.obj (op A)) (b : G.obj (op B)) :
    act (conv F G) g (cls f a b) = cls (g ≫ f) a b := rfl

/-- `(θ ⋆ θ')[f; a, b] = [f; θ(a), θ'(b)]`. -/
def convMap (θ : F ⟶ F') (θ' : G ⟶ G') : conv F G ⟶ conv F' G' :=
  mkHom (fun X => desc (fun f a b => cls f (ap θ a) (ap θ' b)) fun f u v a' b' => by
    rw [sound, ap_act, ap_act]) fun f y => conv_ind y (fun _ _ _ => rfl)

lemma ap_convMap (θ : F ⟶ F') (θ' : G ⟶ G') {X A B : C} (f : X ⟶ A ⊗ B) (a : F.obj (op A))
    (b : G.obj (op B)) :
    ap (convMap θ θ') (X := X) (cls f a b) = (cls f (ap θ a) (ap θ' b)) :=
  rfl

/-! ### Step 1. The universal property -/

variable (F G H) in
/-- Families of maps `t_{A,B} : F(A) × G(B) → H(A ⊗ B)` that are natural in `A` and `B`. -/
@[ext] structure Family where
  t : ∀ A B : C, F.obj (op A) → G.obj (op B) → H.obj (op (A ⊗ B))
  natural : ∀ {A A' B B' : C} (u : A ⟶ A') (v : B ⟶ B') (a' : F.obj (op A')) (b' : G.obj (op B')),
    t A B (act F u a') (act G v b') = act H (u ⊗ₘ v) (t A' B' a' b')

/-- cat.monoidal.day (a): `θ` corresponds to `t_{A,B}(a,b) = θ([1; a, b])`. -/
def universal : (conv F G ⟶ H) ≃ Family F G H where
  toFun θ :=
    { t := fun A B a b => ap θ (cls (𝟙 (A ⊗ B)) a b)
      natural := fun u v a' b' => by
        rw [← ap_act, act_cls, ← sound, Category.id_comp, Category.comp_id] }
  invFun t := mkHom (fun X => desc (fun f a b => act H f (t.t _ _ a b)) fun f u v a' b' => by
    rw [act_comp, t.natural]) fun g y => conv_ind y (fun f a b => act_comp H g f _)
  left_inv θ := nat_ext fun X x => conv_ind x (fun f a b => by
    change act H f (ap θ (cls (𝟙 _) a b)) = _
    rw [← ap_act, act_cls, Category.comp_id])
  right_inv t := by
    ext A B a b
    exact act_id H _

/-! ### Step 2. Representable functors -/

/-- cat.monoidal.day (c): `[f; a, b] ↦ (a ⊗ b) f`, with the inverse `h ↦ [h; 1, 1]`. -/
def representable (A B : C) :
    conv (yoneda.obj A) (yoneda.obj B) ≅ yoneda.obj (A ⊗ B) :=
  mkIso (fun X =>
    { toFun := desc (F := yoneda.obj A) (G := yoneda.obj B) (T := (X ⟶ A ⊗ B))
        (fun {A' B'} f (a : A' ⟶ A) (b : B' ⟶ B) => f ≫ (a ⊗ₘ b))
        fun f u v a' b' => by
          rw [act_yoneda, act_yoneda, Category.assoc, tensorHom_comp_tensorHom]
      invFun := fun (h : X ⟶ A ⊗ B) =>
        (cls (F := yoneda.obj A) (G := yoneda.obj B) h (𝟙 A) (𝟙 B))
      left_inv := fun x => conv_ind x (fun {A' B'} f (a : A' ⟶ A) (b : B' ⟶ B) => by
        change cls (F := yoneda.obj A) (G := yoneda.obj B) (f ≫ (a ⊗ₘ b)) (𝟙 A) (𝟙 B) = _
        rw [sound, act_yoneda, act_yoneda, Category.comp_id, Category.comp_id])
      right_inv := fun (h : X ⟶ A ⊗ B) => by
        change h ≫ (𝟙 A ⊗ₘ 𝟙 B) = h
        rw [id_tensorHom_id, Category.comp_id] })
    fun g y => conv_ind y (fun {A' B'} f (a : A' ⟶ A) (b : B' ⟶ B) =>
      Category.assoc g f (a ⊗ₘ b))

/-- The isomorphism in (c) is natural in `A` and `B`. -/
lemma representable_natural {A A' B B' : C} (u : A ⟶ A') (v : B ⟶ B') :
    convMap (yoneda.map u) (yoneda.map v) ≫ (representable A' B').hom =
      (representable A B).hom ≫ yoneda.map (u ⊗ₘ v) :=
  nat_ext fun X x => conv_ind x (fun {A₁ B₁} f (a : A₁ ⟶ A) (b : B₁ ⟶ B) => by
    change f ≫ ((a ≫ u) ⊗ₘ (b ≫ v)) = (f ≫ (a ⊗ₘ b)) ≫ (u ⊗ₘ v)
    rw [Category.assoc, tensorHom_comp_tensorHom])

/-! ### Step 3. Normal forms -/

/-- Triples `(f; a, b, c)`, with `f : X ⟶ P A B D` for a bracketing `P` of three factors. -/
structure Triple (P : C → C → C → C) (F G H : Cᵒᵖ ⥤ Type u) (X : C) where
  {A B D : C}
  f : X ⟶ P A B D
  a : F.obj (op A)
  b : G.obj (op B)
  c : H.obj (op D)

/-- The relation for triples with `f : X ⟶ (A ⊗ B) ⊗ D`. -/
inductive RelL (F G H : Cᵒᵖ ⥤ Type u) (X : C) :
    Triple (fun A B D => (A ⊗ B) ⊗ D) F G H X → Triple (fun A B D => (A ⊗ B) ⊗ D) F G H X → Prop
  | move {A A' B B' D D' : C} (f : X ⟶ (A ⊗ B) ⊗ D) (u : A ⟶ A') (v : B ⟶ B') (w : D ⟶ D')
      (a' : F.obj (op A')) (b' : G.obj (op B')) (c' : H.obj (op D')) :
      RelL F G H X ⟨f ≫ ((u ⊗ₘ v) ⊗ₘ w), a', b', c'⟩ ⟨f, act F u a', act G v b', act H w c'⟩

/-- The relation for triples with `f : X ⟶ A ⊗ (B ⊗ D)`. -/
inductive RelR (F G H : Cᵒᵖ ⥤ Type u) (X : C) :
    Triple (fun A B D => A ⊗ (B ⊗ D)) F G H X → Triple (fun A B D => A ⊗ (B ⊗ D)) F G H X → Prop
  | move {A A' B B' D D' : C} (f : X ⟶ A ⊗ (B ⊗ D)) (u : A ⟶ A') (v : B ⟶ B') (w : D ⟶ D')
      (a' : F.obj (op A')) (b' : G.obj (op B')) (c' : H.obj (op D')) :
      RelR F G H X ⟨f ≫ (u ⊗ₘ (v ⊗ₘ w)), a', b', c'⟩ ⟨f, act F u a', act G v b', act H w c'⟩

/-- The class of `(f; a, b, c)`, `f : X ⟶ (A ⊗ B) ⊗ D`. -/
def triL {X A B D : C} (f : X ⟶ (A ⊗ B) ⊗ D) (a : F.obj (op A)) (b : G.obj (op B))
    (c : H.obj (op D)) : Quot (RelL F G H X) := Quot.mk _ ⟨f, a, b, c⟩
/-- The class of `(f; a, b, c)`, `f : X ⟶ A ⊗ (B ⊗ D)`. -/
def triR {X A B D : C} (f : X ⟶ A ⊗ (B ⊗ D)) (a : F.obj (op A)) (b : G.obj (op B))
    (c : H.obj (op D)) : Quot (RelR F G H X) := Quot.mk _ ⟨f, a, b, c⟩

lemma triL_sound {X A A' B B' D D' : C} (f : X ⟶ (A ⊗ B) ⊗ D) (u : A ⟶ A') (v : B ⟶ B')
    (w : D ⟶ D') (a' : F.obj (op A')) (b' : G.obj (op B')) (c' : H.obj (op D')) :
    triL (f ≫ ((u ⊗ₘ v) ⊗ₘ w)) a' b' c' = triL f (act F u a') (act G v b') (act H w c') :=
  Quot.sound (.move f u v w a' b' c')
lemma triR_sound {X A A' B B' D D' : C} (f : X ⟶ A ⊗ (B ⊗ D)) (u : A ⟶ A') (v : B ⟶ B')
    (w : D ⟶ D') (a' : F.obj (op A')) (b' : G.obj (op B')) (c' : H.obj (op D')) :
    triR (f ≫ (u ⊗ₘ (v ⊗ₘ w))) a' b' c' = triR f (act F u a') (act G v b') (act H w c') :=
  Quot.sound (.move f u v w a' b' c')

/-- An inner arrow is moved to the outermost one. -/
lemma inner_left {X Z A B D : C} (f : X ⟶ Z ⊗ D) (g : Z ⟶ A ⊗ B) (a : F.obj (op A))
    (b : G.obj (op B)) (c : H.obj (op D)) :
    cls (F := conv F G) (G := H) f (cls g a b) c =
      cls (F := conv F G) (G := H) (f ≫ (g ⊗ₘ 𝟙 D)) (cls (𝟙 (A ⊗ B)) a b) c := by
  rw [sound_left, act_cls, Category.comp_id]

lemma inner_right {X Z A B D : C} (f : X ⟶ A ⊗ Z) (g : Z ⟶ B ⊗ D) (a : F.obj (op A))
    (b : G.obj (op B)) (c : H.obj (op D)) :
    cls (F := F) (G := conv G H) f a (cls g b c) =
      cls (F := F) (G := conv G H) (f ≫ (𝟙 A ⊗ₘ g)) a
        (cls (𝟙 (B ⊗ D)) b c) := by
  rw [sound_right, act_cls, Category.comp_id]

/-- The change of the inner representative `[1; a, b]`. -/
lemma act_one {A A' B B' : C} (u : A ⟶ A') (v : B ⟶ B') (a' : F.obj (op A')) (b' : G.obj (op B')) :
    act (conv F G) (u ⊗ₘ v) (cls (𝟙 (A' ⊗ B')) a' b') =
      (cls (𝟙 (A ⊗ B)) (act F u a') (act G v b')) := by
  rw [act_cls, Category.comp_id, ← sound, Category.id_comp]

/-- Step 3. The elements of `((F ⋆ G) ⋆ H)(X)` are the classes of triples, by
`(f; a, b, c) ↦ [f; [1; a, b], c]`. -/
def normalL (X : C) : Quot (RelL F G H X) ≃ (conv (conv F G) H).obj (op X) where
  toFun := Quot.lift (fun t => cls (F := conv F G) (G := H) t.f
      (cls (𝟙 (t.A ⊗ t.B)) t.a t.b) t.c) fun _ _ r => by
    obtain ⟨f, u, v, w, a', b', c'⟩ := r
    dsimp only
    rw [sound, act_one]
  invFun := desc (F := conv F G) (G := H)
    (fun {Z D} f p c => desc (F := F) (G := G)
      (fun g a b => triL (H := H) (f ≫ (g ⊗ₘ 𝟙 D)) a b c)
      (fun g u v a' b' => by
        have h : f ≫ ((g ≫ (u ⊗ₘ v)) ⊗ₘ 𝟙 D) = (f ≫ (g ⊗ₘ 𝟙 D)) ≫ ((u ⊗ₘ v) ⊗ₘ 𝟙 D) := by
          rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
        rw [h, triL_sound, act_id]) p)
    fun {Z Z' D D'} f u v p c => conv_ind p (fun {A B} g a b => by
      change triL ((f ≫ (u ⊗ₘ v)) ≫ (g ⊗ₘ 𝟙 D')) a b c =
        triL (f ≫ ((u ≫ g) ⊗ₘ 𝟙 D)) a b (act H v c)
      have h : (f ≫ (u ⊗ₘ v)) ≫ (g ⊗ₘ 𝟙 D') =
          (f ≫ ((u ≫ g) ⊗ₘ 𝟙 D)) ≫ ((𝟙 A ⊗ₘ 𝟙 B) ⊗ₘ v) := by
        rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          id_tensorHom_id, Category.comp_id, Category.comp_id, Category.id_comp]
      rw [h, triL_sound, act_id, act_id])
  left_inv x := by
    obtain ⟨f, a, b, c⟩ := x
    change triL (f ≫ (𝟙 _ ⊗ₘ 𝟙 _)) a b c = triL f a b c
    rw [id_tensorHom_id, Category.comp_id]
  right_inv x := conv_ind x (fun f p c => conv_ind p (fun g a b => (inner_left f g a b c).symm))

/-- Step 3 for the other bracketing: `(f; a, b, c) ↦ [f; a, [1; b, c]]`. -/
def normalR (X : C) : Quot (RelR F G H X) ≃ (conv F (conv G H)).obj (op X) where
  toFun := Quot.lift (fun t => cls (F := F) (G := conv G H) t.f t.a
      (cls (𝟙 (t.B ⊗ t.D)) t.b t.c)) fun _ _ r => by
    obtain ⟨f, u, v, w, a', b', c'⟩ := r
    dsimp only
    rw [sound, act_one]
  invFun := desc (F := F) (G := conv G H)
    (fun {A Z} f a p => desc (F := G) (G := H)
      (fun g b c => triR (F := F) (f ≫ (𝟙 A ⊗ₘ g)) a b c)
      (fun g u v b' c' => by
        have h : f ≫ (𝟙 A ⊗ₘ (g ≫ (u ⊗ₘ v))) = (f ≫ (𝟙 A ⊗ₘ g)) ≫ (𝟙 A ⊗ₘ (u ⊗ₘ v)) := by
          rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
        rw [h, triR_sound, act_id]) p)
    fun {A A' Z Z'} f u v a p => conv_ind p (fun {B D} g b c => by
      change triR ((f ≫ (u ⊗ₘ v)) ≫ (𝟙 A' ⊗ₘ g)) a b c =
        triR (f ≫ (𝟙 A ⊗ₘ (v ≫ g))) (act F u a) b c
      have h : (f ≫ (u ⊗ₘ v)) ≫ (𝟙 A' ⊗ₘ g) =
          (f ≫ (𝟙 A ⊗ₘ (v ≫ g))) ≫ (u ⊗ₘ (𝟙 B ⊗ₘ 𝟙 D)) := by
        rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          id_tensorHom_id, Category.comp_id, Category.comp_id, Category.id_comp]
      rw [h, triR_sound, act_id, act_id])
  left_inv x := by
    obtain ⟨f, a, b, c⟩ := x
    change triR (f ≫ (𝟙 _ ⊗ₘ 𝟙 _)) a b c = triR f a b c
    rw [id_tensorHom_id, Category.comp_id]
  right_inv x := conv_ind x (fun f a p => conv_ind p (fun g b c => (inner_right f g a b c).symm))

/-- Every element of `((F ⋆ G) ⋆ H)(X)` is `[f; [1; a, b], c]`. -/
@[elab_as_elim]
lemma normal_ind {X : C} {p : (conv (conv F G) H).obj (op X) → Prop}
    (x : (conv (conv F G) H).obj (op X))
    (h : ∀ {A B D : C} (f : X ⟶ (A ⊗ B) ⊗ D) (a : F.obj (op A)) (b : G.obj (op B))
      (c : H.obj (op D)), p (cls (F := conv F G) f (cls (𝟙 (A ⊗ B)) a b) c)) : p x := by
  obtain ⟨t, rfl⟩ := (normalL X).surjective x
  obtain ⟨f, a, b, c⟩ := t
  exact h f a b c

/-! ### Step 4. The associativity -/

/-- `(f; a, b, c) ↦ (α f; a, b, c)`. -/
def assocTriple (X : C) : Quot (RelL F G H X) ≃ Quot (RelR F G H X) where
  toFun := Quot.lift (fun t => triR (t.f ≫ (α_ t.A t.B t.D).hom) t.a t.b t.c) fun _ _ r => by
    obtain ⟨f, u, v, w, a', b', c'⟩ := r
    dsimp only
    rw [Category.assoc, associator_naturality, ← Category.assoc, triR_sound]
  invFun := Quot.lift (fun t => triL (t.f ≫ (α_ t.A t.B t.D).inv) t.a t.b t.c) fun _ _ r => by
    obtain ⟨f, u, v, w, a', b', c'⟩ := r
    dsimp only
    rw [Category.assoc, associator_inv_naturality, ← Category.assoc, triL_sound]
  left_inv x := by
    obtain ⟨f, a, b, c⟩ := x
    change triL ((f ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) a b c = triL f a b c
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv x := by
    obtain ⟨f, a, b, c⟩ := x
    change triR ((f ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).hom) a b c = triR f a b c
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (F G H) in
/-- The isomorphism `(F ⋆ G) ⋆ H ≅ F ⋆ (G ⋆ H)`. -/
def assoc : conv (conv F G) H ≅ conv F (conv G H) :=
  mkIso (fun X => (normalL X).symm.trans ((assocTriple X).trans (normalR X)))
    fun {X Y} g y => by
      refine normal_ind y (fun f a b c => ?_)
      change cls (F := F) (G := conv G H) (((g ≫ f) ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (α_ _ _ _).hom) a _ =
        cls (F := F) (G := conv G H) (g ≫ (f ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (α_ _ _ _).hom) a _
      simp only [Category.assoc]

/-- The values of the associativity. -/
lemma assoc_cls {X Z A B D : C} (f : X ⟶ Z ⊗ D) (g : Z ⟶ A ⊗ B) (a : F.obj (op A))
    (b : G.obj (op B)) (c : H.obj (op D)) :
    ap (assoc F G H).hom (X := X) (cls (F := conv F G) (G := H) f (cls g a b) c) =
      cls (F := F) (G := conv G H) ((f ≫ (g ⊗ₘ 𝟙 D)) ≫ (α_ A B D).hom) a
        (cls (𝟙 (B ⊗ D)) b c) := rfl

/-- The value at `[f; [1; a, b], c]` is `[α f; a, [1; b, c]]`. -/
lemma assoc_normal {X A B D : C} (f : X ⟶ (A ⊗ B) ⊗ D) (a : F.obj (op A))
    (b : G.obj (op B)) (c : H.obj (op D)) :
    ap (assoc F G H).hom (X := X)
        (cls (F := conv F G) (G := H) f (cls (𝟙 (A ⊗ B)) a b) c) =
      cls (F := F) (G := conv G H) (f ≫ (α_ A B D).hom) a
        (cls (𝟙 (B ⊗ D)) b c) := by
  rw [assoc_cls, id_tensorHom_id, Category.comp_id]

/-- The associativity is natural in `F`, `G`, `H`. -/
lemma assoc_natural (θ : F ⟶ F') (η : G ⟶ G') (ζ : H ⟶ H') :
    convMap (convMap θ η) ζ ≫ (assoc F' G' H').hom =
      (assoc F G H).hom ≫ convMap θ (convMap η ζ) :=
  nat_ext fun X x => normal_ind x (fun f a b c => by
    rw [ap_comp, ap_comp, assoc_normal, ap_convMap, ap_convMap, assoc_normal, ap_convMap,
      ap_convMap])

/-- Step 4. The pentagon equation. -/
lemma pentagon : convMap (assoc F G H).hom (𝟙 K) ≫ (assoc F (conv G H) K).hom ≫
      convMap (𝟙 F) (assoc G H K).hom =
    (assoc (conv F G) H K).hom ≫ (assoc F G (conv H K)).hom := by
  refine nat_ext fun X x => normal_ind (F := conv F G) (G := H) (H := K) x
    (fun {Z D E} f p c e => ?_)
  refine conv_ind p (fun {A B} g a b => ?_)
  -- every element is `[f; [1; [1; a, b], c], e]`
  have form : cls (F := conv (conv F G) H) (G := K) f
        (cls (F := conv F G) (G := H) (𝟙 (Z ⊗ D)) (cls g a b) c) e =
      cls (F := conv (conv F G) H) (G := K) (f ≫ ((g ⊗ₘ 𝟙 D) ⊗ₘ 𝟙 E))
        (cls (F := conv F G) (G := H) (𝟙 ((A ⊗ B) ⊗ D)) (cls (𝟙 (A ⊗ B)) a b) c) e := by
    rw [inner_left (𝟙 (Z ⊗ D)) g a b c, Category.id_comp, inner_left]
  rw [form]
  generalize f ≫ ((g ⊗ₘ 𝟙 D) ⊗ₘ 𝟙 E) = f
  simp only [ap_comp]
  rw [ap_convMap, assoc_normal, assoc_normal, Category.id_comp, ap_id, assoc_cls, ap_convMap,
    assoc_normal, Category.id_comp, ap_id, inner_right, assoc_normal]
  have h := MonoidalCategory.pentagon A B D E
  rw [← tensorHom_id, ← id_tensorHom] at h
  simp only [Category.assoc]
  rw [h]

/-! ### Step 5. The units -/

variable (G) in
/-- `[f; s, b] ↦ G(λ_B (s ⊗ 1) f) b`. -/
def left : conv (yoneda.obj (𝟙_ C)) G ≅ G :=
  mkIso (fun X =>
    { toFun := desc (F := yoneda.obj (𝟙_ C)) (G := G)
        (fun {A B} f (s : A ⟶ 𝟙_ C) b => act G (f ≫ (s ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) b)
        fun {A A' B B'} f u v (s : A' ⟶ 𝟙_ C) b => by
          rw [act_yoneda, ← act_comp]
          congr 1
          have h : (u ⊗ₘ v) ≫ (s ⊗ₘ 𝟙 B') = ((u ≫ s) ⊗ₘ 𝟙 B) ≫ 𝟙_ C ◁ v := by
            rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
              Category.comp_id, Category.comp_id, Category.id_comp]
          simp only [Category.assoc]
          rw [← Category.assoc (u ⊗ₘ v), h, Category.assoc, leftUnitor_naturality]
      invFun := fun b => cls (F := yoneda.obj (𝟙_ C)) (G := G) (λ_ X).inv (𝟙 (𝟙_ C)) b
      left_inv := fun x => conv_ind x (fun {A B} f (s : A ⟶ 𝟙_ C) b => by
        change cls (F := yoneda.obj (𝟙_ C)) (G := G) (λ_ X).inv (𝟙 (𝟙_ C))
          (act G (f ≫ (s ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) b) = _
        rw [← sound_right, id_tensorHom, ← leftUnitor_inv_naturality, Category.assoc,
          Category.assoc, Iso.hom_inv_id, Category.comp_id, sound_left, act_yoneda,
          Category.comp_id])
      right_inv := fun b => by
        change act G ((λ_ X).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom) b = b
        rw [id_tensorHom_id, Category.id_comp, Iso.inv_hom_id, act_id] })
    fun {X Y} g y => conv_ind y (fun {A B} f (s : A ⟶ 𝟙_ C) b => by
      change act G ((g ≫ f) ≫ (s ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) b = act G g (act G _ b)
      rw [← act_comp, Category.assoc])

variable (F) in
/-- `[f; a, s] ↦ F(ρ_A (1 ⊗ s) f) a`. -/
def right : conv F (yoneda.obj (𝟙_ C)) ≅ F :=
  mkIso (fun X =>
    { toFun := desc (F := F) (G := yoneda.obj (𝟙_ C))
        (fun {A B} f a (s : B ⟶ 𝟙_ C) => act F (f ≫ (𝟙 A ⊗ₘ s) ≫ (ρ_ A).hom) a)
        fun {A A' B B'} f u v a (s : B' ⟶ 𝟙_ C) => by
          rw [act_yoneda, ← act_comp]
          congr 1
          have h : (u ⊗ₘ v) ≫ (𝟙 A' ⊗ₘ s) = (𝟙 A ⊗ₘ (v ≫ s)) ≫ u ▷ 𝟙_ C := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
              Category.comp_id, Category.comp_id, Category.id_comp]
          simp only [Category.assoc]
          rw [← Category.assoc (u ⊗ₘ v), h, Category.assoc, rightUnitor_naturality]
      invFun := fun a => cls (F := F) (G := yoneda.obj (𝟙_ C)) (ρ_ X).inv a (𝟙 (𝟙_ C))
      left_inv := fun x => conv_ind x (fun {A B} f a (s : B ⟶ 𝟙_ C) => by
        change cls (F := F) (G := yoneda.obj (𝟙_ C)) (ρ_ X).inv
          (act F (f ≫ (𝟙 A ⊗ₘ s) ≫ (ρ_ A).hom) a) (𝟙 (𝟙_ C)) = _
        rw [← sound_left, tensorHom_id, ← rightUnitor_inv_naturality, Category.assoc,
          Category.assoc, Iso.hom_inv_id, Category.comp_id, sound_right, act_yoneda,
          Category.comp_id])
      right_inv := fun a => by
        change act F ((ρ_ X).inv ≫ (𝟙 X ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X).hom) a = a
        rw [id_tensorHom_id, Category.id_comp, Iso.inv_hom_id, act_id] })
    fun {X Y} g y => conv_ind y (fun {A B} f a (s : B ⟶ 𝟙_ C) => by
      change act F ((g ≫ f) ≫ (𝟙 A ⊗ₘ s) ≫ (ρ_ A).hom) a = act F g (act F _ a)
      rw [← act_comp, Category.assoc])

lemma left_cls {X A B : C} (f : X ⟶ A ⊗ B) (s : A ⟶ 𝟙_ C) (b : G.obj (op B)) :
    ap (left G).hom (X := X) (cls (F := yoneda.obj (𝟙_ C)) (G := G) f s b) =
      act G (f ≫ (s ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) b := rfl
lemma right_cls {X A B : C} (f : X ⟶ A ⊗ B) (a : F.obj (op A)) (s : B ⟶ 𝟙_ C) :
    ap (right F).hom (X := X) (cls (F := F) (G := yoneda.obj (𝟙_ C)) f a s) =
      act F (f ≫ (𝟙 A ⊗ₘ s) ≫ (ρ_ A).hom) a := rfl

/-! ### Step 6. The monoidal category -/

lemma convMap_id : convMap (𝟙 F) (𝟙 G) = 𝟙 (conv F G) :=
  nat_ext fun _ x => conv_ind x (fun _ _ _ => rfl)
lemma convMap_comp {F'' G'' : Cᵒᵖ ⥤ Type u} (θ : F ⟶ F') (η : G ⟶ G') (θ' : F' ⟶ F'')
    (η' : G' ⟶ G'') : convMap θ η ≫ convMap θ' η' = convMap (θ ≫ θ') (η ≫ η') :=
  nat_ext fun _ x => conv_ind x (fun _ _ _ => rfl)

/-- Step 6. The triangle equation. The element `s` of the unit is moved to `f`. -/
lemma triangle : (assoc F (yoneda.obj (𝟙_ C)) G).hom ≫ convMap (𝟙 F) (left G).hom =
    convMap (right F).hom (𝟙 G) := by
  refine nat_ext fun X x => normal_ind (F := F) (G := yoneda.obj (𝟙_ C)) (H := G) x
    (fun {A B D} f a (s : B ⟶ 𝟙_ C) b => ?_)
  have form : cls (F := conv F (yoneda.obj (𝟙_ C))) (G := G) f
        (cls (F := F) (G := yoneda.obj (𝟙_ C)) (𝟙 (A ⊗ B)) a s) b =
      cls (F := conv F (yoneda.obj (𝟙_ C))) (G := G) (f ≫ ((𝟙 A ⊗ₘ s) ⊗ₘ 𝟙 D))
        (cls (F := F) (G := yoneda.obj (𝟙_ C)) (𝟙 (A ⊗ 𝟙_ C)) a (𝟙 (𝟙_ C))) b := by
    have h := sound_right (F := F) (G := yoneda.obj (𝟙_ C)) (𝟙 (A ⊗ B)) s a (𝟙 (𝟙_ C))
    rw [act_yoneda, Category.comp_id, Category.id_comp] at h
    rw [← h, inner_left]
  rw [form]
  generalize f ≫ ((𝟙 A ⊗ₘ s) ⊗ₘ 𝟙 D) = f
  rw [ap_comp, assoc_normal, ap_convMap, ap_convMap, left_cls, right_cls, ap_id, ap_id,
    id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.id_comp, Category.id_comp,
    Category.id_comp, ← sound_right, ← sound_left, Category.assoc, id_tensorHom, tensorHom_id,
    MonoidalCategory.triangle]

variable (C) in
/-- cat.monoidal.day (b). The category of functors `𝓒ᵒᵖ ⥤ Set` with the convolution and the unit
`𝓒(-, 1)`. -/
@[implicit_reducible] def day : MonoidalCategory (Cᵒᵖ ⥤ Type u) where
  tensorObj := conv
  tensorHom := convMap
  whiskerLeft F _ _ θ := convMap (𝟙 F) θ
  whiskerRight θ G := convMap θ (𝟙 G)
  tensorUnit := yoneda.obj (𝟙_ C)
  associator := assoc
  leftUnitor := left
  rightUnitor := right
  tensorHom_def θ η := by rw [convMap_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id _ _ := convMap_id
  tensorHom_comp_tensorHom θ η θ' η' := convMap_comp θ η θ' η'
  whiskerLeft_id _ _ := convMap_id
  id_whiskerRight _ _ := convMap_id
  associator_naturality := assoc_natural
  leftUnitor_naturality θ := nat_ext fun X x => conv_ind x
    (fun {A B} f (s : A ⟶ 𝟙_ C) b => by
      rw [ap_comp, ap_comp, ap_convMap, left_cls, left_cls, ap_act]; rfl)
  rightUnitor_naturality θ := nat_ext fun X x => conv_ind x
    (fun {A B} f a (s : B ⟶ 𝟙_ C) => by
      rw [ap_comp, ap_comp, ap_convMap, right_cls, right_cls, ap_act]; rfl)
  pentagon _ _ _ _ := pentagon
  triangle _ _ := triangle

/-- cat.monoidal.day.proof. (a) The natural transformations `F ⋆ G ⟶ H` correspond to the natural
families, by `t_{A,B}(a,b) = θ([1; a, b])`. (b) With the convolution of functors and of natural
transformations and the unit `𝓒(-, 1)` there is a monoidal category. (c) The convolution of
representable functors is representable, naturally in `A` and `B`. -/
theorem convolution (C : Type u) [SmallCategory C] [MonoidalCategory C] :
    (∀ F G H : Cᵒᵖ ⥤ Type u, ∃ e : (conv F G ⟶ H) ≃ Family F G H,
      ∀ θ A B a b, (e θ).t A B a b = θ.app (op (A ⊗ B)) (cls (𝟙 (A ⊗ B)) a b)) ∧
    (∃ M : MonoidalCategory (Cᵒᵖ ⥤ Type u), M.tensorObj = conv ∧
      M.tensorUnit = yoneda.obj (𝟙_ C) ∧
      ∀ {F F' G G' : Cᵒᵖ ⥤ Type u} (θ : F ⟶ F') (θ' : G ⟶ G'),
        HEq (M.tensorHom θ θ') (convMap θ θ')) ∧
    (∃ e : ∀ A B : C, conv (yoneda.obj A) (yoneda.obj B) ≅ yoneda.obj (A ⊗ B),
      ∀ {A A' B B' : C} (u : A ⟶ A') (v : B ⟶ B'),
        convMap (yoneda.map u) (yoneda.map v) ≫ (e A' B').hom =
          (e A B).hom ≫ yoneda.map (u ⊗ₘ v)) :=
  ⟨fun _ _ _ => ⟨universal, fun _ _ _ _ _ => rfl⟩,
    ⟨day C, rfl, rfl, fun _ _ => HEq.rfl⟩, ⟨representable, representable_natural⟩⟩

end Arche.Lessons.Monoidal.Day
