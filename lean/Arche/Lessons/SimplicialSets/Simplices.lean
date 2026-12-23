import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Tactic

/-!
Edges of simplices, and part (a) of `cat.simplicial.nerve`. A simplex of a nerve is treated through
its edges `x_{ab}`, which are arrows of the category. Mathlib's theorems on the nerve functor (full
faithfulness, strict Segal condition, homotopy category) are not used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open CategoryTheory Opposite
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.Simplices

section Edges

variable {X Y : SSet.{u}} {l m n : ℕ}

/-- `α^* x` for a map `α : [m] → [n]`. -/
def pull (α : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) : X _⦋m⦌ := X.map α.op x

theorem pull_pull (α : ⦋l⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    pull α (pull β x) = pull (α ≫ β) x := by
  simp [pull]

theorem pull_id (x : X _⦋n⦌) : pull (𝟙 _) x = x := by simp [pull]

theorem map_pull (φ : X ⟶ Y) (α : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    φ.app _ (pull α x) = pull α (φ.app _ x) :=
  ConcreteCategory.congr_hom (φ.naturality α.op) x

theorem δ_eq (i : Fin (n + 2)) (x : X _⦋n + 1⦌) : X.δ i x = pull (SimplexCategory.δ i) x := rfl

theorem σ_eq (i : Fin (n + 1)) (x : X _⦋n⦌) : X.σ i x = pull (SimplexCategory.σ i) x := rfl

/-- The corner `a` of a simplex. -/
def corner (x : X _⦋n⦌) (a : Fin (n + 1)) : X _⦋0⦌ := pull (SimplexCategory.const _ _ a) x

/-- The edge `x_{ab}` of a simplex, for `a ≤ b`. -/
def edge (x : X _⦋n⦌) (a b : Fin (n + 1)) (h : a ≤ b) : X _⦋1⦌ :=
  pull (SimplexCategory.mkOfLe a b h) x

theorem corner_pull (α : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (a : Fin (m + 1)) :
    corner (pull α x) a = corner x (α.toOrderHom a) := by
  rw [corner, pull_pull]; rfl

theorem edge_pull (α : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (a b : Fin (m + 1)) (h : a ≤ b) :
    edge (pull α x) a b h = edge x (α.toOrderHom a) (α.toOrderHom b) (α.toOrderHom.monotone h) := by
  rw [edge, pull_pull, edge]
  congr 1
  exact SimplexCategory.Hom.ext_one_left _ _

theorem corner_edge_zero (x : X _⦋n⦌) (a b : Fin (n + 1)) (h : a ≤ b) :
    corner (edge x a b h) 0 = corner x a := corner_pull _ _ _

theorem corner_edge_one (x : X _⦋n⦌) (a b : Fin (n + 1)) (h : a ≤ b) :
    corner (edge x a b h) 1 = corner x b := corner_pull _ _ _

/-- The edge from a corner to itself is degenerate. -/
theorem edge_self (x : X _⦋n⦌) (a : Fin (n + 1)) :
    edge x a a le_rfl = pull (SimplexCategory.const _ _ 0) (corner x a) := by
  rw [corner, pull_pull, edge]
  congr 1
  exact SimplexCategory.Hom.ext_one_left _ _

theorem map_edge (φ : X ⟶ Y) (x : X _⦋n⦌) (a b : Fin (n + 1)) (h : a ≤ b) :
    φ.app _ (edge x a b h) = edge (φ.app _ x) a b h := map_pull φ _ x

theorem map_corner (φ : X ⟶ Y) (x : X _⦋n⦌) (a : Fin (n + 1)) :
    φ.app _ (corner x a) = corner (φ.app _ x) a := map_pull φ _ x

end Edges

section Nerves

variable {C : Type u} [Category.{v} C] {n : ℕ}

open ComposableArrows

theorem mk₁_inj {a b : C} {f g : a ⟶ b} (h : mk₁ f = mk₁ g) : f = g := by
  have := Functor.congr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  simpa using this

/-- A `1`-simplex of a nerve is an arrow between its corners. -/
theorem exists_arrow {a b : C} (e : ComposableArrows C 1) (h0 : e.obj 0 = a) (h1 : e.obj 1 = b) :
    ∃ f : a ⟶ b, e = mk₁ f := by
  subst h0 h1
  exact ⟨e.hom, (mk₁_hom e).symm⟩

theorem edge_nerve (x : ComposableArrows C n) (a b : Fin (n + 1)) (h : a ≤ b) :
    edge (X := nerve C) x a b h = mk₁ (x.map (homOfLE h)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

theorem corner_nerve (x : ComposableArrows C n) (a : Fin (n + 1)) :
    corner (X := nerve C) x a = mk₀ (x.obj a) := ComposableArrows.ext₀ rfl

/-- The degenerate edge at an object is its identity. -/
theorem degenerate_nerve (c : ComposableArrows C 0) :
    pull (X := nerve C) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) c = mk₁ (𝟙 (c.obj 0)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact c.map_id 0

/-- A simplex of a nerve is determined by its edges. -/
theorem nerve_ext {x y : ComposableArrows C n}
    (h : ∀ (a b : Fin (n + 1)) (hab : a ≤ b),
      edge (X := nerve C) x a b hab = edge (X := nerve C) y a b hab) : x = y := by
  have ho : ∀ a, x.obj a = y.obj a := fun a => by
    have := h a a le_rfl
    rw [edge_nerve, edge_nerve] at this
    exact Functor.congr_obj this 0
  refine CategoryTheory.Functor.ext ho fun a b f => ?_
  have := h a b (leOfHom f)
  rw [edge_nerve, edge_nerve] at this
  have := Functor.congr_hom this (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  exact this

/-- `cat.simplicial.nerve.proof`, step 1: a simplex of a nerve is determined by its chain. -/
theorem nerve_ext_chain {x y : ComposableArrows C (n + 1)}
    (h : ∀ i : Fin (n + 1), edge (X := nerve C) x i.castSucc i.succ i.castSucc_lt_succ.le =
      edge (X := nerve C) y i.castSucc i.succ i.castSucc_lt_succ.le) : x = y := by
  simp only [edge_nerve] at h
  refine ComposableArrows.ext (fun a => ?_) fun i hi => ?_
  · induction a using Fin.lastCases with
    | last => exact Functor.congr_obj (h (Fin.last n)) 1
    | cast i => exact Functor.congr_obj (h i) 0
  · exact Functor.congr_hom (h ⟨i, hi⟩) (homOfLE (by decide : (0 : Fin 2) ≤ 1))

/-- In a triangle of a nerve the edge `02` is the composition of `01` and `12`. -/
theorem triangle {a b c : C} {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} (t : ComposableArrows C 2)
    (h01 : edge (X := nerve C) t 0 1 (by decide) = mk₁ f)
    (h12 : edge (X := nerve C) t 1 2 (by decide) = mk₁ g)
    (h02 : edge (X := nerve C) t 0 2 (by decide) = mk₁ k) : k = f ≫ g := by
  rw [edge_nerve] at h01 h12 h02
  obtain rfl : t.obj 0 = a := Functor.congr_obj h01 0
  obtain rfl : t.obj 1 = b := Functor.congr_obj h01 1
  obtain rfl : t.obj 2 = c := Functor.congr_obj h12 1
  rw [← mk₁_inj h01, ← mk₁_inj h12, ← mk₁_inj h02, ← t.map_comp]
  rfl

end Nerves

section PartA

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

open ComposableArrows

theorem nerveMap_mk₁ (F : C ⥤ D) {a b : C} (f : a ⟶ b) :
    (nerveMap F).app (op ⦋1⦌) (mk₁ f) = mk₁ (F.map f) := nerveMap_app_mk₁ F f

variable (φ : nerve C ⟶ nerve D)

/-- The object that a map of nerves assigns to an object. -/
def objOf (c : C) : D := ComposableArrows.obj' (φ.app (op ⦋0⦌) (mk₀ c)) 0

theorem exists_mapOf {a b : C} (f : a ⟶ b) :
    ∃ g : objOf φ a ⟶ objOf φ b, φ.app (op ⦋1⦌) (mk₁ f) = mk₁ g := by
  have corners (i : Fin 2) : ComposableArrows.obj' (φ.app (op ⦋0⦌)
      (corner (X := nerve C) (mk₁ f) i)) 0 = (φ.app (op ⦋1⦌) (mk₁ f) : ComposableArrows D 1).obj i := by
    rw [map_corner, corner_nerve]; rfl
  refine exists_arrow _ ?_ ?_
  · rw [← corners, corner_nerve]; rfl
  · rw [← corners, corner_nerve]; rfl

/-- `cat.simplicial.nerve.proof`, step 1: a map of nerves gives a map of objects and arrows. It
respects identities, which are degenerate, and compositions, because of the `2`-simplices. -/
noncomputable def functorOf : C ⥤ D where
  obj := objOf φ
  map f := (exists_mapOf φ f).choose
  map_id c := by
    apply mk₁_inj
    rw [← (exists_mapOf φ (𝟙 c)).choose_spec]
    have : mk₁ (𝟙 c) = pull (X := nerve C) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (mk₀ c) :=
      (degenerate_nerve (mk₀ c)).symm
    rw [this, map_pull, degenerate_nerve]
    rfl
  map_comp {a b c} f g := by
    refine triangle (φ.app (op ⦋2⦌) (mk₂ f g)) ?_ ?_ ?_
    · rw [← map_edge, edge_nerve, ← (exists_mapOf φ f).choose_spec]; rfl
    · rw [← map_edge, edge_nerve, ← (exists_mapOf φ g).choose_spec]; rfl
    · rw [← map_edge, edge_nerve, ← (exists_mapOf φ (f ≫ g)).choose_spec]; rfl

theorem functorOf_spec {a b : C} (f : a ⟶ b) :
    φ.app (op ⦋1⦌) (mk₁ f) = mk₁ ((functorOf φ).map f) := (exists_mapOf φ f).choose_spec

/-- `cat.simplicial.nerve` (a), step 1 of the proof: the maps `NC → ND` are exactly the maps given
by functors `C → D`, each by exactly one. -/
theorem nerveMap_bijective : Function.Bijective (nerveMap : (C ⥤ D) → (nerve C ⟶ nerve D)) := by
  constructor
  · intro F G h
    have key {a b : C} (f : a ⟶ b) : mk₁ (F.map f) = mk₁ (G.map f) := by
      rw [← nerveMap_mk₁, ← nerveMap_mk₁, h]
    refine CategoryTheory.Functor.ext (fun c => Functor.congr_obj (key (𝟙 c)) 0) fun a b f => ?_
    exact Functor.congr_hom (key f) (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  · intro φ
    refine ⟨functorOf φ, ?_⟩
    ext ⟨⟨n⟩⟩ x
    refine nerve_ext fun a b hab => ?_
    have h1 := map_edge (nerveMap (functorOf φ)) x a b hab
    have h2 := map_edge φ x a b hab
    refine h1.symm.trans (Eq.trans ?_ h2)
    rw [edge_nerve, nerveMap_mk₁, functorOf_spec]

end PartA

end Arche.Lessons.SimplicialSets.Simplices
