import Arche.Lessons.SimplicialSets.Simplices
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Products.Basic

/-!
Natural transformations and maps `NC × Δ[1] → ND`. The arrow `[1]` is the ordered set `Fin 2`, and a
simplex of `Δ[1]` is a monotone map to it. Part (a) of `cat.simplicial.nerve`, which the solution
cites, is `Simplices.nerveMap_bijective`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.Natural

open Simplices ComposableArrows

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The map is `NF` on `NC × {0}` and `NG` on `NC × {1}`. A simplex of `{i}` is a simplex of `Δ[1]`
with all corners equal to `i`. -/
def OnEnds (F G : C ⥤ D) (φ : nerve C ⊗ Δ[1] ⟶ nerve D) : Prop :=
  ∀ (n : ℕ) (x : (nerve C) _⦋n⦌) (s : Δ[1] _⦋n⦌),
    ((∀ i, s i = 0) → φ.app _ (x, s) = (nerveMap F).app _ x) ∧
    ((∀ i, s i = 1) → φ.app _ (x, s) = (nerveMap G).app _ x)

/-- The edge `0 → 1` of `Δ[1]`. -/
def arrow01 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)

section Products

/-- `NC × Δ[1] → N(C × [1])`: a pair of functors is a functor to the product. -/
def toProd : nerve C ⊗ Δ[1] ⟶ nerve (C × Fin 2) where
  app n := ↾fun p => Functor.prod' (p.1 : ComposableArrows C n.unop.len)
    (SSet.stdSimplex.asOrderHom p.2).monotone.functor

/-- `N(C × [1]) → NC × Δ[1]`: a functor to the product is a pair of functors. -/
def ofProd : nerve (C × Fin 2) ⟶ nerve C ⊗ Δ[1] where
  app n := ↾fun p => ((p ⋙ CategoryTheory.Prod.fst C (Fin 2) : ComposableArrows C n.unop.len),
    SSet.stdSimplex.objMk ⟨fun i => (ComposableArrows.obj' (n := n.unop.len) p i.1 (by omega)).2,
      fun _ _ h => leOfHom (p.map (homOfLE h)).2⟩)

/-- Step 1: `NC × Δ[1] = N(C × [1])`. -/
theorem toProd_ofProd : toProd ≫ ofProd = 𝟙 (nerve C ⊗ Δ[1]) := by
  ext ⟨⟨n⟩⟩ p
  · rfl
  · rfl

theorem ofProd_toProd : ofProd ≫ toProd = 𝟙 (nerve (C × Fin 2)) := by
  ext n p
  rfl

/-- The functor `c ↦ (c, i)`. -/
def incl (i : Fin 2) : C ⥤ C × Fin 2 := Functor.prod' (𝟭 C) ((Functor.const C).obj i)

theorem toProd_const {n : ℕ} (i : Fin 2) (x : (nerve C) _⦋n⦌) (s : Δ[1] _⦋n⦌) (h : ∀ j, s j = i) :
    toProd.app _ (x, s) = (nerveMap (incl i)).app _ x := by
  obtain rfl : s = SSet.stdSimplex.objMk ⟨fun _ => i, fun _ _ _ => le_rfl⟩ :=
    SSet.stdSimplex.ext _ _ fun j => h j
  rfl

/-- The maps in question are the functors `H : C × [1] → D` with `H(·,0) = F` and `H(·,1) = G`. -/
theorem onEnds_iff (F G : C ⥤ D) (H : C × Fin 2 ⥤ D) :
    OnEnds F G (toProd ≫ nerveMap H) ↔ incl 0 ⋙ H = F ∧ incl 1 ⋙ H = G := by
  have key (i : Fin 2) {n : ℕ} (x : (nerve C) _⦋n⦌) (s : Δ[1] _⦋n⦌) (h : ∀ j, s j = i) :
      (toProd ≫ nerveMap H).app _ (x, s) = (nerveMap (incl i ⋙ H)).app _ x :=
    congrArg (fun z => (nerveMap H).app _ z) (toProd_const i x s h)
  constructor
  · intro h
    constructor
    · apply nerveMap_bijective.1
      ext ⟨⟨n⟩⟩ x
      let s : Δ[1] _⦋n⦌ := SSet.stdSimplex.objMk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
      exact (key 0 x s fun _ => rfl).symm.trans ((h n x s).1 fun _ => rfl)
    · apply nerveMap_bijective.1
      ext ⟨⟨n⟩⟩ x
      let s : Δ[1] _⦋n⦌ := SSet.stdSimplex.objMk ⟨fun _ => 1, fun _ _ _ => le_rfl⟩
      exact (key 1 x s fun _ => rfl).symm.trans ((h n x s).2 fun _ => rfl)
  · rintro ⟨rfl, rfl⟩ n x s
    exact ⟨key 0 x s, key 1 x s⟩

end Products

section Functors

variable {F G : C ⥤ D}

/-- The arrow `(u, i → j)` of `C × [1]`. -/
abbrev pairArrow {c c' : C} (u : c ⟶ c') {i j : Fin 2} (h : i ≤ j) :
    ((c, i) : C × Fin 2) ⟶ (c', j) := (u, homOfLE h)

/-- The transformation `τ_c = H(1_c, 0 → 1)` of a functor on the product. Naturality:
`(u, 0 → 1) = (1, 0 → 1)(u, 1_0) = (u, 1_1)(1, 0 → 1)`. -/
def ofFunctor (H : C × Fin 2 ⥤ D) : incl 0 ⋙ H ⟶ incl 1 ⋙ H where
  app c := H.map (pairArrow (𝟙 c) (Fin.zero_le 1))
  naturality c c' u := by
    have h1 : pairArrow u (le_refl 0) ≫ pairArrow (𝟙 c') (Fin.zero_le 1) =
        pairArrow u (Fin.zero_le 1) := Prod.ext (Category.comp_id u) (Subsingleton.elim _ _)
    have h2 : pairArrow (𝟙 c) (Fin.zero_le 1) ≫ pairArrow u (le_refl 1) =
        pairArrow u (Fin.zero_le 1) := Prod.ext (Category.id_comp u) (Subsingleton.elim _ _)
    exact ((H.map_comp _ _).symm.trans (congrArg H.map (h1.trans h2.symm))).trans (H.map_comp _ _)

/-- The objects `H(c,0) = F c`, `H(c,1) = G c`. -/
def endObj (F G : C ⥤ D) (c : C) : Fin 2 → D
  | 0 => F.obj c
  | 1 => G.obj c

/-- The arrows of `H`: `F u`, `G u` and the common value `G(u) τ_c = τ_{c'} F(u)`. -/
def endMap (τ : F ⟶ G) {c c' : C} (u : c ⟶ c') :
    ∀ i j : Fin 2, i ≤ j → (endObj F G c i ⟶ endObj F G c' j)
  | 0, 0, _ => F.map u
  | 0, 1, _ => τ.app c ≫ G.map u
  | 1, 1, _ => G.map u
  | 1, 0, h => absurd h (by decide)

/-- `H` respects compositions. -/
theorem endMap_comp (τ : F ⟶ G) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    ∀ (i j k : Fin 2) (hf : i ≤ j) (hg : j ≤ k),
      endMap τ (f ≫ g) i k (hf.trans hg) = endMap τ f i j hf ≫ endMap τ g j k hg
  | 0, 0, 0, _, _ => F.map_comp f g
  | 0, 0, 1, _, _ => by
    change τ.app a ≫ G.map (f ≫ g) = F.map f ≫ τ.app b ≫ G.map g
    rw [← Category.assoc, τ.naturality f, G.map_comp, Category.assoc]
  | 0, 1, 1, _, _ => by
    change τ.app a ≫ G.map (f ≫ g) = (τ.app a ≫ G.map f) ≫ G.map g
    rw [G.map_comp, Category.assoc]
  | 1, 1, 1, _, _ => G.map_comp f g
  | 1, 0, 0, h, _ => absurd h (by decide)
  | 1, 0, 1, h, _ => absurd h (by decide)
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- `H` respects identities. -/
theorem endMap_id (τ : F ⟶ G) (c : C) : ∀ i : Fin 2, endMap τ (𝟙 c) i i le_rfl = 𝟙 _
  | 0 => F.map_id c
  | 1 => G.map_id c

/-- A natural transformation defines a functor on the product. -/
def toFunctor (τ : F ⟶ G) : C × Fin 2 ⥤ D where
  obj p := endObj F G p.1 p.2
  map {p q} f := endMap τ f.1 p.2 q.2 (leOfHom f.2)
  map_id p := endMap_id τ p.1 p.2
  map_comp f g := endMap_comp τ f.1 g.1 _ _ _ _ _

theorem toFunctor_ends (τ : F ⟶ G) : incl 0 ⋙ toFunctor τ = F ∧ incl 1 ⋙ toFunctor τ = G :=
  ⟨rfl, rfl⟩

/-- A functor on the product is the one of its transformation. -/
theorem toFunctor_ofFunctor (H : C × Fin 2 ⥤ D) : toFunctor (ofFunctor H) = H := by
  have ho : ∀ p : C × Fin 2, (toFunctor (ofFunctor H)).obj p = H.obj p := by
    rintro ⟨c, i⟩
    fin_cases i <;> rfl
  refine CategoryTheory.Functor.ext ho ?_
  rintro ⟨a, i⟩ ⟨b, j⟩ ⟨f, hf⟩
  have hf' := leOfHom hf
  obtain rfl : hf = homOfLE hf' := rfl
  fin_cases i <;> fin_cases j <;>
    first
    | (simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
    | (simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
       refine (H.map_comp _ _).symm.trans (congrArg H.map ?_)
       exact Prod.ext (Category.id_comp f) (Subsingleton.elim _ _))
    | exact absurd (show (1 : Fin 2) ≤ 0 from hf') (by decide)

end Functors

/-- The map of simplicial sets of a natural transformation. -/
def deform {F G : C ⥤ D} (τ : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D := toProd ≫ nerveMap (toFunctor τ)

theorem deform_ends {F G : C ⥤ D} (τ : F ⟶ G) : OnEnds F G (deform τ) :=
  (onEnds_iff F G _).2 (toFunctor_ends τ)

/-- The arrow `τ_c` is the value on the edge `(1_c, 0 → 1)`. -/
theorem deform_edge {F G : C ⥤ D} (τ : F ⟶ G) (c : C) :
    (deform τ).app (op ⦋1⦌) (mk₁ (𝟙 c), arrow01.{max u v}) = mk₁ (τ.app c) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  change τ.app c ≫ G.map (𝟙 c) = τ.app c
  rw [G.map_id, Category.comp_id]

theorem deform_bijective (F G : C ⥤ D) :
    Function.Bijective (fun τ : F ⟶ G => (⟨deform τ, deform_ends τ⟩ : {φ // OnEnds F G φ})) := by
  constructor
  · intro σ τ h
    have h : deform σ = deform τ := congrArg Subtype.val h
    ext c
    apply mk₁_inj
    rw [← deform_edge, ← deform_edge, h]
  · rintro ⟨φ, hφ⟩
    obtain ⟨H, hH⟩ := nerveMap_bijective.2 (ofProd ≫ φ)
    have e : toProd ≫ nerveMap H = φ := by
      rw [hH, ← Category.assoc, toProd_ofProd, Category.id_comp]
    subst e
    obtain ⟨rfl, rfl⟩ := (onEnds_iff F G H).1 hφ
    refine ⟨ofFunctor H, Subtype.ext ?_⟩
    change toProd ≫ nerveMap (toFunctor (ofFunctor H)) = _
    rw [toFunctor_ofFunctor]

/-- `x.cat.simplicial.natural.solution`.
(a) The natural transformations `F ⇒ G` correspond to the maps `NC × Δ[1] → ND` that are `NF` on
`NC × {0}` and `NG` on `NC × {1}`; `τ_c` is the value of the map on the edge `(1_c, 0 → 1)`.
(b) If `C` has an object `o` with exactly one arrow to each object, there is such a map from the
constant map with the value `o` to the identity of `NC`. -/
theorem natural :
    (∀ F G : C ⥤ D, ∃ e : (F ⟶ G) ≃ {φ : nerve C ⊗ Δ[1] ⟶ nerve D // OnEnds F G φ},
      ∀ (τ : F ⟶ G) (c : C), (e τ).1.app (op ⦋1⦌) (mk₁ (𝟙 c), arrow01.{max u v}) = mk₁ (τ.app c)) ∧
    ∀ o : C, (∀ c, ∃! _u : o ⟶ c, True) →
      ∃ φ : nerve C ⊗ Δ[1] ⟶ nerve C, OnEnds ((Functor.const C).obj o) (𝟭 C) φ ∧
        ∀ (n : ℕ) (x : (nerve C) _⦋n⦌) (s : Δ[1] _⦋n⦌),
          ((∀ i, s i = 0) → φ.app _ (x, s) =
            (SSet.const (X := nerve C) (Y := nerve C) (mk₀ o)).app _ x) ∧
          ((∀ i, s i = 1) → φ.app _ (x, s) = (𝟙 (nerve C) : nerve C ⟶ nerve C).app _ x) := by
  refine ⟨fun F G => ⟨Equiv.ofBijective _ (deform_bijective F G), deform_edge⟩, fun o ho => ?_⟩
  let τ : (Functor.const C).obj o ⟶ 𝟭 C :=
    { app := fun c => (ho c).choose
      naturality := fun c c' u => (ho c').unique trivial trivial }
  exact ⟨deform τ, deform_ends τ, fun n x s => deform_ends τ n x s⟩

end Arche.Lessons.SimplicialSets.Natural
