import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Metric spaces as categories

The enriched categories and functors are written for any monoidal category, with the order of the
factors of the atom: the composition is an arrow `X(y,z) ⊗ X(x,y) ⟶ X(x,z)`.
-/

namespace Arche.Lessons.Monoidal.Enriched

open CategoryTheory MonoidalCategory ENNReal

universe w v u

section Definitions

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]

/-- A category enriched in `V` with the set `X` of objects. -/
@[ext] structure VCat (X : Type w) where
  hom : X → X → V
  one (x : X) : 𝟙_ V ⟶ hom x x
  comp (x y z : X) : hom y z ⊗ hom x y ⟶ hom x z
  one_comp (x y : X) : (λ_ (hom x y)).inv ≫ one y ▷ hom x y ≫ comp x y y = 𝟙 _
  comp_one (x y : X) : (ρ_ (hom x y)).inv ≫ hom x y ◁ one x ≫ comp x x y = 𝟙 _
  assoc (a x y z : X) : (α_ (hom y z) (hom x y) (hom a x)).hom ≫ hom y z ◁ comp a x y ≫
    comp a y z = comp x y z ▷ hom a x ≫ comp a x z

variable {V}

/-- A functor of enriched categories. -/
@[ext] structure VFunctor {X Y : Type w} (A : VCat V X) (B : VCat V Y) where
  obj : X → Y
  map (x y : X) : A.hom x y ⟶ B.hom (obj x) (obj y)
  map_one (x : X) : A.one x ≫ map x x = B.one (obj x)
  map_comp (x y z : X) : A.comp x y z ≫ map x z =
    (map y z ⊗ₘ map x y) ≫ B.comp (obj x) (obj y) (obj z)

end Definitions

/-- The objects of the category `[0,∞]`. -/
@[ext] structure Cost where
  val : ℝ≥0∞

/-- There is exactly one arrow from `a` to `b` if `a ≥ b`, and none otherwise. -/
instance : Category Cost where
  Hom a b := PLift (b.val ≤ a.val)
  id a := ⟨le_rfl⟩
  comp f g := ⟨g.down.trans f.down⟩

instance (a b : Cost) : Subsingleton (a ⟶ b) := inferInstanceAs (Subsingleton (PLift _))

/-- An inequality as an arrow. -/
def arrow {a b : Cost} (h : b.val ≤ a.val) : a ⟶ b := ⟨h⟩

/-- An arrow as an inequality. -/
theorem le_of_arrow {a b : Cost} (f : a ⟶ b) : b.val ≤ a.val := f.down

/-- Step 1. Addition is a monoidal structure with the unit `0`. All equations between arrows
hold, because there is at most one arrow between two objects. -/
instance : MonoidalCategory Cost where
  tensorObj a b := ⟨a.val + b.val⟩
  tensorUnit := ⟨0⟩
  tensorHom f g := arrow (add_le_add (le_of_arrow f) (le_of_arrow g))
  whiskerLeft a _ _ g := arrow (add_le_add (le_refl a.val) (le_of_arrow g))
  whiskerRight f b := arrow (add_le_add (le_of_arrow f) (le_refl b.val))
  associator a b c := ⟨arrow (add_assoc a.val b.val c.val).ge, arrow (add_assoc a.val b.val c.val).le,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  leftUnitor a := ⟨arrow (zero_add a.val).ge, arrow (zero_add a.val).le,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rightUnitor a := ⟨arrow (add_zero a.val).ge, arrow (add_zero a.val).le,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

variable {X Y : Type w}

/-- The numbers `d(x,y) = X(x,y)` of an enriched category. -/
def dst (A : VCat Cost X) (x y : X) : ℝ≥0∞ := (A.hom x y).val

/-- Step 1. The unit and the composition say `d(x,x) = 0` and the triangle inequality. -/
theorem dst_self (A : VCat Cost X) (x : X) : dst A x x = 0 :=
  le_antisymm (le_of_arrow (A.one x)) zero_le

theorem dst_triangle (A : VCat Cost X) (x y z : X) : dst A x z ≤ dst A x y + dst A y z := by
  have h : dst A x z ≤ dst A y z + dst A x y := le_of_arrow (A.comp x y z)
  rwa [add_comm] at h

/-- Step 1. The inequalities give the data of an enriched category. -/
def ofDistance (d : X → X → ℝ≥0∞) (h0 : ∀ x, d x x = 0) (h : ∀ x y z, d x z ≤ d x y + d y z) :
    VCat Cost X where
  hom x y := ⟨d x y⟩
  one x := arrow (h0 x).le
  comp x y z := arrow ((h x y z).trans (add_comm (d x y) (d y z)).le)
  one_comp _ _ := Subsingleton.elim _ _
  comp_one _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

/-- Part (a) for categories. An enriched category is determined by its function `d`, and the
functions that occur are those with the two properties. -/
theorem partA_categories (X : Type w) :
    Function.Injective (dst : VCat Cost X → X → X → ℝ≥0∞) ∧
    ∀ d : X → X → ℝ≥0∞, (∃ A : VCat Cost X, dst A = d) ↔
      (∀ x, d x x = 0) ∧ ∀ x y z, d x z ≤ d x y + d y z := by
  refine ⟨fun A B h => ?_, fun d => ⟨?_, fun ⟨h0, h⟩ => ⟨ofDistance d h0 h, rfl⟩⟩⟩
  · obtain ⟨a, _, _, _, _, _⟩ := A
    obtain ⟨b, _, _, _, _, _⟩ := B
    have hab : a = b := funext₂ fun x y => Cost.ext (congrFun (congrFun h x) y)
    subst hab
    congr 1
    · exact funext fun _ => Subsingleton.elim _ _
    · exact funext fun _ => funext fun _ => funext fun _ => Subsingleton.elim _ _
  · rintro ⟨A, rfl⟩
    exact ⟨dst_self A, dst_triangle A⟩

/-- Part (a) for functors. A functor is determined by its map of the objects, and the maps that
occur are those that do not increase distances. -/
theorem partA_functors (A : VCat Cost X) (B : VCat Cost Y) :
    Function.Injective (VFunctor.obj : VFunctor A B → X → Y) ∧
    ∀ f : X → Y, (∃ F : VFunctor A B, F.obj = f) ↔ ∀ x y, dst B (f x) (f y) ≤ dst A x y := by
  refine ⟨fun F G h => ?_, fun f => ⟨?_, fun h => ⟨⟨f, fun x y => arrow (h x y),
    fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩, rfl⟩⟩⟩
  · obtain ⟨f, _, _, _⟩ := F
    obtain ⟨g, _, _, _⟩ := G
    have hfg : f = g := h
    subst hfg
    congr 1
    exact funext fun _ => funext fun _ => Subsingleton.elim _ _
  · rintro ⟨F, rfl⟩ x y
    exact le_of_arrow (F.map x y)

/-- Part (b). The function `d` is the distance of a metric space exactly if the three additional
conditions hold. -/
theorem partB (A : VCat Cost X) :
    (∃ m : MetricSpace X, ∀ x y, dst A x y = ENNReal.ofReal (m.dist x y)) ↔
      (∀ x y, dst A x y < ∞) ∧ (∀ x y, dst A x y = dst A y x) ∧ ∀ x y, dst A x y = 0 → x = y := by
  constructor
  · rintro ⟨m, h⟩
    refine ⟨fun x y => by rw [h]; exact ENNReal.ofReal_lt_top, fun x y => ?_, fun x y hxy => ?_⟩
    · rw [h, h]; exact congrArg _ (dist_comm x y)
    · rw [h, ENNReal.ofReal_eq_zero] at hxy
      exact dist_le_zero.1 hxy
  · rintro ⟨hf, hs, h0⟩
    refine ⟨{ dist := fun x y => (dst A x y).toReal
              dist_self := fun x => by simp [dst_self]
              dist_comm := fun x y => by rw [hs]
              dist_triangle := fun x y z => ?_
              eq_of_dist_eq_zero := fun {x y} h => ?_ }, fun x y => ?_⟩
    · rw [← ENNReal.toReal_add (hf x y).ne (hf y z).ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hf x y, hf y z⟩).ne (dst_triangle A x y z)
    · exact h0 x y (((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (hf x y).ne)
    · exact (ENNReal.ofReal_toReal (hf x y).ne).symm

/-- The set of all functions `φ` with `φ(x) ≤ d(x,y) + φ(y)`. -/
def Hat (A : VCat Cost X) : Type w := {φ : X → ℝ≥0∞ // ∀ x y, φ x ≤ dst A x y + φ y}

/-- The numbers `t` with `ψ ≤ φ + t`. -/
def bounds (φ ψ : X → ℝ≥0∞) : Set ℝ≥0∞ := {t | ∀ x, ψ x ≤ φ x + t}

/-- Step 3. The least `t` exists: the set contains `∞` and is closed under infima. -/
theorem isLeast_bounds (φ ψ : X → ℝ≥0∞) : IsLeast (bounds φ ψ) (sInf (bounds φ ψ)) := by
  refine ⟨fun x => ?_, fun t ht => sInf_le ht⟩
  rw [ENNReal.add_sInf]
  exact le_iInf₂ fun t ht => ht x

theorem top_mem_bounds (φ ψ : X → ℝ≥0∞) : ∞ ∈ bounds φ ψ := fun x => by simp

/-- Step 3. The set of functions with `D` is an enriched category. -/
noncomputable def hatCat (A : VCat Cost X) : VCat Cost (Hat A) :=
  ofDistance (fun φ ψ => sInf (bounds φ.1 ψ.1))
    (fun φ => le_antisymm (sInf_le fun x => by simp) zero_le)
    (fun φ ψ χ => sInf_le fun x => by
      calc χ.1 x ≤ ψ.1 x + sInf (bounds ψ.1 χ.1) := (isLeast_bounds ψ.1 χ.1).1 x
        _ ≤ (φ.1 x + sInf (bounds φ.1 ψ.1)) + sInf (bounds ψ.1 χ.1) :=
            add_le_add ((isLeast_bounds φ.1 ψ.1).1 x) le_rfl
        _ = _ := add_assoc _ _ _)

/-- Step 3. The function `h_a(x) = d(x,a)`. -/
def rep (A : VCat Cost X) (a : X) : Hat A := ⟨fun x => dst A x a, fun x y => dst_triangle A x y a⟩

/-- Step 4. Yoneda's lemma: `D(h_a, φ) = φ(a)`. -/
theorem yoneda (A : VCat Cost X) (a : X) (φ : Hat A) : dst (hatCat A) (rep A a) φ = φ.1 a := by
  apply le_antisymm
  · exact sInf_le fun x => φ.2 x a
  · have h : φ.1 a ≤ dst A a a + sInf (bounds (rep A a).1 φ.1) :=
      (isLeast_bounds (rep A a).1 φ.1).1 a
    rwa [dst_self, zero_add] at h

/-- **cat.monoidal.enriched.proof**, all parts. (a) Categories and functors enriched in `[0,∞]` are
spaces with a distance and maps that do not increase it. (b) The ordinary metric spaces among them.
(c) The space of functions `Hat A` with the least `t` as distance is an enriched category, and
`D(h_a, φ) = φ(a)`, `D(h_a, h_b) = d(a,b)`. -/
theorem enriched :
    (∀ X : Type w, Function.Injective (dst : VCat Cost X → X → X → ℝ≥0∞) ∧
      ∀ d : X → X → ℝ≥0∞, (∃ A : VCat Cost X, dst A = d) ↔
        (∀ x, d x x = 0) ∧ ∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ {X Y : Type w} (A : VCat Cost X) (B : VCat Cost Y),
      Function.Injective (VFunctor.obj : VFunctor A B → X → Y) ∧
      ∀ f : X → Y, (∃ F : VFunctor A B, F.obj = f) ↔ ∀ x y, dst B (f x) (f y) ≤ dst A x y) ∧
    (∀ {X : Type w} (A : VCat Cost X),
      (∃ m : MetricSpace X, ∀ x y, dst A x y = ENNReal.ofReal (m.dist x y)) ↔
        (∀ x y, dst A x y < ∞) ∧ (∀ x y, dst A x y = dst A y x) ∧
          ∀ x y, dst A x y = 0 → x = y) ∧
    (∀ {X : Type w} (A : VCat Cost X), ∃ E : VCat Cost (Hat A),
      (∀ φ ψ : Hat A, IsLeast {t | ∀ x, ψ.1 x ≤ φ.1 x + t} (dst E φ ψ)) ∧
      ∃ h : X → Hat A, (∀ a x, (h a).1 x = dst A x a) ∧ (∀ a φ, dst E (h a) φ = φ.1 a) ∧
        ∀ a b, dst E (h a) (h b) = dst A a b) :=
  ⟨partA_categories, partA_functors, partB, fun A => ⟨hatCat A, fun φ ψ => isLeast_bounds φ.1 ψ.1,
    rep A, fun _ _ => rfl, yoneda A, fun a b => yoneda A a (rep A b)⟩⟩

end Arche.Lessons.Monoidal.Enriched
