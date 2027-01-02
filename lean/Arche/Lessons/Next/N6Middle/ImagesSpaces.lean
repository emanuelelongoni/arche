import Arche.Lessons.Next.N6Middle.Diagonal
import Arche.Lessons.First.W4Topology.RecogniseQuotients
import Mathlib.Topology.MetricSpace.Bounded

/-!
Both images among topological spaces: cat.middle.false-subspace.witness, and the spaces for part (c)
of x.cat.middle.images. A space of classes has the quotient topology, a part of a space the subspace
topology. In Lean `f ≫ g` is the prose `g ∘ f`. The winding is `FunctionCategories.wrap`, and an image
is `ImagesInCategories.IsImage`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Middle.ImagesSpaces

open CategoryTheory
open Arche.Lessons.Category Arche.Lessons.Category.Universal
open Arche.Lessons.Category.IsomorphismRules (ofConcrete isoSpaces)
open Arche.Lessons.Category.FunctionCategories (wrap wrapBijective UnitCircle monicOfInjective)
open Arche.Lessons.Category.SubobjectMeets (Monic)
open Arche.Lessons.Category.Subobjects (subspace whole)
open Arche.Lessons.Category.ImagesInCategories (IsImage monicIsImage imageUnique)
open Arche.Lessons.First.W4Topology

universe u

/-! ### The interval and the circle -/

/-- The interval `[0, 1)` as a space. -/
abbrev interval : TopCat.{0} := TopCat.of (Set.Ico (0 : ℝ) 1)

/-- The unit circle in the plane as a space. -/
abbrev circle : TopCat.{0} := TopCat.of UnitCircle

/-- The circle is closed and bounded in the plane. -/
theorem circleCompact : CompactSpace UnitCircle := by
  have closed : IsClosed {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have bounded : Bornology.IsBounded {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun p hp => ?_
    have hp : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg p.2]))
      (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg p.1]))
  exact isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded closed bounded)

/-- The interval is not closed in the line: it lacks the end `1`. -/
theorem intervalNotCompact : ¬ CompactSpace (Set.Ico (0 : ℝ) 1) := by
  intro compact
  have closed := (isCompact_iff_compactSpace.mpr compact).isClosed.closure_eq
  rw [closure_Ico zero_ne_one] at closed
  have : (1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := closed ▸ Set.right_mem_Icc.mpr zero_le_one
  exact lt_irrefl _ this.2

/-- Compactness passes along a homeomorphism, so the two spaces are different. -/
theorem notHomeomorphic : IsEmpty (Set.Ico (0 : ℝ) 1 ≃ₜ UnitCircle) :=
  ⟨fun h => haveI := circleCompact; intervalNotCompact h.symm.compactSpace⟩

theorem noIsomorphism (h : interval ⟶ circle) : ¬ IsIso h := fun iso =>
  ((isoSpaces h).mp iso).elim fun e _ => notHomeomorphic.false e

theorem wrapMonic : Mono wrap := monicOfInjective (ofConcrete TopCat.{0}) _ wrapBijective.1

/-- Step 1. The winding is monic, so it is its own image. -/
theorem windingImage : IsImage wrap ⟨interval, wrap, wrapMonic⟩ := monicIsImage wrap wrapMonic

/-- Step 2. The circle with its identity is no image: images are isomorphic. -/
theorem wholeNoImage : ¬ IsImage wrap (whole circle) := by
  intro h
  obtain ⟨w, _, iso, _⟩ := ((imageUnique windingImage).2.2 (whole circle)).2 h
  exact noIsomorphism w iso

/-- Step 2, the set of the values with the topology of a part of the circle. It is the whole
circle, so it is an image only if the circle is. -/
theorem valuesNoImage : ¬ IsImage wrap (subspace (Set.range wrap)) := by
  rw [Set.range_eq_univ.mpr wrapBijective.2]
  intro h
  refine wholeNoImage ((ImagesInCategories.imageIff h (whole circle)).mpr ⟨?_, ?_⟩)
  · exact ⟨Subobjects.toFull circle, Subobjects.fullIdentity circle⟩
  · exact Subobjects.greatestSubobject _

/-! ### The image of a continuous map -/

section
variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The space of all pairs `(x, x')` with `f(x) = f(x')`. -/
def pairs : TopCat.{u} := TopCat.of {p : X × X // f p.1 = f p.2}

def first : pairs f ⟶ X := TopCat.ofHom ⟨fun p => p.1.1, continuous_fst.comp continuous_subtypeVal⟩

def second : pairs f ⟶ X := TopCat.ofHom ⟨fun p => p.1.2, continuous_snd.comp continuous_subtypeVal⟩

/-- The classes for the relation `f(x) = f(x')`, with the quotient topology. -/
def classes : TopCat.{u} := TopCat.of (Quotient (Setoid.ker f))

/-- The projection. -/
def proj : X ⟶ classes f := TopCat.ofHom ⟨RecogniseQuotients.cls f, continuous_quot_mk⟩

/-- The map from the classes to `Y` given by `f`. -/
def bar : classes f ⟶ Y :=
  TopCat.ofHom ⟨RecogniseQuotients.bar f, RecogniseQuotients.bar_continuous f.hom.continuous⟩

theorem proj_bar : proj f ≫ bar f = f := rfl

theorem barInjective : Function.Injective (bar f) := by
  rintro ⟨x⟩ ⟨x'⟩ h
  exact Quotient.sound (s := Setoid.ker f) h

theorem barMonic : Mono (bar f) := monicOfInjective (ofConcrete TopCat.{u}) _ (barInjective f)

/-- The two projections are a kernel pair. -/
theorem pairsKernel : Pullback f f (first f) (second f) := by
  refine ⟨ConcreteCategory.hom_ext _ _ fun p => p.2, fun T i j hij => ?_⟩
  refine ⟨TopCat.ofHom ⟨fun t => ⟨(i t, j t), ConcreteCategory.congr_hom hij t⟩,
    (i.hom.continuous.prodMk j.hom.continuous).subtype_mk _⟩, ⟨rfl, rfl⟩, ?_⟩
  rintro w ⟨h₁, h₂⟩
  exact ConcreteCategory.hom_ext _ _ fun t => Subtype.ext
    (Prod.ext (ConcreteCategory.congr_hom h₁ t) (ConcreteCategory.congr_hom h₂ t))

/-- Step 3. The projection is a coequaliser of the two projections. -/
theorem projCoequaliser : Coequaliser (first f) (second f) (proj f) := by
  refine ⟨ConcreteCategory.hom_ext _ _ fun p => Quotient.sound (s := Setoid.ker f) p.2,
    fun Z k hk => ?_⟩
  have constant (x x' : X) (h : f x = f x') : k x = k x' :=
    ConcreteCategory.congr_hom hk (⟨(x, x'), h⟩ : {p : X × X // f p.1 = f p.2})
  refine ⟨TopCat.ofHom ⟨Quotient.lift k constant, k.hom.continuous.quotient_lift _⟩, rfl, ?_⟩
  intro w hw
  refine ConcreteCategory.hom_ext _ _ ?_
  rintro ⟨x⟩
  exact ConcreteCategory.congr_hom hw x

/-- Step 3, the conclusion, by cat.middle.diagonal. -/
theorem classesImage : IsImage f ⟨classes f, bar f, barMonic f⟩ :=
  (Diagonal.diagonal (first f) (second f) (proj f) (bar f) f (projCoequaliser f) (barMonic f)
    (proj_bar f).symm).1.2

end

/-- Certifies `cat.middle.false-subspace.witness`: steps 1, 2 and 3, and the refuted claim. -/
theorem falseSubspace :
    -- Step 1: the winding is continuous (it is an arrow of spaces) and bijective, and its own image.
    (∀ t : Set.Ico (0 : ℝ) 1, (wrap t).1 =
      (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) ∧
    Function.Bijective wrap ∧ IsImage wrap ⟨interval, wrap, wrapMonic⟩ ∧
    -- Step 2: one space is compact and the other is not; the circle is not an image.
    Set.range wrap = Set.univ ∧ CompactSpace UnitCircle ∧ ¬ CompactSpace (Set.Ico (0 : ℝ) 1) ∧
    ¬ IsImage wrap (whole circle) ∧
    -- The claim is false.
    (¬ ∀ (X Y : TopCat.{0}) (f : X ⟶ Y), IsImage f (subspace (Set.range f))) ∧
    -- Step 3: the image of each continuous map.
    ∀ (X Y : TopCat.{u}) (f : X ⟶ Y),
      Coequaliser (first f) (second f) (proj f) ∧ proj f ≫ bar f = f ∧
      Function.Injective (bar f) ∧ IsImage f ⟨classes f, bar f, barMonic f⟩ :=
  ⟨fun _ => rfl, wrapBijective, windingImage, Set.range_eq_univ.mpr wrapBijective.2, circleCompact,
    intervalNotCompact, wholeNoImage, fun claim => valuesNoImage (claim _ _ wrap),
    fun _ _ f => ⟨projCoequaliser f, proj_bar f, barInjective f, classesImage f⟩⟩

end Arche.Lessons.Next.N6Middle.ImagesSpaces
