import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Arche.Lessons.Sheaves.Basic

/-! Auxiliary sheaves of functions for the files `EgFunctions`, `Exponential`, `FalseSurjective`:
functions on open sets of an open part `X` of a normed space `E` with a property that depends only
on the values near each point. -/

open TopologicalSpace Topology Filter
noncomputable section
namespace Arche.Lessons.Sheaves

variable {X : Type} [TopologicalSpace X] {E : Type} [TopologicalSpace E] {A : Type} [AddCommGroup A]

/-- A function on an open set `U ⊆ X`, regarded as a function on `E` with the value `0` outside. -/
def ext (e : X → E) {U : Opens X} (f : U → A) : E → A := Function.extend (fun u : U => e u.1) f 0

variable {e : X → E}

lemma ext_apply (he : IsOpenEmbedding e) {U : Opens X} (f : U → A) (u : U) :
    ext e f (e u.1) = f u :=
  (he.injective.comp Subtype.val_injective).extend_apply f 0 u

/-- Near a point of `U` the values of `f` are those of the extended function. -/
lemma near (he : IsOpenEmbedding e) {U : Opens X} {p : E → Prop} {x : X} (hx : x ∈ U)
    (h : ∀ u : U, p (e u.1)) : ∀ᶠ y in 𝓝 (e x), p y := by
  filter_upwards [(he.isOpenMap _ U.2).mem_nhds ⟨x, hx, rfl⟩]
  rintro - ⟨u, hu, rfl⟩
  exact h ⟨u, hu⟩

lemma ext_res (he : IsOpenEmbedding e) {U V : Opens X} (h : V ≤ U) (f : U → A) {x : X}
    (hx : x ∈ V) : ext e (fun v : V => f ⟨v.1, h v.2⟩) =ᶠ[𝓝 (e x)] ext e f :=
  near he hx fun v => (ext_apply he _ v).trans (ext_apply he f ⟨v.1, h v.2⟩).symm

/-- A property of functions `E → A` at a point that depends only on the values near the point and is
stable under sums. -/
structure PointProperty (E A : Type) [TopologicalSpace E] [AddCommGroup A] where
  holds : (E → A) → E → Prop
  congr : ∀ {f g : E → A} {x}, f =ᶠ[𝓝 x] g → holds f x → holds g x
  zero : ∀ x, holds 0 x
  add : ∀ {f g : E → A} {x}, holds f x → holds g x → holds (f + g) x
  neg : ∀ {f : E → A} {x}, holds f x → holds (-f) x

/-- The functions on open sets that have the property at each point. -/
def pointCondition (P : PointProperty E A) (he : IsOpenEmbedding e) : LocalCondition X A where
  good U :=
    { carrier := {f | ∀ x : U, P.holds (ext e f) (e x.1)}
      zero_mem' := fun x => P.congr (near he x.2 fun u => (ext_apply he (0 : U → A) u).symm) (P.zero _)
      add_mem' := fun {f g} hf hg x => P.congr (near he x.2 fun u => by
        rw [Pi.add_apply, ext_apply he, ext_apply he, ext_apply he]; rfl) (P.add (hf x) (hg x))
      neg_mem' := fun {f} hf x => P.congr (near he x.2 fun u => by
        rw [Pi.neg_apply, ext_apply he, ext_apply he]; rfl) (P.neg (hf x)) }
  res h _ hf x := P.congr (ext_res he h _ x.2).symm (hf ⟨x.1, h x.2⟩)
  loc {U f} H x := by
    obtain ⟨V, hx, h, hf⟩ := H x.1 x.2
    exact P.congr (ext_res he h f hx) (hf ⟨x.1, hx⟩)

/-- A function on `E` with the property at the points of `U` gives a section over `U`. -/
lemma good_of {P : PointProperty E A} (he : IsOpenEmbedding e) {U : Opens X} {f : U → A}
    {g : E → A} (hg : ∀ u : U, g (e u.1) = f u) (h : ∀ u : U, P.holds g (e u.1)) :
    f ∈ (pointCondition P he).good U := fun x =>
  P.congr (near he x.2 fun u => (hg u).trans (ext_apply he f u).symm) (h x)

/-- Complex differentiability. -/
def holo : PointProperty ℂ ℂ where
  holds f x := DifferentiableAt ℂ f x
  congr h hf := hf.congr_of_eventuallyEq h.symm
  zero _ := differentiableAt_const 0
  add := DifferentiableAt.add
  neg := DifferentiableAt.neg

/-- Complex differentiability of functions without zeros; the group is written additively. -/
def holoUnits : PointProperty ℂ (Additive ℂˣ) where
  holds f x := DifferentiableAt ℂ (fun y => ((f y).toMul : ℂ)) x
  congr h hf := hf.congr_of_eventuallyEq (h.symm.fun_comp fun a => (a.toMul : ℂ))
  zero _ := differentiableAt_const 1
  add hf hg := hf.mul hg
  neg hf := (hf.inv (Units.ne_zero _)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp)

/-- The sheaf `𝒪` of holomorphic functions on an open set `X ⊆ ℂ`. -/
abbrev holomorphic (X : Opens ℂ) : Presheaf X :=
  functions (pointCondition holo X.2.isOpenEmbedding_subtypeVal)

/-- The sheaf `𝒪*` of holomorphic functions without zeros on `X ⊆ ℂ`, with multiplication. -/
abbrev holomorphicUnits (X : Opens ℂ) : Presheaf X :=
  functions (pointCondition holoUnits X.2.isOpenEmbedding_subtypeVal)

end Arche.Lessons.Sheaves
