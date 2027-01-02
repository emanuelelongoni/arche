import Mathlib.Order.Setoid.Partition
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic

/-!
# The canonical factorisation, with the inverse defined first

A map sends each of its values to the fibre over it. This map needs no check that it is well
defined, it is a bijection onto the classes of the kernel, and its inverse factorises the map.
-/

namespace Arche.Lessons.GroupProofs.Order.FibresOfAMap

variable {X Y : Type*}

/-- The class of `x` for the relation `f x = f y`. -/
def classOf (f : X → Y) (x : X) : Set X := {z | f z = f x}

/-- The quotient set, whose elements are the classes. -/
def ClassSet (f : X → Y) : Type _ := {C : Set X // ∃ x, C = classOf f x}

/-- The projection of `X` onto the classes. -/
def proj (f : X → Y) (x : X) : ClassSet f := ⟨classOf f x, x, rfl⟩

/-- The class of `x` is the fibre over `f x`. -/
theorem classOf_eq_fibre (f : X → Y) (x : X) : classOf f x = f ⁻¹' {f x} := rfl

/-- The map `γ`, defined on elements of the image. -/
def gamma (f : X → Y) (y : Set.range f) : ClassSet f :=
  ⟨f ⁻¹' {y.1}, by
    obtain ⟨_, x, rfl⟩ := y
    exact ⟨x, rfl⟩⟩

theorem gamma_apply (f : X → Y) (x : X) : gamma f ⟨f x, x, rfl⟩ = proj f x := rfl

theorem gamma_bijective (f : X → Y) : Function.Bijective (gamma f) := by
  constructor
  · rintro ⟨_, x, rfl⟩ ⟨y', hy'⟩ h
    have h' : f ⁻¹' {f x} = f ⁻¹' {y'} := congrArg Subtype.val h
    have hx : x ∈ f ⁻¹' {y'} := h' ▸ (rfl : f x = f x)
    exact Subtype.ext hx
  · rintro ⟨_, x, rfl⟩
    exact ⟨⟨f x, x, rfl⟩, rfl⟩

/-- Atom `grp.order.canonical-factorisation.proof-send-each-value-to-its-fibre`.
The classes are those of the equivalence relation `f x = f y`, the class of `x` is the fibre over
`f x`, and `β` is a bijection from the classes to the image with `β [x] = f x`, with `f = ι ∘ β ∘ π`
and with the fibre over `y` going to `y`. For finite `X` the sizes of the fibres over the image add
up to that of `X`. The map `β` is the inverse of `γ`, which sends `y` to its fibre. -/
theorem canonical_factorisation (f : X → Y) :
    Equivalence (fun x y : X => f x = f y) ∧
    (∀ x, (proj f x).1 = {z | f z = f x}) ∧
    (∀ x, (proj f x).1 = f ⁻¹' {f x}) ∧
    (∀ x y, proj f x = proj f y ↔ f x = f y) ∧
    (∃ β : ClassSet f → Set.range f, Function.Bijective β ∧
      (∀ x, β (proj f x) = ⟨f x, x, rfl⟩) ∧
      f = (Subtype.val : Set.range f → Y) ∘ β ∘ proj f ∧
      (∀ (y : Set.range f) (C : ClassSet f), C.1 = f ⁻¹' {y.1} → β C = y) ∧
      ∀ C : ClassSet f, C.1 = f ⁻¹' {(β C).1}) ∧
    (∀ [Finite X], Nat.card X =
      ∑ y ∈ (Set.finite_range f).toFinset, Nat.card (f ⁻¹' {y})) := by
  classical
  let e := Equiv.ofBijective (gamma f) (gamma_bijective f)
  have hβ : ∀ x, e.symm (proj f x) = ⟨f x, x, rfl⟩ := fun x =>
    e.symm_apply_eq.mpr (gamma_apply f x).symm
  refine ⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, fun _ => rfl, fun _ => rfl,
    fun x y => ⟨fun h => ?_, fun h => ?_⟩,
    ⟨e.symm, e.symm.bijective, hβ, ?_, fun y C hC => ?_, fun C => ?_⟩, ?_⟩
  · have := congrArg e.symm h
    rw [hβ, hβ] at this
    exact congrArg Subtype.val this
  · exact Subtype.ext (by simp only [proj, classOf, h])
  · funext x
    exact (congrArg Subtype.val (hβ x)).symm
  · exact e.symm_apply_eq.mpr (Subtype.ext hC)
  · exact (congrArg Subtype.val (e.apply_symm_apply C)).symm
  · intro _
    have := Fintype.ofFinite X
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := (Set.finite_range f).toFinset) (fun x _ => by simp)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, h]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp

end Arche.Lessons.GroupProofs.Order.FibresOfAMap
