import Arche.Lessons.FilterNet
import Arche.Lessons.First.W4Topology.AtAPoint
import Arche.Lessons.First.W4Topology.Touching

set_option autoImplicit false

/-!
# Nets describe closure, continuity and separation

Certificate for `top.filters.nets-suffice.proof`. Directed sets (`Stages`), the record of a net and
the convergence of a family of sets (`reaches`) are those of `Arche.FilterNet`. Mathlib's filters
are not used.

The stages of a net form a type of some universe. Where the text says "some net", the nets built
here have their stages in the universe of the space; where it says "every net", the stages lie in an
arbitrary universe.
-/

namespace Arche.Lessons.First.W4Topology.Nets

open Set Arche.FilterNet Neighbourhoods AtAPoint Touching

universe u v w

section Definitions

variable {I : Type w} [Preorder I] {X : Type u} [TopologicalSpace X]

/-- `top.net.limits`: a net converges to `x` if its record does. -/
def Converges (η : I → X) (x : X) : Prop := reaches (record η) x

/-- Convergence in terms of stages. -/
theorem converges_iff (η : I → X) (x : X) :
    Converges η x ↔ ∀ U : Set X, IsOpen U → x ∈ U → ∃ i, ∀ j ≥ i, η j ∈ U := Iff.rfl

/-- A net that converges to `x` is finally in each neighbourhood of `x`. -/
theorem Converges.nbhd {η : I → X} {x : X} (h : Converges η x) {N : Set X}
    (hN : IsNeighbourhood N x) : ∃ i, ∀ j ≥ i, η j ∈ N := by
  obtain ⟨U, hU, hx, hUN⟩ := hN
  obtain ⟨i, hi⟩ := h U hU hx
  exact ⟨i, fun j hj => hUN (hi j hj)⟩

end Definitions

variable {X : Type u} [TopologicalSpace X]

/-- The set `D` of all open sets around `x`. -/
structure Around (x : X) where
  /-- the open set -/
  carrier : Set X
  isOpen : IsOpen carrier
  mem : x ∈ carrier

/-- Smaller open sets are later stages. -/
instance (x : X) : Preorder (Around x) where
  le U V := V.carrier ⊆ U.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := Subset.trans k h

/-- The whole space as a stage. -/
def whole (x : X) : Around x := ⟨univ, isOpen_univ, mem_univ x⟩

/-- The common upper bound `U ∩ V`. -/
def meet {x : X} (U V : Around x) : Around x :=
  ⟨U.carrier ∩ V.carrier, U.isOpen.inter V.isOpen, U.mem, V.mem⟩

/-- Step 1: the open sets around `x` form a directed set. -/
theorem stages_around (x : X) : Stages (Around x) :=
  ⟨⟨whole x⟩, fun U V => ⟨meet U V, inter_subset_left, inter_subset_right⟩⟩

/-- Step 1: a net with `x_U ∈ U` converges to `x`. -/
theorem converges_of_mem {x : X} (η : Around x → X) (h : ∀ U, η U ∈ U.carrier) :
    Converges η x :=
  fun U hU hx => ⟨⟨U, hU, hx⟩, fun V hV => (show V.carrier ⊆ U from hV) (h V)⟩

/-- Step 2: a point of the closure is the limit of a net of points of `A`. -/
theorem net_of_closure {A : Set X} {x : X} (hx : x ∈ closure A) :
    ∃ η : Around x → X, (∀ U, η U ∈ A) ∧ Converges η x := by
  have meets : ∀ U : Around x, ∃ a, a ∈ U.carrier ∩ A := fun U =>
    (((touching.{u}.1 X A).2 x).1.1).1 hx U.carrier ⟨U.carrier, U.isOpen, U.mem, Subset.rfl⟩
  choose η hη using meets
  exact ⟨η, fun U => (hη U).2, converges_of_mem η fun U => (hη U).1⟩

/-- Step 2: the limit of a net of points of `A` lies in the closure. -/
theorem closure_of_net {I : Type w} [Preorder I] {A : Set X} {x : X} {η : I → X}
    (hA : ∀ i, η i ∈ A) (h : Converges η x) : x ∈ closure A := by
  refine (((touching.{u}.1 X A).2 x).1.1).2 fun N hN => ?_
  obtain ⟨i, hi⟩ := h.nbhd hN
  exact ⟨η i, hi i le_rfl, hA i⟩

variable {Y : Type v} [TopologicalSpace Y]

/-- Step 3: a function continuous at `x` carries nets that converge to `x` to nets that converge
to `f x`. -/
theorem image_of_contAt {f : X → Y} {x : X} (hf : ContAt inferInstance inferInstance f x)
    {I : Type w} [Preorder I] {η : I → X} (h : Converges η x) :
    Converges (fun i => f (η i)) (f x) :=
  fun V hV hx => h.nbhd (N := f ⁻¹' V) (hf V ⟨V, hV, hx, Subset.rfl⟩)

/-- Step 3: if `f` is not continuous at `x`, some net converges to `x` and its image does not
converge to `f x`. -/
theorem net_of_not_contAt {f : X → Y} {x : X}
    (hf : ¬ ContAt inferInstance inferInstance f x) :
    ∃ η : Around x → X, Converges η x ∧ ¬ Converges (fun U => f (η U)) (f x) := by
  have bad : ∃ V : Set Y, IsOpen V ∧ f x ∈ V ∧ ∀ U : Around x, ¬ U.carrier ⊆ f ⁻¹' V := by
    by_contra! h
    refine hf ?_
    rintro N ⟨V, hV, hx, hVN⟩
    obtain ⟨U, hU⟩ := h V hV hx
    exact ⟨U.carrier, U.isOpen, U.mem, hU.trans (preimage_mono hVN)⟩
  obtain ⟨V, hV, hx, h⟩ := bad
  choose η hη hoff using fun U => not_subset.1 (h U)
  refine ⟨η, converges_of_mem η hη, fun hc => ?_⟩
  obtain ⟨U, hU⟩ := hc V hV hx
  exact hoff U (hU U le_rfl)

/-- Step 4: open sets around two limits of one net meet. -/
theorem limits_meet {I : Type w} [Preorder I] (hI : Stages I) {η : I → X} {x y : X}
    (hx : Converges η x) (hy : Converges η y) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hxU : x ∈ U) (hyV : y ∈ V) : (U ∩ V).Nonempty := by
  obtain ⟨i, hi⟩ := hx U hU hxU
  obtain ⟨j, hj⟩ := hy V hV hyV
  obtain ⟨k, hik, hjk⟩ := hI.2 i j
  exact ⟨η k, hi k hik, hj k hjk⟩

/-- Step 4: the pairs `(U, V)`, with the order in both places, form a directed set. -/
theorem stages_pairs (x y : X) : Stages (Around x × Around y) :=
  ⟨⟨whole x, whole y⟩, fun p q => ⟨(meet p.1 q.1, meet p.2 q.2),
    ⟨inter_subset_left, inter_subset_left⟩, ⟨inter_subset_right, inter_subset_right⟩⟩⟩

/-- Step 4: if all open sets around `x` and around `y` meet, some net converges to both. -/
theorem net_with_two_limits {x y : X}
    (h : ∀ U V : Set X, IsOpen U → IsOpen V → x ∈ U → y ∈ V → (U ∩ V).Nonempty) :
    ∃ η : Around x × Around y → X, Converges η x ∧ Converges η y := by
  choose η hη using fun p : Around x × Around y =>
    h p.1.carrier p.2.carrier p.1.isOpen p.2.isOpen p.1.mem p.2.mem
  refine ⟨η, fun U hU hx => ⟨(⟨U, hU, hx⟩, whole y), fun q hq => ?_⟩,
    fun V hV hy => ⟨(whole x, ⟨V, hV, hy⟩), fun q hq => ?_⟩⟩
  · exact (show q.1.carrier ⊆ U from hq.1) (hη q).1
  · exact (show q.2.carrier ⊆ V from hq.2) (hη q).2

/-- Certifies `top.filters.nets-suffice.proof`, parts (a), (b) and (c). Each equivalence is given by
its two implications: a net that has to be found has its stages in the universe `u` of `X`, and a
net that is given has its stages in any universe `w`. For `w = u` these are the equivalences of the
text. -/
theorem nets_suffice (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
    (∀ (A : Set X) (x : X),
      (x ∈ closure A → ∃ (I : Type u) (_ : Preorder I) (η : I → X),
        Stages I ∧ (∀ i, η i ∈ A) ∧ Converges η x) ∧
      ∀ (I : Type w) [Preorder I] (η : I → X), Stages I → (∀ i, η i ∈ A) → Converges η x →
        x ∈ closure A) ∧
    (∀ (f : X → Y) (x : X),
      (ContAt inferInstance inferInstance f x → ∀ (I : Type w) [Preorder I] (η : I → X),
        Stages I → Converges η x → Converges (fun i => f (η i)) (f x)) ∧
      ((∀ (I : Type u) [Preorder I] (η : I → X),
        Stages I → Converges η x → Converges (fun i => f (η i)) (f x)) →
          ContAt inferInstance inferInstance f x)) ∧
    (T2Space X → ∀ (I : Type w) [Preorder I] (η : I → X) (x y : X),
      Stages I → Converges η x → Converges η y → x = y) ∧
    ((∀ (I : Type u) [Preorder I] (η : I → X) (x y : X),
      Stages I → Converges η x → Converges η y → x = y) → T2Space X) := by
  refine ⟨fun A x => ⟨fun hx => ?_, fun I _ η _ => closure_of_net⟩,
    fun f x => ⟨fun hf I _ η _ => image_of_contAt hf, fun h => ?_⟩, ?_, fun h => ⟨?_⟩⟩
  · obtain ⟨η, hη⟩ := net_of_closure hx
    exact ⟨Around x, inferInstance, η, stages_around x, hη⟩
  · by_contra hf
    obtain ⟨η, hx, hfx⟩ := net_of_not_contAt hf
    exact hfx (h (Around x) η (stages_around x) hx)
  · intro hX I _ η x y hI hx hy
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := hX.t2 hne
    exact (limits_meet hI hx hy hU hV hxU hyV).ne_empty hUV.inter_eq
  · intro x y hne
    by_contra hsep
    obtain ⟨η, hx, hy⟩ := net_with_two_limits (x := x) (y := y) fun U V hU hV hxU hyV => by
      by_contra hn
      exact hsep ⟨U, V, hU, hV, hxU, hyV, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn)⟩
    exact hne (h _ η x y (stages_pairs x y) hx hy)

end Arche.Lessons.First.W4Topology.Nets
