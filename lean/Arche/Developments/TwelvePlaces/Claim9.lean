import Arche.Developments.CountingThrough.Claim4
import Arche.Lessons.Category.MultigraphCategory
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.ContinuousMap.Basic

set_option autoImplicit false

namespace Arche.Developments.TwelvePlaces.Claim9

/-!
Certificate for the claim `m9` of `dev.cat.product-examples.slice.twelve-places`, stated in the margin note
to "This is no accident". `One` is a set with exactly one element, `default`. `Multiplicative ℤ` is the group
of the integers with addition. `ofAdd 1` is the integer `1` in it. Rings have a `1` and need not be
commutative, and homomorphisms send `1` to `1`.
-/

open Polynomial
open Arche.Lessons.Category.MultigraphCategory (Graph Hom)

universe u v w

/-- The graph with one point and no edge. -/
def aPoint : Graph.{0, 0} := ⟨Unit, Empty, Empty.elim, Empty.elim⟩

/-- The graph with two points and one edge between them. -/
def anEdge : Graph.{0, 0} := ⟨Fin 2, Unit, fun _ => 0, fun _ => 1⟩

/-- Claim `m9`. In each line the arrows from the one object to `X` correspond to the elements of `X`: to an
arrow belongs its value at the only point, at the integer `1`, or at the letter `x`. The last two lines are
the graphs of the margin note, one that sees the points and one that sees the edges. -/
theorem certificate :
    (∀ (One : Type v) [Unique One] (X : Type u), Function.Bijective fun f : One → X => f default) ∧
    (∀ (One : Type v) [Unique One] [PartialOrder One] (X : Type u) [PartialOrder X],
      Function.Bijective fun f : One →o X => f default) ∧
    (∀ (G : Type u) [Group G],
      Function.Bijective fun f : Multiplicative ℤ →* G => f (Multiplicative.ofAdd 1)) ∧
    (∀ (R : Type u) [Ring R], Function.Bijective fun f : ℤ[X] →+* R => f X) ∧
    (∀ (One : Type v) [Unique One] [TopologicalSpace One] (X : Type u) [TopologicalSpace X],
      Function.Bijective fun f : C(One, X) => f default) ∧
    (∀ G : Graph.{u, w}, Function.Bijective fun f : Hom aPoint G => f.onV ()) ∧
    ∀ G : Graph.{u, w}, Function.Bijective fun f : Hom anEdge G => f.onE () := by
  refine ⟨fun One _ X => ⟨fun f g h => funext fun z => ?_, fun x => ⟨fun _ => x, rfl⟩⟩,
    fun One _ _ X _ => ⟨fun f g h => OrderHom.ext _ _ (funext fun z => ?_),
      fun x => ⟨⟨fun _ => x, fun _ _ _ => le_rfl⟩, rfl⟩⟩,
    fun G _ => ⟨fun f g h => MonoidHom.ext_mint h, fun x => ⟨zpowersHom G x, by simp⟩⟩,
    fun R _ => ⟨fun f g h => ?_, fun r => ?_⟩,
    fun One _ _ X _ => ⟨fun f g h => ContinuousMap.ext fun z => ?_, fun x => ⟨ContinuousMap.const _ x, rfl⟩⟩,
    fun G => ⟨fun f g h => Hom.eq (funext fun _ => h) (funext fun e => e.elim), fun x =>
      ⟨⟨fun _ => x, Empty.elim, funext fun e => e.elim, funext fun e => e.elim⟩, rfl⟩⟩,
    fun G => ⟨fun f g h => ?_, fun e => ⟨⟨![G.s e, G.t e], fun _ => e, rfl, rfl⟩, rfl⟩⟩⟩
  · rw [Unique.eq_default z]
    exact h
  · rw [Unique.eq_default z]
    exact h
  · obtain ⟨k, _, _, only⟩ := Arche.Developments.CountingThrough.Claim4.evaluation R (g X)
    exact (only f h).trans (only g rfl).symm
  · obtain ⟨k, hk, _⟩ := Arche.Developments.CountingThrough.Claim4.evaluation R r
    exact ⟨k, hk⟩
  · rw [Unique.eq_default z]
    exact h
  · -- The edge decides the two points.
    have edges : f.onE = g.onE := funext fun _ => h
    refine Hom.eq (funext fun (i : Fin 2) => ?_) edges
    match i with
    | 0 => exact (congrFun f.source ()).symm.trans ((congrArg G.s h).trans (congrFun g.source ()))
    | 1 => exact (congrFun f.target ()).symm.trans ((congrArg G.t h).trans (congrFun g.target ()))

end Arche.Developments.TwelvePlaces.Claim9
