import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatIsReached.Claim6

open Finset

/-!
Certificate for the claim `m6` of `dev.lin.spaces.span.what-is-reached`: a network of lamps. The
lamps are the vertices of a finite graph, the switches are its edges, and a state is a function from
the vertices to the field with two elements.
-/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vector of an edge: 1 at its two ends and 0 elsewhere. -/
def edgeVec (e : Sym2 V) : V → ZMod 2 := fun x => if x ∈ e then 1 else 0

/-- What can be reached: the span of the vectors of all edges. -/
def reach (G : SimpleGraph V) : Submodule (ZMod 2) (V → ZMod 2) :=
  Submodule.span (ZMod 2) (edgeVec '' G.edgeSet)

/-- The state in which only the lamp `p` is lit. -/
def one (p : V) : V → ZMod 2 := fun x => if x = p then 1 else 0

/-- The sum of the values of `f` on a connected component. -/
noncomputable def compSum (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  open Classical in ∑ x ∈ univ.filter (fun x => G.connectedComponentMk x = C), LinearMap.proj x

open Classical in
omit [DecidableEq V] in
/-- The value of `compSum` written out as a sum. -/
theorem compSum_apply (G : SimpleGraph V) (C : G.ConnectedComponent) (f : V → ZMod 2) :
    compSum G C f = ∑ x ∈ univ.filter (fun x => G.connectedComponentMk x = C), f x := by
  simp [compSum]

omit [Fintype V] in
/-- The vector of an edge is the sum of the states of its two ends. -/
theorem edgeVec_eq {p q : V} (h : p ≠ q) : edgeVec s(p, q) = one p + one q := by
  ext x
  by_cases hp : x = p
  · subst hp
    simp [edgeVec, one, h]
  · by_cases hq : x = q
    · subst hq
      simp [edgeVec, one, hp]
    · simp [edgeVec, one, hp, hq]

omit [Fintype V] in
/-- To change a lamp twice is to leave it alone. -/
theorem one_add_self (p : V) : one p + one p = 0 := by
  ext x
  exact CharTwo.add_self_eq_zero _

/-- A single lit lamp has the sum 1 in its own component and 0 in the others. -/
theorem compSum_one (G : SimpleGraph V) (C : G.ConnectedComponent) (p : V) [Decidable
    (G.connectedComponentMk p = C)] :
    compSum G C (one p) = if G.connectedComponentMk p = C then 1 else 0 := by
  classical
  rw [compSum_apply]
  simp [one, Finset.sum_ite_eq']

/-- The witness: every state that can be reached has the sum 0 in every component. -/
theorem compSum_eq_zero {G : SimpleGraph V} {f : V → ZMod 2} (hf : f ∈ reach G)
    (C : G.ConnectedComponent) : compSum G C f = 0 := by
  classical
  have hle : reach G ≤ LinearMap.ker (compSum G C) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨e, he, rfl⟩
    induction e with
    | mk p q =>
      have hadj : G.Adj p q := he
      have hc : G.connectedComponentMk p = G.connectedComponentMk q :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      change compSum G C _ = 0
      rw [edgeVec_eq hadj.ne, map_add, compSum_one, compSum_one, hc]
      exact CharTwo.add_self_eq_zero _
  exact LinearMap.mem_ker.1 (hle hf)

omit [Fintype V] in
/-- Pressing all switches of a walk, in order, changes the two ends and nothing else. -/
theorem walk_sum {G : SimpleGraph V} {p q : V} (w : G.Walk p q) :
    (w.edges.map edgeVec).sum = one p + one q := by
  induction w with
  | nil => simp [one_add_self]
  | @cons p r q h w ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, ih, edgeVec_eq h.ne]
    rw [add_assoc, ← add_assoc (one r), one_add_self, zero_add]

omit [Fintype V] in
/-- Two lamps joined by a walk can be lit together (the state is 0 if they are the same lamp). -/
theorem pair_mem {G : SimpleGraph V} {p q : V} (h : G.Reachable p q) :
    one p + one q ∈ reach G := by
  obtain ⟨w⟩ := h
  rw [← walk_sum w]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact Submodule.subset_span ⟨e, w.edges_subset_edgeSet he, rfl⟩

/-- A state with the sum 0 in every component can be reached. -/
theorem mem_reach {G : SimpleGraph V} {f : V → ZMod 2} (hf : ∀ C, compSum G C f = 0) :
    f ∈ reach G := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  -- move every lit lamp to a chosen lamp `r C` of its component
  let r : G.ConnectedComponent → V := fun C => C.out
  have hr : ∀ C, G.connectedComponentMk (r C) = C := fun C => Quot.out_eq C
  have h1 : f = ∑ x, f x • one x := by
    ext y
    simp [one, Finset.sum_apply]
  have h2 : ∑ x, f x • one (r (G.connectedComponentMk x)) = 0 := by
    rw [← Finset.sum_fiberwise univ (fun x => G.connectedComponentMk x)]
    refine Finset.sum_eq_zero fun C _ => ?_
    have : ∑ x ∈ univ.filter (fun x => G.connectedComponentMk x = C),
        f x • one (r (G.connectedComponentMk x)) =
        (∑ x ∈ univ.filter (fun x => G.connectedComponentMk x = C), f x) • one (r C) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2]
    rw [this, ← compSum_apply, hf C, zero_smul]
  have h3 : f = ∑ x, f x • (one x + one (r (G.connectedComponentMk x))) := by
    simp only [smul_add, Finset.sum_add_distrib]
    rw [h2, add_zero, ← h1]
  rw [h3]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
    (pair_mem (SimpleGraph.ConnectedComponent.exact (hr _).symm))

omit [DecidableEq V] in
/-- The sum of all values is 0 exactly when the number of values 1 is even. -/
theorem sum_eq_zero_iff (f : V → ZMod 2) :
    ∑ x, f x = 0 ↔ Even (univ.filter fun x => f x = 1).card := by
  have h : ∀ t : ZMod 2, t = if t = 1 then 1 else 0 := by decide
  rw [Finset.sum_congr rfl fun x _ => h (f x), Finset.sum_boole, ZMod.natCast_eq_zero_iff_even]

/-- The claim `m6`. -/
theorem certificate (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    -- a state can be reached exactly when its sum over every connected component is 0
    (∀ f : V → ZMod 2, f ∈ reach G ↔ ∀ C : G.ConnectedComponent,
      open Classical in ∑ x ∈ univ.filter (fun x => G.connectedComponentMk x = C), f x = 0) ∧
    -- if the graph is connected: exactly when the number of values 1 is even
    (G.Connected → ∀ f : V → ZMod 2,
      f ∈ reach G ↔ Even (univ.filter fun x => f x = 1).card) ∧
    -- a path without repeated vertices between two different ends: the sum of the vectors of its
    -- edges is 1 at the two ends and only there
    (∀ (p q : V) (w : G.Walk p q), w.IsPath → p ≠ q →
      ∀ x, (∑ e ∈ w.edges.toFinset, edgeVec e) x = 1 ↔ x = p ∨ x = q) := by
  have key : ∀ f : V → ZMod 2, f ∈ reach G ↔ ∀ C, compSum G C f = 0 :=
    fun f => ⟨compSum_eq_zero, mem_reach⟩
  refine ⟨fun f => ?_, fun hG f => ?_, fun p q w hw hpq x => ?_⟩
  · simp only [key, compSum_apply]
  · classical
    have hall : ∀ C : G.ConnectedComponent,
        univ.filter (fun x => G.connectedComponentMk x = C) = univ := by
      intro C
      refine Finset.filter_true_of_mem fun x _ => ?_
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h y => exact SimpleGraph.ConnectedComponent.sound (hG.preconnected x y)
    rw [key, ← sum_eq_zero_iff]
    simp only [compSum_apply, hall]
    obtain ⟨y⟩ := hG.nonempty
    exact ⟨fun h => h (G.connectedComponentMk y), fun h _ => h⟩
  · rw [List.sum_toFinset _ hw.isTrail.edges_nodup, walk_sum]
    by_cases hp : x = p
    · subst hp
      simp [one, hpq]
    · by_cases hq : x = q
      · subst hq
        simp [one, hp]
      · simp [one, hp, hq]

end Arche.Developments.WhatIsReached.Claim6
