import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph

namespace Arche.Developments.SameGraph.Claim2

/-!
Certificate for the claim `m2` of `dev.comb.graphs.maps.same-graph`, stated in the section "A matching
that respects the answers" and after the proof of the theorem on figures and their missing lines.
-/

/-- The cycle on the remainders modulo `5`: neighbours differ by `1` or `-1`. -/
def pentagon : SimpleGraph (ZMod 5) where
  Adj x y := x - y = 1 ∨ x - y = -1
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel pentagon.Adj := fun x y =>
  inferInstanceAs (Decidable (x - y = 1 ∨ x - y = -1))

/-- Multiplication by `2`, with the multiplication by `3` as its inverse. -/
def double : pentagon ≃g pentagonᶜ where
  toFun x := 2 * x
  invFun x := 3 * x
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- The five vertices of the second graph. -/
inductive Point | a | b | c | d | z
  deriving DecidableEq, Fintype

open Point

/-- The edges `ab, bc, cd, zb, zc`. -/
def edges : List (Point × Point) := [(a, b), (b, c), (c, d), (z, b), (z, c)]

/-- The graph with these edges. -/
def second : SimpleGraph Point where
  Adj x y := (x, y) ∈ edges ∨ (y, x) ∈ edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel second.Adj := fun x y =>
  inferInstanceAs (Decidable ((x, y) ∈ edges ∨ (y, x) ∈ edges))

/-- The map of the proof: `a ↦ b`, `b ↦ d`, `c ↦ a`, `d ↦ c`, and `z` stays. -/
def turn : second ≃g secondᶜ where
  toFun | a => b | b => d | c => a | d => c | z => z
  invFun | b => a | d => b | a => c | c => d | z => z
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- The claim `m2`. -/
theorem certificate :
    -- in the complement of the cycle the neighbours differ by `2` or `-2`
    (∀ x y, pentagon.Adj x y ↔ x - y = 1 ∨ x - y = -1) ∧
    (∀ x y, pentagonᶜ.Adj x y ↔ x - y = 2 ∨ x - y = -2) ∧
    -- multiplication by `2` is an isomorphism to it, with the values of the text
    (∃ e : pentagon ≃g pentagonᶜ, (∀ x, e x = 2 * x) ∧
      e 0 = 0 ∧ e 1 = 2 ∧ e 2 = 4 ∧ e 3 = 1 ∧ e 4 = 3) ∧
    -- this cycle is `C_5`
    Nonempty (pentagon ≃g cycleGraph 5) ∧
    -- the second graph is isomorphic to its complement, by the map of the proof
    (∃ e : second ≃g secondᶜ, e a = b ∧ e b = d ∧ e c = a ∧ e d = c ∧ e z = z) ∧
    -- `z, b, c` form a triangle in it, and `C_5` has none
    (second.Adj z b ∧ second.Adj b c ∧ second.Adj z c) ∧
    (¬ ∃ x y w, (cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj y w ∧ (cycleGraph 5).Adj x w) ∧
    -- so it is not isomorphic to `C_5`
    ¬ Nonempty (second ≃g cycleGraph 5) := by
  have triangle : second.Adj z b ∧ second.Adj b c ∧ second.Adj z c := by decide
  have none : ¬ ∃ x y w, (cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj y w ∧
      (cycleGraph 5).Adj x w := by decide
  refine ⟨fun _ _ => Iff.rfl, by decide, ⟨double, fun _ => rfl, by decide⟩, ⟨?_⟩,
    ⟨turn, rfl, rfl, rfl, rfl, rfl⟩, triangle, none, ?_⟩
  · exact ⟨Equiv.refl (Fin 5), fun {x y} => by revert x y; decide⟩
  · rintro ⟨e⟩
    exact none ⟨e z, e b, e c, e.map_adj_iff.mpr triangle.1, e.map_adj_iff.mpr triangle.2.1,
      e.map_adj_iff.mpr triangle.2.2⟩

end Arche.Developments.SameGraph.Claim2
