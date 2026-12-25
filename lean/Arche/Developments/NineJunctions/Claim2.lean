import Arche.Lessons.First.W2Sequences.Graph

set_option autoImplicit false

namespace Arche.Developments.NineJunctions.Claim2

/-!
Certificate for the claim `m2` of `dev.mod.sequences.graph.nine-junctions`, stated in "Pieces and
loops" and proved in the section "Count".

A network is a pair of maps `s t : E → V`: the wire `e` begins at `s e` and ends at `t e`. Several
wires between the same junctions, and wires with `s e = t e`, are allowed. `Comp s t` is the set of
pieces, `H0 s t k` the cokernel of `d s t k` and `cls s t k v` the class of the junction `v` in it.
-/

open Finsupp Arche.Lessons.First.W2Sequences.Graph

/-- The claim `m2`, for every finite network and every field. -/
theorem certificate (k V E : Type*) [Field k] [Fintype V] [Fintype E] (s t : E → V) :
    -- `d` sends each wire to its end minus its beginning
    (∀ e, d s t k (single e 1) = single (t e) 1 - single (s e) 1) ∧
    -- two junctions are in the same piece exactly if one can go from one to the other
    (∀ v w, Quotient.mk (comp s t) v = Quotient.mk (comp s t) w ↔ ∃ l, IsWalk s t v l w) ∧
    -- then their classes are equal, and only then
    (∀ v w, cls s t k v = cls s t k w ↔ ∃ l, IsWalk s t v l w) ∧
    -- the map from the classes to the space with one basis element for each piece
    (∀ v, toComp s t k (cls s t k v) = single (Quotient.mk (comp s t) v) 1) ∧
    -- the classes of one junction `σ q` from each piece `q` are a basis of the cokernel
    (∀ σ : Comp s t → V, (∀ q, Quotient.mk (comp s t) (σ q) = q) →
      ∃ b : Module.Basis (Comp s t) k (H0 s t k), ∀ q, b q = cls s t k (σ q)) ∧
    -- `dim H₀ = c`
    Module.finrank k (H0 s t k) = Nat.card (Comp s t) ∧
    -- `dim ker d = E - V + c`
    (Module.finrank k (LinearMap.ker (d s t k)) : ℤ) =
      Fintype.card E - Fintype.card V + Nat.card (Comp s t) ∧
    -- `ker d = 0` exactly if there is no loop: no closed walk with at least one wire that uses no
    -- wire twice
    (LinearMap.ker (d s t k) = ⊥ ↔
      ¬ ∃ l : List (E × Bool), l ≠ [] ∧ (∃ v, IsWalk s t v l v) ∧ (l.map Prod.fst).Nodup) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := graph s t k
  refine ⟨fun e => by simp, fun v w => same_component, fun v w => ⟨fun h => ?_, h1 v w⟩,
    toComp_cls k, h2, h3, h4, h5⟩
  have := congrArg (toComp s t k) h
  rw [toComp_cls, toComp_cls] at this
  exact same_component.1 ((Finsupp.single_left_inj one_ne_zero).1 this)

end Arche.Developments.NineJunctions.Claim2
