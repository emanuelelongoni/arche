import Arche.Lessons.First.W2Sequences.Networks

set_option autoImplicit false

namespace Arche.Developments.NineJunctions.Claim3

/-!
Certificate for the claim `m3` of `dev.mod.sequences.graph.nine-junctions`, stated in the section
"Count".

The junction `(i, j)` lies in row `i` and column `j`. The wires `0, …, 5` go to the right, row after
row, and the wires `6, …, 11` go down, row after row. `small i` is the walk round the pane `i`, all
four in the same sense: right, down, left, up. A step `(e, true)` passes the wire `e` in its
direction and `(e, false)` against it. `walkSum k l` is the current `1` along the walk `l`.
-/

open Finsupp Arche.Lessons.First.W2Sequences.Graph Arche.Lessons.First.W2Sequences.Networks

/-- The walk round the whole window, in the same sense as the walks round the panes. -/
abbrev border : List (Fin 12 × Bool) :=
  [(0, true), (1, true), (8, true), (11, true), (5, false), (4, false), (9, false), (6, false)]

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- Each wire is in the border, or two whirls flow against each other in it. -/
theorem inside : ∀ e, e ∈ border.map Prod.fst ∨ ∃ i j, i ≠ j ∧ (e, true) ∈ small i ∧
    (e, false) ∈ small j ∧ ∀ l, e ∈ (small l).map Prod.fst → l = i ∨ l = j := by
  decide

/-- The claim `m3`, over any field. -/
theorem certificate (k : Type*) [Field k] :
    -- the network: nine junctions, and one wire for each step to the next column or the next row
    (Fintype.card (Fin 3 × Fin 3) = 9 ∧
      (∀ v w, (∃ e, gs e = v ∧ gt e = w) ↔
        (w.1 = v.1 ∧ w.2.val = v.2.val + 1) ∨ (w.2 = v.2 ∧ w.1.val = v.1.val + 1)) ∧
      Function.Injective fun e => (gs e, gt e)) ∧
    -- it is in one piece, and the kernel of `d` has the dimension `4`
    Nat.card (Comp gs gt) = 1 ∧
    Module.finrank k (LinearMap.ker (d gs gt k)) = 4 ∧
    -- the walks round the panes and round the border are loops
    ((∀ i, IsLoop gs gt (small i)) ∧ IsLoop gs gt border) ∧
    -- each pane has a wire of the border that belongs to no other pane
    (∀ i, ∃ e ∈ (small i).map Prod.fst, e ∈ border.map Prod.fst ∧
      ∀ j, j ≠ i → e ∉ (small j).map Prod.fst) ∧
    -- the four currents round the panes form a basis of the kernel
    (∃ b : Module.Basis (Fin 4) k (LinearMap.ker (d gs gt k)),
      ∀ i, (b i : Fin 12 →₀ k) = walkSum k (small i)) ∧
    -- each wire is in the border, or it is passed by one whirl in its direction, by another one
    -- against it, and by no third
    (∀ e, e ∈ border.map Prod.fst ∨ ∃ i j, i ≠ j ∧ (e, true) ∈ small i ∧ (e, false) ∈ small j ∧
      ∀ l, e ∈ (small l).map Prod.fst → l = i ∨ l = j) ∧
    -- the sum of the four currents is the current round the border
    ∑ i, walkSum k (small i) = walkSum k border := by
  refine ⟨⟨by simp, grid_edges⟩, grid_comp, grid_dim k, ⟨small_loop, by simp,
    ⟨(0, 0), by simp [IsWalk, src, tgt]⟩, by decide⟩, by decide, grid_basis k, inside, ?_⟩
  rw [Fin.sum_univ_four]
  ext e
  fin_cases e <;> simp [walkSum]

end Arche.Developments.NineJunctions.Claim3
