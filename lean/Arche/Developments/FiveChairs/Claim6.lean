import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.GroupTheory.Perm.SwapFactors

set_option autoImplicit false

namespace Arche.Developments.FiveChairs.Claim6

/-!
Certificate for the claim `m6` of `dev.grp.permutations.transposition-graph.five-chairs`, stated in
the problem "In any order".

The points are the elements of any finite set `V`, and the exchanges are the members of a list `L`,
in the order of the factors.
-/

open Equiv

/-- The drawing: a line joins `x` and `y` when the exchange of these two points is in the list. -/
def drawing {V : Type*} [DecidableEq V] (L : List (Perm V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ swap x y ∈ L
  symm := ⟨fun x y h => ⟨h.1.symm, swap_comm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- If the drawing is connected, the exchanges lead from every point to every other. -/
theorem isPretransitive {V : Type*} [DecidableEq V] {L : List (Perm V)}
    (h : (drawing L).Connected) :
    MulAction.IsPretransitive (Subgroup.closure {g | g ∈ L}) V := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨w⟩ := h.preconnected x y
  induction w with
  | nil => exact ⟨1, one_smul _ _⟩
  | @cons a b c hab _ ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g * ⟨swap a b, Subgroup.subset_closure hab.2⟩, ?_⟩
    rw [mul_smul, ← hg]
    congr 1
    exact swap_apply_left a b

/-- The claim `m6`: `n ≥ 2` points, a list of `n - 1` exchanges, and a connected drawing. Then the
product, in the order of the list, is one cycle, and it moves every point. -/
theorem certificate (V : Type*) [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V)
    (L : List (Perm V)) (hL : ∀ t ∈ L, t.IsSwap) (hlen : L.length = Fintype.card V - 1)
    (hconn : (drawing L).Connected) :
    L.prod.IsCycle ∧ (∀ x, L.prod x ≠ x) ∧ ∀ x y, ∃ k : ℕ, (L.prod ^ k) x = y := by
  have h1 := TauCeti.card_add_orbitCount_le_length_add_two hL (isPretransitive hconn)
  rw [Nat.card_eq_fintype_card] at h1
  have h2 : ∀ x y, L.prod.SameCycle x y := TauCeti.orbitCount_le_one_iff.1 (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 hV
  have h3 : ∀ x, L.prod x ≠ x := by
    intro x hx
    obtain ⟨y, hy⟩ := exists_ne x
    exact hy ((h2 x y).eq_of_left hx).symm
  obtain ⟨x⟩ := hconn.nonempty
  exact ⟨⟨x, h3 x, fun y _ => h2 x y⟩, h3, fun x y => (h2 x y).exists_nat_pow_eq⟩

end Arche.Developments.FiveChairs.Claim6
