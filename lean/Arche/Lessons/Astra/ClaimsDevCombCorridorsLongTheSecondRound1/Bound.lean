import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

set_option autoImplicit false

open Finset

namespace Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound1.Bound

variable {V : Type*} [Fintype V]

/-- The suffix after the specified first two vertices, in order. -/
def Room (G : SimpleGraph V) (u v : V) (n : ℕ) :=
  {p : Fin n → V // (u :: v :: List.ofFn p).Nodup ∧ (u :: v :: List.ofFn p).IsChain G.Adj}

noncomputable instance (G : SimpleGraph V) (u v : V) (n : ℕ) : Fintype (Room G u v n) := by
  unfold Room
  exact Fintype.ofFinite _

private def Forward (G : SimpleGraph V) (u v : V) :=
  {x : V // G.Adj v x ∧ x ≠ u}

private noncomputable instance (G : SimpleGraph V) (u v : V) : Fintype (Forward G u v) := by
  unfold Forward
  exact Fintype.ofFinite _

private theorem forward_card (G : SimpleGraph V) (cubic : ∀ a, Nat.card (G.neighborSet a) = 3)
    {u v : V} (edge : G.Adj u v) : Fintype.card (Forward G u v) = 2 := by
  classical
  let allowed := (G.neighborFinset v).erase u
  have membership (x : V) : (G.Adj v x ∧ x ≠ u) ↔ x ∈ allowed := by
    simp [allowed, and_comm]
  let equiv : Forward G u v ≃ ↥allowed := Equiv.subtypeEquivRight membership
  have count := Fintype.card_congr equiv
  rw [count, Fintype.card_coe, Finset.card_erase_of_mem (by simpa using edge.symm)]
  rw [G.card_neighborFinset_eq_degree, ← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    cubic v]

private def split {G : SimpleGraph V} {u v : V} {n : ℕ} (p : Room G u v (n + 1)) :
    Σ w : Forward G u v, Room G v w.1 n := by
  have distinct := p.2.1
  have chain := p.2.2
  rw [List.ofFn_succ] at distinct chain
  have different : p.1 0 ≠ u := by
    intro eq
    exact (List.nodup_cons.mp distinct).1 (by simp [eq])
  have following := (List.isChain_cons_cons.mp chain).2
  exact ⟨⟨p.1 0, (List.isChain_cons_cons.mp following).1, different⟩,
    ⟨fun i => p.1 i.succ, (List.nodup_cons.mp distinct).2, following⟩⟩

omit [Fintype V] in
private theorem split_injective (G : SimpleGraph V) (u v : V) (n : ℕ) :
    Function.Injective (split (G := G) (u := u) (v := v) (n := n)) := by
  intro p q eq
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg (fun r : Σ w : Forward G u v, Room G v w.1 n => r.1.1) eq
  · exact congrArg (fun r : Σ w : Forward G u v, Room G v w.1 n => r.2.1 j) eq

private theorem room_bound (G : SimpleGraph V) (cubic : ∀ a, Nat.card (G.neighborSet a) = 3)
    (n : ℕ) (u v : V) (edge : G.Adj u v) :
    Fintype.card (Room G u v n) ≤ 2 ^ n := by
  induction n generalizing u v with
  | zero =>
    have bound := Fintype.card_le_of_injective
      (fun p : Room G u v 0 => p.1) Subtype.val_injective
    simpa using bound
  | succ n ih =>
    calc
      Fintype.card (Room G u v (n + 1)) ≤ Fintype.card (Σ w : Forward G u v, Room G v w.1 n) :=
        Fintype.card_le_of_injective split (split_injective G u v n)
      _ = ∑ w : Forward G u v, Fintype.card (Room G v w.1 n) := Fintype.card_sigma
      _ ≤ ∑ _w : Forward G u v, (2 ^ n : ℕ) := Finset.sum_le_sum fun w _ =>
        ih v w.1 w.2.1
      _ = 2 ^ (n + 1) := by rw [sum_const, Finset.card_univ, forward_card G cubic edge,
        nsmul_eq_mul, pow_succ']; simp

/-- At the full length, distinctness uses all vertices. The ordered edge is fixed. -/
theorem certificate (G : SimpleGraph V) (cubic : ∀ a, Nat.card (G.neighborSet a) = 3)
    (enough : 4 ≤ Fintype.card V) {u v : V} (edge : G.Adj u v) :
    Fintype.card (Room G u v (Fintype.card V - 2)) ≤ 2 ^ (Fintype.card V - 2) ∧
    ∀ p : Room G u v (Fintype.card V - 2), ∀ x : V, x ∈ u :: v :: List.ofFn p.1 := by
  classical
  refine ⟨room_bound G cubic _ u v edge, fun p x => ?_⟩
  let path := u :: v :: List.ofFn p.1
  have count : path.toFinset.card = Fintype.card V := by
    rw [List.toFinset_card_of_nodup p.2.1]
    simp only [List.length_cons, List.length_ofFn]
    omega
  have full : path.toFinset = univ := Finset.eq_univ_of_card path.toFinset count
  exact List.mem_toFinset.mp (full.symm ▸ Finset.mem_univ x)

end Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound1.Bound
