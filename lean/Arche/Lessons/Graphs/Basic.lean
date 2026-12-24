import Mathlib
open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Basic
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma swapNeighbors {R : Type*} [AddCommMonoid R] (f : V → V → R) :
    ∑ x, ∑ y ∈ G.neighborFinset x, f x y =
      ∑ y, ∑ x ∈ G.neighborFinset y, f x y := by
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    split <;> split <;> grind [SimpleGraph.adj_comm]

/-- The equal halves construction in comb.graphs.mantel. -/
theorem balanced (k : ℕ) :
    ∃ H : SimpleGraph (Bool × Fin k), (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj x z) ∧
      H.edgeSet.ncard = k ^ 2 := by
  let H : SimpleGraph (Bool × Fin k) :=
    { Adj := fun x y => x.1 ≠ y.1
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro x y z
    change x.1 ≠ y.1 → y.1 ≠ z.1 → ¬ x.1 ≠ z.1
    cases x.1 <;> cases y.1 <;> cases z.1 <;> decide
  classical
  have hd (x) : H.degree x = k := by
    have e : H.neighborFinset x = {(!x.1)} ×ˢ (univ : Finset (Fin k)) := by
      ext ⟨b,i⟩
      simp [H]
      cases x.1 <;> cases b <;> simp
    rw [← card_neighborFinset_eq_degree, e]
    simp
  have h := H.sum_degrees_eq_twice_card_edges
  simp [hd] at h
  rw [Set.ncard_eq_toFinset_card]
  have he : (Set.toFinite H.edgeSet).toFinset = H.edgeFinset := by ext; simp
  rw [he]
  nlinarith
end Arche.Lessons.Graphs.Basic
