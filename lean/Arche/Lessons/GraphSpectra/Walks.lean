import Mathlib

open Finset Matrix SimpleGraph
noncomputable section
namespace Arche.Lessons.GraphSpectra.Walks

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Unitary
lemma moments {A : Matrix V V ℝ} (h : A.IsHermitian) (k : ℕ) :
    trace (A ^ k) = ∑ i, (h.eigenvalues i)^k := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, conjStarAlgAut_apply, trace_mul_cycle]
  simp [diagonal_pow, trace_diagonal]

-- Reverse the walk so that cons adds its last edge.
lemma entries (k : ℕ) (x y : V) :
    (G.adjMatrix ℝ ^ k) x y = Fintype.card {p : G.Walk x y | p.length = k} := by
  let rev : {p : G.Walk x y | p.length = k} ≃ {p : G.Walk y x | p.length = k} :=
    { toFun := fun p => ⟨p.val.reverse, by simp only [Set.mem_ofPred_eq, Walk.length_reverse]; exact p.property⟩
      invFun := fun p => ⟨p.val.reverse, by simp only [Set.mem_ofPred_eq, Walk.length_reverse]; exact p.property⟩
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  rw [Fintype.card_congr rev, card_set_walk_length_eq]
  induction k generalizing y with
  | zero => obtain rfl | h := eq_or_ne x y <;> simp [finsetWalkLength, *,Ne.symm]
  | succ k ih =>
    simp only [pow_succ, finsetWalkLength, mul_adjMatrix_apply, ih]
    rw [Finset.card_biUnion]
    · norm_cast
      simp only [card_map, neighborFinset_def]
      apply Finset.sum_toFinset_eq_subtype
    · rintro ⟨u,hu⟩ _ ⟨v,hv⟩ _ ne
      apply Finset.disjoint_left.mpr
      intro p hp hq
      obtain ⟨a,_,rfl⟩ := mem_map.mp hp
      obtain ⟨b,_,e⟩ := mem_map.mp hq
      cases e
      exact ne rfl

section
variable [LinearOrder V]

def edge (i j : V) : ℝ := if i < j ∧ G.Adj i j then 1 else 0
def tri (i j k : V) : ℝ := if i < j ∧ j < k ∧ G.Adj i j ∧ G.Adj j k ∧ G.Adj k i then 1 else 0

omit [Fintype V] [DecidableEq V] in
lemma six (i j k : V) :
    G.adjMatrix ℝ i j * G.adjMatrix ℝ j k * G.adjMatrix ℝ k i =
    tri G i j k + tri G i k j + tri G j i k + tri G j k i + tri G k i j + tri G k j i := by
  simp only [tri,adjMatrix_apply,show G.Adj j i ↔ G.Adj i j from G.adj_comm _ _,
    show G.Adj k j ↔ G.Adj j k from G.adj_comm _ _,show G.Adj i k ↔ G.Adj k i from G.adj_comm _ _]
  by_cases a : G.Adj i j
  · by_cases b : G.Adj j k
    · by_cases c : G.Adj k i
      · have := a.ne
        have := b.ne
        have := c.ne
        simp [a,b,c]
        grind
      simp [c]
    simp [b]
  simp [a]

set_option maxHeartbeats 600000 in
/-- comb.spectra.walks.proof. Edges and triangles use increasing representatives. -/
theorem walks (k : ℕ) :
    (∀ x y, (G.adjMatrix ℝ ^ k) x y = Fintype.card {p : G.Walk x y | p.length = k}) ∧
    (let l := (G.isHermitian_adjMatrix ℝ).eigenvalues
     (∑ i, l i ^ k) = ∑ i, (Fintype.card {p : G.Walk i i | p.length = k} : ℝ) ∧
     (∑ i, l i) = 0 ∧ (∑ i, l i ^ 2) = 2 * ∑ i, ∑ j, edge G i j ∧
     (∑ i, l i ^ 3) = 6 * ∑ i, ∑ j, ∑ z, tri G i j z) := by
  refine ⟨entries G k, ?_⟩
  dsimp only
  have m := moments (G.isHermitian_adjMatrix ℝ)
  refine ⟨by simp only [← m,trace,diag_apply,entries], ?_, ?_, ?_⟩
  · simpa [trace,adjMatrix_apply] using (m 1).symm
  · have two (i j : V) : G.adjMatrix ℝ i j * G.adjMatrix ℝ j i = edge G i j + edge G j i := by
      by_cases a : G.Adj i j
      · rcases a.ne.lt_or_gt with h|h <;> simp [edge,adjMatrix_apply,a,a.symm,h,not_lt.mpr h.le]
      simp [edge,adjMatrix_apply,a,show ¬ G.Adj j i from mt Adj.symm a]
    rw [← m 2]
    simp only [pow_two,trace,diag_apply,Matrix.mul_apply,two,sum_add_distrib]
    rw [sum_comm (f := fun i j => edge G j i)]
    ring
  · rw [← m 3]
    simp only [show 3 = 2+1 from rfl,pow_succ,pow_zero,one_mul,trace,diag_apply,
      Matrix.mul_apply,sum_mul,six,sum_add_distrib]
    have swap (f : V → V → V → ℝ) :
        (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ k, ∑ j, f i j k :=
      sum_congr rfl fun _ _ => sum_comm
    have cycle (f : V → V → V → ℝ) :
        (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k :=
      (sum_comm (f := fun i j => ∑ k, f i j k)).trans (swap fun j i k => f i j k)
    linarith only [swap (tri G), cycle (tri G), cycle (fun i j k => tri G k i j),
      cycle (fun i j k => tri G i k j), cycle (fun i j k => tri G j i k)]
end

end Arche.Lessons.GraphSpectra.Walks
