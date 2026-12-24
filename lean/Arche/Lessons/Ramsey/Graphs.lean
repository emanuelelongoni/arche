import Mathlib

namespace Arche.Lessons.Ramsey.Graphs
open Finset

variable {V : Type} [DecidableEq V] (c : V → V → Bool)

def Has (S : Finset V) (b : Bool) (k : ℕ) :=
  ∃ T ⊆ S, T.card = k ∧ (T : Set V).Pairwise (fun i j => c i j = b)

private lemma extend (sym : ∀ i j, c i j = c j i)
    {S A : Finset V} {x : V} {b : Bool} {k : ℕ} (hx : x ∈ S)
    (sub : A ⊆ S.erase x) (col : ∀ i ∈ A, c x i = b) (h : Has c A b k) :
    Has c S b (k+1) := by
  obtain ⟨T, ht, size, mono⟩ := h
  have out : x ∉ T := fun e => notMem_erase _ _ (sub (ht e))
  refine ⟨insert x T, insert_subset hx (ht.trans (sub.trans (erase_subset _ _))),
    by rw [card_insert_of_notMem out, size], ?_⟩
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl|hiT <;> rcases mem_insert.mp hj with rfl|hj
  · exact (ne rfl).elim
  · exact col _ (ht hj)
  · rw [sym]; exact col _ (ht hiT)
  · exact mono hiT hj ne

/-- comb.ramsey.graphs.proof. Parameters are the two target sizes minus one. -/
theorem graphs (sym : ∀ i j, c i j = c j i) (s t : ℕ) (S : Finset V)
    (bound : (s+t).choose s ≤ S.card) :
    Has c S true (s+1) ∨ Has c S false (t+1) := by
  have pos := Nat.choose_pos (show s ≤ s+t by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (pos.trans_le bound)
  match s,t with
  | 0,_ => exact .inl ⟨{x}, singleton_subset_iff.mpr hx, by simp, by simp⟩
  | _,0 => exact .inr ⟨{x}, singleton_subset_iff.mpr hx, by simp, by simp⟩
  | s+1,t+1 =>
    let U := S.erase x
    let R := U.filter (fun i => c x i = true)
    let B := U.filter (fun i => ¬ c x i = true)
    have split : R.card + B.card = S.card - 1 :=
      (card_filter_add_card_filter_not _).trans (card_erase_of_mem hx)
    change (s+1+t).succ.choose s.succ ≤ S.card at bound
    rw [Nat.choose_succ_succ] at bound
    have rsub := filter_subset (fun i => c x i = true) U
    have bsub := filter_subset (fun i => ¬ c x i = true) U
    by_cases hr : (s+(t+1)).choose s ≤ R.card
    · rcases graphs sym s (t+1) R hr with h|⟨T,hT,m⟩
      · exact .inl (extend c sym hx rsub (fun _ e => (mem_filter.mp e).2) h)
      · exact .inr ⟨T,hT.trans (rsub.trans (erase_subset _ _)),m⟩
    · have hb : (s+1+t).choose (s+1) ≤ B.card := by
        rw [show s+(t+1) = s+1+t by omega] at hr
        change (s+1+t).choose s.succ ≤ B.card
        omega
      rcases graphs sym (s+1) t B hb with ⟨T,hT,m⟩|h
      · exact .inl ⟨T,hT.trans (bsub.trans (erase_subset _ _)),m⟩
      · exact .inr (extend c sym hx bsub (fun _ e => by simpa using (mem_filter.mp e).2) h)
termination_by s+t

end Arche.Lessons.Ramsey.Graphs
