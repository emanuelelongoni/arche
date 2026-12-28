import Arche.Lessons.Graphs.Moore

namespace Arche.Lessons.Astra.ClaimsSpectral1.Friends

open SimpleGraph Finset Arche.Lessons.Graphs.Friendship Arche.Lessons.Graphs.Moore

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem friendship (hn : 3 ≤ Fintype.card V)
    (h : ∀ x y, x ≠ y → ∃! u, G.Adj x u ∧ G.Adj y u) :
    ∃ x, ∀ y, x ≠ y → G.Adj x y := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x,hx,_⟩ := byEigenvalues G h
  exact ⟨x,hx⟩

theorem strangers [Nonempty V] [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d)
    (reg : G.IsRegularOfDegree d)
    (adj : ∀ x y, G.Adj x y → ¬ ∃ u, G.Adj x u ∧ G.Adj y u)
    (nonadj : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃! u, G.Adj x u ∧ G.Adj y u) :
    Fintype.card V = d^2 + 1 ∧ (d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57) := by
  classical
  have free : ShortFree G := by
    refine ⟨fun x y u e hx hy => adj x y e ⟨u,hx,hy⟩, ?_⟩
    intro x y u v hxy hu hu' hv hv'
    have h : ¬ G.Adj x y := fun e => adj x y e ⟨u,hu,hu'⟩
    exact (nonadj x y hxy h).unique ⟨hu,hu'⟩ ⟨hv,hv'⟩
  obtain ⟨x⟩ := ‹Nonempty V›
  let f (y : V) := ((G.neighborFinset x).filter (G.Adj y)).card +
    (if G.Adj x y then 1 else 0)
  have total : ∑ y, f y = d^2 + d := by
    have a := rows G ℕ reg 2 x
    have b := rows G ℕ reg 1 x
    simp only [sq, entry, Nat.cast_id] at a
    simp only [pow_one, adjMatrix_apply, Nat.cast_id] at b
    unfold f
    rw [sum_add_distrib,a,b,sq]
  have diag : f x = d := by
    have e := G.adjMatrix_mul_self_apply_self (α := ℕ) x
    rw [entry,reg x] at e
    simpa [f] using e
  have off (y : V) (hy : y ∈ univ.erase x) : f y = 1 := by
    have hxy := (mem_erase.mp hy).1.symm
    by_cases h : G.Adj x y
    · have empty : (G.neighborFinset x).filter (G.Adj y) = ∅ := by
        ext u
        simp only [mem_filter,mem_neighborFinset,notMem_empty,iff_false]
        exact fun hu => adj x y h ⟨u,hu⟩
      simp [f,h,empty]
    · obtain ⟨u,hu,uniq⟩ := nonadj x y hxy h
      have single : (G.neighborFinset x).filter (G.Adj y) = {u} := by
        ext v
        simp only [mem_filter,mem_neighborFinset,mem_singleton]
        exact ⟨uniq v,fun e => e.symm ▸ hu⟩
      simp [f,h,single]
  rw [← add_sum_erase _ _ (mem_univ x), diag, sum_congr rfl off] at total
  simp at total
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hn : Fintype.card V = d^2 + 1 := by omega
  exact ⟨hn,(moore G hd reg free).2 hn⟩

end Arche.Lessons.Astra.ClaimsSpectral1.Friends
