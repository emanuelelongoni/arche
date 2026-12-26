import Arche.Lessons.Symbolic.Sofic

namespace Arche.Lessons.Astra.TopSymbols2.Blocks

open Set Filter Topology
open Arche.Lessons.Symbolic.Subshift Arche.Lessons.Symbolic.Language
open Arche.Lessons.Symbolic.Sofic

private lemma flat {A : Type} (x : Seq A) (i : ℤ) (n : ℕ) (a : A)
    (h : ∀ j : ℕ, j < n → x (i+j) = a) :
    word x i n = List.replicate n a := by
  apply List.ext_getElem
  · simp
  intro j hj _
  rw [length_word] at hj
  simpa using h j hj

def leftBlock (m : ℕ) : List (Fin 3) := 0 :: List.replicate m 1
def rightBlock (k : ℕ) : List (Fin 3) := List.replicate k 2 ++ [0]
def forbidden : Set (List (Fin 3)) :=
  {w | ∃ m k : ℕ, m ≠ k ∧ w = leftBlock m ++ rightBlock k}

/-- Pad one balanced pair of runs by ones. Only two positions contain zeros. -/
private lemma balanced (n : ℕ) : leftBlock n ++ rightBlock n ∈ L (avoid forbidden) := by
  let x : Seq (Fin 3) := fun i =>
    if i = 0 ∨ i = 2 * (n : ℤ) + 1 then 0 else if i ≤ n then 1 else 2
  have good : word x 0 (n + (n + 1) + 1) = leftBlock n ++ rightBlock n := by
    rw [word_succ, word_add, word_add]
    have a : word x (0+1) n = List.replicate n 1 :=
      flat _ _ _ _ fun j hj => by simp [x, show (1 : ℤ) + j ≤ n by omega,
        show (1 : ℤ) + j ≠ 0 by omega, show (1 : ℤ) + j ≠ 2*n+1 by omega]
    have b : word x (0+1+n) n = List.replicate n 2 := by
      apply flat
      intro j hj
      dsimp [x]
      split_ifs <;> first | rfl | omega
    rw [a, b, word_succ]
    have last : (0 : ℤ)+1+n+n = 2*(n : ℤ)+1 := by omega
    rw [last, word_zero]
    simp [leftBlock, rightBlock, x]
  refine ⟨x, ?_, 0, ?_⟩
  · rintro w ⟨m, k, hmk, rfl⟩ ⟨i, he⟩
    rw [show (leftBlock m ++ rightBlock k).length = m + (k + 1) + 1 by
      simp [leftBlock, rightBlock]] at he
    have ends := he
    rw [word_succ, word_add, word_add, word_succ] at ends
    simp only [word_zero, leftBlock, rightBlock, List.cons_append, List.cons.injEq,
      ← List.append_assoc] at ends
    have start : x i = 0 := ends.1
    have stop : x (i+1+m+k) = 0 := by
      have e := congrArg List.getLast? ends.2
      simpa using e
    dsimp [x] at start stop
    have ht (i : ℤ) (h : x i = 0) : i = 0 ∨ i = 2 * (n : ℤ) + 1 := by
      dsimp [x] at h
      split_ifs at h <;> first | assumption | contradiction
    have s := ht i start
    have t := ht _ stop
    have hh : i = 0 := by omega
    rw [hh, show m + (k + 1) + 1 = n + (n + 1) + 1 by omega, good] at he
    have c := congrArg (List.count (1 : Fin 3)) he
    norm_num [leftBlock, rightBlock, List.count_replicate] at c
    omega
  · rw [show (leftBlock n ++ rightBlock n).length = n + (n + 1) + 1 by
      simp [leftBlock, rightBlock]]
    exact good

theorem equal_blocks : IsSubshift (avoid forbidden) ∧ ¬ IsFactorOfFiniteType (avoid forbidden) := by
  have hs := avoid_isSubshift forbidden
  refine ⟨hs, fun hf => ?_⟩
  have fin := futures_of_labelled (labelled_of_factor hs hf)
  let f := fun n => futures (avoid forbidden) (leftBlock n)
  have incl : range f ⊆ futures (avoid forbidden) '' L (avoid forbidden) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨leftBlock n, L_of_append (u := []) (w := rightBlock n) (balanced n), rfl⟩
  have inj : Function.Injective f := by
    intro m k h
    by_contra ne
    have hm : rightBlock k ∈ f m := h.symm ▸ (show rightBlock k ∈ f k from balanced k)
    obtain ⟨x, hx, occ⟩ := hm
    exact hx _ ⟨m,k,ne,rfl⟩ occ
  exact (Set.infinite_range_of_injective inj) (fin.subset incl)

end Arche.Lessons.Astra.TopSymbols2.Blocks
