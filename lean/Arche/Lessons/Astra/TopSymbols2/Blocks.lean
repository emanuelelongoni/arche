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

abbrev Binary := Arche.Lessons.Symbolic.Subshift.Seq (Fin 2)
def onceUp : Set Binary := avoid {[1, 0]}
def jump (t : ℤ) : Binary := fun i => if i < t then 0 else 1

private lemma mono_iff (x : Binary) : x ∈ onceUp ↔ Monotone x := by
  constructor
  · intro hx
    apply monotone_int_of_le_succ
    intro i
    by_contra ht
    apply hx [1,0] (by simp)
    refine ⟨i, ?_⟩
    change word x i (1+1) = _
    rw [word_succ, word_succ, word_zero, show x i = 1 by omega, show x (i+1) = 0 by omega]
  · rintro hx _ (rfl : _ = [1,0]) ⟨i, h⟩
    change word x i (1+1) = _ at h
    rw [word_succ, word_succ, word_zero] at h
    simp only [List.cons.injEq] at h
    have := hx (show i ≤ i+1 by omega)
    omega

private lemma cases_up (x : Binary) :
    x ∈ onceUp ↔ (∃ a : Fin 2, x = fun _ => a) ∨ ∃ t, x = jump t := by
  rw [mono_iff]
  constructor
  · intro h
    by_cases hz : ∃ i, x i = 0
    · by_cases ho : ∃ i, x i = 1
      · obtain ⟨z, hz⟩ := hz
        obtain ⟨t, ht, least⟩ := Int.exists_least_of_bdd (P := fun i => x i = 1)
          ⟨z, fun i hi => by by_contra! hlt; have := h hlt.le; omega⟩ ho
        right
        refine ⟨t, ?_⟩
        funext i
        dsimp [jump]
        split
        · have := least i
          omega
        · have := h (show t ≤ i by omega)
          omega
      · push Not at ho
        exact .inl ⟨0, by funext i; specialize ho i; omega⟩
    · push Not at hz
      exact .inl ⟨1, by funext i; specialize hz i; omega⟩
  · rintro (⟨a,rfl⟩ | ⟨t,rfl⟩)
    · exact monotone_const
    · intro i j hij
      dsimp [jump]
      split_ifs <;> omega

def zerosOnes (n : ℕ) (k : Fin (n+1)) : List (Fin 2) :=
  List.replicate k.val 0 ++ List.replicate (n-k.val) 1

private lemma words_up (n : ℕ) : Ln onceUp n = range (zerosOnes n) := by
  have splitAt (x : Binary) (i : ℤ) (k : Fin (n+1))
      (h0 : ∀ j : ℕ, j < k.val → x (i+j) = 0)
      (h1 : ∀ j : ℕ, j < n-k.val → x (i+k.val+j) = 1) :
      word x i n = zerosOnes n k := by
    have e := word_add x i k.val (n-k.val)
    rw [Nat.add_sub_of_le (by omega), flat _ _ _ _ h0, flat _ _ _ _ h1] at e
    exact e
  ext w
  rw [mem_Ln]
  constructor
  · rintro ⟨x, hx, i, rfl⟩
    rcases (cases_up x).mp hx with ⟨a,rfl⟩ | ⟨t,rfl⟩
    · fin_cases a
      · exact ⟨⟨n, by omega⟩, (splitAt _ _ _ (by intros; rfl) (by simp)).symm⟩
      · exact ⟨⟨0, by omega⟩, (splitAt _ _ _ (by simp) (by intros; rfl)).symm⟩
    · let k : Fin (n+1) := ⟨min n (t-i).toNat, by omega⟩
      refine ⟨k, (splitAt (jump t) i k ?_ ?_).symm⟩
      · intro j hj
        dsimp [k] at hj
        exact if_pos (by omega)
      · intro j hj
        dsimp [k] at hj
        dsimp [jump, k]
        rw [if_neg (by omega)]
  · rintro ⟨k, rfl⟩
    refine ⟨jump k.val, (cases_up _).mpr (.inr ⟨_,rfl⟩), 0, splitAt _ _ k ?_ ?_⟩
    · intro j hj
      exact if_pos (by omega)
    · intro j hj
      exact if_neg (by omega)

private lemma count_up (n : ℕ) : (Ln onceUp n).ncard = n+1 := by
  have inj : Function.Injective (zerosOnes n) := by
    intro k j h
    have e := congrArg (List.count (0 : Fin 2)) h
    norm_num [zerosOnes, List.count_replicate] at e
    exact Fin.ext e
  rw [words_up, ncard_range_of_injective inj, Nat.card_fin]

end Arche.Lessons.Astra.TopSymbols2.Blocks
