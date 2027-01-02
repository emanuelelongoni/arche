import Arche.Lessons.Next.N8Choice.Principles
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-! `set.choice.list-inside`: countable choice gives a list inside every infinite set. -/

namespace Arche.Lessons.Next.N8Choice.ListInside

open Principles

universe u

/-- Step 1. For every `n` there is a list of `n` different elements of an infinite set. -/
lemma exists_list (X : Type u) [Infinite X] (n : ℕ) : ∃ l : List X, l.length = n ∧ l.Nodup := by
  induction n with
  | zero => exact ⟨[], rfl, List.nodup_nil⟩
  | succ n ih =>
    obtain ⟨l, hl, hd⟩ := ih
    have : ∃ x, x ∉ l := by
      by_contra h
      push Not at h
      exact Set.infinite_univ (α := X) ((List.finite_toSet l).subset fun x _ => h x)
    obtain ⟨x, hx⟩ := this
    exact ⟨x :: l, by simp [hl], List.nodup_cons.2 ⟨hx, hd⟩⟩

/-- Step 2. The first `n` of the lists `s 0, s 1, …`, written one behind the other. -/
def joined {X : Type u} (s : ℕ → List X) : ℕ → List X
  | 0 => []
  | n + 1 => joined s n ++ s n

lemma joined_prefix {X : Type u} (s : ℕ → List X) {m n : ℕ} (h : m ≤ n) :
    joined s m <+: joined s n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (List.prefix_append _ _)

lemma le_length {X : Type u} {s : ℕ → List X} (hs : ∀ n, (s n).length = n + 1) (n : ℕ) :
    n ≤ (joined s n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [joined, List.length_append, hs]
    omega

/-- Step 2. The endless sequence `s 0, s 1, s 2, …`, one list behind the other. -/
def behind {X : Type u} (s : ℕ → List X) (hs : ∀ n, (s n).length = n + 1) (i : ℕ) : X :=
  (joined s (i + 1))[i]'(le_length hs (i + 1))

/-- Step 2. The joined lists are beginnings of this sequence. -/
lemma behind_eq {X : Type u} {s : ℕ → List X} (hs : ∀ n, (s n).length = n + 1) {n i : ℕ}
    (hi : i < (joined s n).length) : (joined s n)[i] = behind s hs i := by
  rcases le_total n (i + 1) with h | h
  · exact (joined_prefix s h).getElem hi
  · exact ((joined_prefix s h).getElem (le_length hs (i + 1))).symm

/-- Step 2. Every entry of every list `s n` is a term of the sequence. -/
lemma mem_range {X : Type u} {s : ℕ → List X} (hs : ∀ n, (s n).length = n + 1) {n : ℕ} {x : X}
    (hx : x ∈ s n) : x ∈ Set.range (behind s hs) := by
  have : x ∈ joined s (n + 1) := List.mem_append_right _ hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem this
  exact ⟨i, (behind_eq hs hi).symm⟩

/-- Step 2. By countable choice there is a sequence with at least `n` different terms for
every `n`. -/
lemma exists_sequence (cc : CountableChoice.{u}) (X : Type u) [Infinite X] :
    ∃ v : ℕ → X, ∀ n, ∃ l : List X, l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ Set.range v := by
  obtain ⟨s⟩ := cc (fun n => {l : List X // l.length = n + 1 ∧ l.Nodup})
    (fun n => (exists_list X (n + 1)).elim fun l hl => ⟨⟨l, hl⟩⟩)
  have hs : ∀ n, (s n).1.length = n + 1 := fun n => (s n).2.1
  refine ⟨behind (fun n => (s n).1) hs, fun n => ?_⟩
  cases n with
  | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
  | succ n => exact ⟨(s n).1, (s n).2.1, (s n).2.2, fun x hx => mem_range hs hx⟩

/-- Step 3. The places at which a term occurs for the first time. -/
def First {X : Type u} (v : ℕ → X) (i : ℕ) : Prop := ∀ j < i, v j ≠ v i

/-- Step 3. Every term occurs for a first time. -/
lemma exists_first {X : Type u} (v : ℕ → X) (i : ℕ) : ∃ k, First v k ∧ v k = v i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : First v i
    · exact ⟨i, h, rfl⟩
    · unfold First at h
      push Not at h
      obtain ⟨j, hj, e⟩ := h
      obtain ⟨k, hk, e'⟩ := ih j hj
      exact ⟨k, hk, e'.trans e⟩

/-- Step 3. If finitely many terms remained, the sequence would have finitely many different
terms. -/
lemma infinite_first {X : Type u} {v : ℕ → X}
    (hv : ∀ n, ∃ l : List X, l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ Set.range v) :
    {i | First v i}.Infinite := by
  classical
  intro hf
  let F : Finset X := hf.toFinset.image v
  obtain ⟨l, hl, hd, hr⟩ := hv (F.card + 1)
  have hsub : l.toFinset ⊆ F := by
    intro x hx
    obtain ⟨i, rfl⟩ := hr x (List.mem_toFinset.1 hx)
    obtain ⟨k, hk, e⟩ := exists_first v i
    exact Finset.mem_image.2 ⟨k, hf.mem_toFinset.2 hk, e⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hd, hl] at this
  omega

/-- Step 3. Different first places have different terms. -/
lemma first_injective {X : Type u} {v : ℕ → X} {i j : ℕ} (hi : First v i) (hj : First v j)
    (h : v i = v j) : i = j := by
  rcases lt_trichotomy i j with hl | hl | hl
  · exact (hj i hl h).elim
  · exact hl
  · exact (hi j hl h.symm).elim

/-- `set.choice.list-inside.proof`. Countable choice gives an injective map from the natural
numbers to every infinite set. The map lists the terms that remain when repetitions are struck
out. -/
theorem list_inside (cc : CountableChoice.{u}) (X : Type u) (hX : Infinite X) :
    ∃ f : ℕ → X, Function.Injective f := by
  obtain ⟨v, hv⟩ := exists_sequence cc X
  have hi : (Set.ofPred (First v)).Infinite := infinite_first hv
  refine ⟨fun k => v (Nat.nth (First v) k), fun k l h => ?_⟩
  exact Nat.nth_injective hi
    (first_injective (Nat.nth_mem_of_infinite hi k) (Nat.nth_mem_of_infinite hi l) h)

end Arche.Lessons.Next.N8Choice.ListInside
