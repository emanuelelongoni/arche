import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Replicate
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic

namespace Arche.Lessons.Termination.Rewriting

universe u

variable {X : Type u} {lt : X → X → Prop}

/-- One step of (a): one occurrence of `x` is taken out, and a finite multiset `S` of elements
below `x` is added. -/
def Step (lt : X → X → Prop) (M N : Multiset X) : Prop :=
  ∃ (K : Multiset X) (x : X) (S : Multiset X), M = x ::ₘ K ∧ N = K + S ∧ ∀ y ∈ S, lt y x

/-- No infinite sequence of steps starts at `M`. -/
def Good (lt : X → X → Prop) (M : Multiset X) : Prop :=
  ¬ ∃ s : ℕ → Multiset X, s 0 = M ∧ ∀ i, Step lt (s i) (s (i + 1))

/-- `M` is good if every step from it leads to a good multiset. -/
lemma good_of_steps {M : Multiset X} (h : ∀ N, Step lt M N → Good lt N) : Good lt M := by
  rintro ⟨s, rfl, hs⟩
  exact h (s 1) (hs 0) ⟨fun i => s (i + 1), rfl, fun i => hs (i + 1)⟩

lemma Good.step {M N : Multiset X} (h : Good lt M) (hMN : Step lt M N) : Good lt N := by
  rintro ⟨s, rfl, hs⟩
  exact h ⟨fun i => Nat.casesOn i M s, rfl, fun i => by cases i; exacts [hMN, hs _]⟩

/-- Induction along the steps from a good multiset. -/
lemma Good.induction {P : Multiset X → Prop} {M : Multiset X} (hM : Good lt M)
    (h : ∀ M, Good lt M → (∀ N, Step lt M N → P N) → P M) : P M := by
  by_contra hP
  have next (M : {M // Good lt M ∧ ¬ P M}) : ∃ N : {N // Good lt N ∧ ¬ P N},
      Step lt M.val N.val := by
    by_contra! none
    refine M.property.2 (h M.val M.property.1 fun N hN => ?_)
    by_contra hPN
    exact none ⟨N, M.property.1.step hN, hPN⟩ hN
  choose f hf using next
  exact hM ⟨fun i => (f^[i] ⟨M, hM, hP⟩).val, rfl, fun i => by
    simp only [Function.iterate_succ_apply']; exact hf _⟩

/-- Step 1. Adding one element to a good multiset gives a good multiset. -/
lemma Good.cons (wf : WellFounded lt) (x : X) : ∀ M, Good lt M → Good lt (x ::ₘ M) := by
  induction x using wf.induction with
  | _ x smaller =>
    intro M hM
    refine hM.induction (P := fun M => Good lt (x ::ₘ M)) fun M hM steps => ?_
    refine good_of_steps ?_
    rintro _ ⟨K, z, S, hK, rfl, hS⟩
    rcases Multiset.cons_eq_cons.mp hK with ⟨rfl, rfl⟩ | ⟨-, L, rfl, rfl⟩
    · -- The element `x` is taken out. The new elements are added one at a time.
      clear hK
      induction S using Multiset.induction with
      | empty => simpa using hM
      | cons y S ih =>
        rw [Multiset.add_cons]
        exact smaller y (hS y (Multiset.mem_cons_self y S)) _
          (ih fun z hz => hS z (Multiset.mem_cons_of_mem hz))
    · -- An element of `M` is taken out.
      rw [Multiset.cons_add]
      exact steps _ ⟨L, z, S, rfl, rfl, hS⟩

/-- Step 2. Every finite multiset is good. -/
lemma good (wf : WellFounded lt) (M : Multiset X) : Good lt M := by
  induction M using Multiset.induction with
  | empty =>
    refine good_of_steps ?_
    rintro _ ⟨K, x, S, h, -⟩
    exact (Multiset.cons_ne_zero h.symm).elim
  | cons x M ih => exact ih.cons wf x

/-- Part (a). -/
theorem multisets (h : ¬ ∃ x : ℕ → X, ∀ i, lt (x (i + 1)) (x i)) :
    ¬ ∃ M : ℕ → Multiset X, ∀ i, Step lt (M i) (M (i + 1)) := by
  have wf : WellFounded lt := wellFounded_iff_isEmpty_descending_chain.mpr
    ⟨fun x => h ⟨x.val, x.property⟩⟩
  rintro ⟨M, hM⟩
  exact good wf (M 0) ⟨M, rfl, hM⟩

/-! ### Step 3. The words -/

inductive Letter
  | a
  | b
  deriving DecidableEq

open Letter

/-- One step of (b): some `b a` is replaced by `aʳ b`. -/
def Rewrite (w w' : List Letter) : Prop :=
  ∃ (u v : List Letter) (r : ℕ), w = u ++ b :: a :: v ∧ w' = u ++ List.replicate r a ++ b :: v

/-- For each letter `a` the number of letters `b` to the left of it, if `s` letters `b` stand
before the word. -/
def countsFrom : ℕ → List Letter → Multiset ℕ
  | _, [] => 0
  | s, a :: w => s ::ₘ countsFrom s w
  | s, b :: w => countsFrom (s + 1) w

/-- The multiset `M(w)`. -/
def counts (w : List Letter) : Multiset ℕ := countsFrom 0 w

lemma countsFrom_append (s : ℕ) (u v : List Letter) :
    countsFrom s (u ++ v) = countsFrom s u + countsFrom (s + u.count b) v := by
  induction u generalizing s with
  | nil => simp [countsFrom]
  | cons x u ih =>
    cases x
    · simp [countsFrom, ih]
    · simp [countsFrom, ih, add_assoc, add_comm 1]

lemma countsFrom_replicate (s r : ℕ) :
    countsFrom s (List.replicate r a) = Multiset.replicate r s := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ, countsFrom, ih, Multiset.replicate_succ]

/-- The element `s + 1` of the letter `a` is taken out, and `r` elements `s` are added. -/
lemma counts_step {w w' : List Letter} (h : Rewrite w w') :
    Step (· < ·) (counts w) (counts w') := by
  obtain ⟨u, v, r, rfl, rfl⟩ := h
  refine ⟨countsFrom 0 u + countsFrom (u.count b + 1) v, u.count b + 1,
    Multiset.replicate r (u.count b), ?_, ?_, ?_⟩
  · simp [counts, countsFrom_append, countsFrom]
  · simp [counts, countsFrom_append, countsFrom, countsFrom_replicate, List.count_replicate,
      add_assoc]
    exact add_comm _ _
  · intro y hy
    rw [Multiset.eq_of_mem_replicate hy]
    exact Nat.lt_succ_self _

lemma words_end : ¬ ∃ w : ℕ → List Letter, ∀ i, Rewrite (w i) (w (i + 1)) := by
  rintro ⟨w, hw⟩
  refine multisets (lt := fun x y : ℕ => x < y) ?_
    ⟨fun i => counts (w i), fun i => counts_step (hw i)⟩
  rintro ⟨x, hx⟩
  have drop (n : ℕ) : x n + n ≤ x 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => have := hx n; omega
  have := drop (x 0 + 1)
  omega

/-- A word without a `b` directly before an `a` has all its letters `a` first. -/
lemma final_form (w : List Letter) (h : ¬ ∃ w', Rewrite w w') :
    ∃ m n, w = List.replicate m a ++ List.replicate n b := by
  replace h : ¬ ∃ u v, w = u ++ b :: a :: v := fun ⟨u, v, e⟩ => h ⟨_, u, v, 0, e, rfl⟩
  induction w with
  | nil => exact ⟨0, 0, rfl⟩
  | cons x w ih =>
    obtain ⟨m, n, rfl⟩ := ih fun ⟨u, v, e⟩ => h ⟨x :: u, v, by rw [e]; rfl⟩
    cases x with
    | a => exact ⟨m + 1, n, rfl⟩
    | b =>
      cases m with
      | zero => exact ⟨0, n + 1, rfl⟩
      | succ m => exact (h ⟨[], List.replicate m a ++ List.replicate n b, rfl⟩).elim

/-- No step starts at `aᵐ bⁿ`, since there no `b` stands to the left of an `a`. -/
lemma final_stop (m n : ℕ) :
    ¬ ∃ w', Rewrite (List.replicate m a ++ List.replicate n b) w' := by
  rintro ⟨w', u, v, r, h, -⟩
  have noB (s n : ℕ) : countsFrom s (List.replicate n b) = 0 := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => exact ih (s + 1)
  have mem : u.count b + 1 ∈ counts (u ++ b :: a :: v) := by
    simp [counts, countsFrom_append, countsFrom]
  rw [← h, counts, countsFrom_append, noB, countsFrom_replicate, add_zero] at mem
  exact absurd (Multiset.eq_of_mem_replicate mem) (Nat.succ_ne_zero _)

/-- logic.termination.rewriting.proof. In (b) the choices are given by a sequence of words in
which a step is made as long as one is possible. -/
theorem rewriting :
    (∀ (X : Type u) (lt : X → X → Prop), (¬ ∃ x : ℕ → X, ∀ i, lt (x (i + 1)) (x i)) →
      ¬ ∃ M : ℕ → Multiset X, ∀ i, Step lt (M i) (M (i + 1))) ∧
    (¬ ∃ w : ℕ → List Letter, ∀ i, Rewrite (w i) (w (i + 1))) ∧
    (∀ w : List Letter, (¬ ∃ w', Rewrite w w') ↔
      ∃ m n, w = List.replicate m a ++ List.replicate n b) ∧
    ∀ w : ℕ → List Letter, (∀ i, (∃ w', Rewrite (w i) w') → Rewrite (w i) (w (i + 1))) →
      ∃ i m n, w i = List.replicate m a ++ List.replicate n b ∧ ¬ ∃ w', Rewrite (w i) w' := by
  refine ⟨fun _ _ => multisets, words_end, fun w => ⟨final_form w, ?_⟩, fun w hw => ?_⟩
  · rintro ⟨m, n, rfl⟩
    exact final_stop m n
  · by_contra! none
    refine words_end ⟨w, fun i => hw i ?_⟩
    by_contra stop
    obtain ⟨m, n, e⟩ := final_form _ stop
    exact stop (none i m n e)

end Arche.Lessons.Termination.Rewriting
