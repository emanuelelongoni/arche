import Mathlib

namespace Arche.Lessons.Astra.ClaimsColouring1.Strangers

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

def Painted (s : Finset V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ a ∈ s, f a < k) ∧ ∀ a ∈ s, ∀ b ∈ s, G.Adj a b → f a ≠ f b

/-- At each step choose a colour absent from the already painted neighbours. -/
lemma greedy (s : Finset V) (k : ℕ)
    (low : ∀ a ∈ s, (s.filter (G.Adj a)).card < k) :
    ∃ f, Painted G s k f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Painted]⟩
  | @insert a s ha ih =>
    have bound (b : V) (hb : b ∈ insert a s) : (s.filter (G.Adj b)).card < k :=
      lt_of_le_of_lt (card_le_card (filter_subset_filter _ (subset_insert _ _))) (low b hb)
    obtain ⟨f,hf,ok⟩ := ih (fun b hb => bound b (mem_insert_of_mem hb))
    have small : ((s.filter (G.Adj a)).image f).card < (range k).card := by
      rw [card_range]
      exact lt_of_le_of_lt card_image_le (bound a (mem_insert_self _ _))
    obtain ⟨c,hc,free⟩ := exists_mem_notMem_of_card_lt_card small
    have avoid (b : V) (hb : b ∈ s) (e : G.Adj a b) : c ≠ f b :=
      fun h => free (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,e⟩,h.symm⟩)
    have ne (b : V) (hb : b ∈ s) : b ≠ a := by rintro rfl; exact ha hb
    refine ⟨fun b => if b = a then c else f b, ?_, ?_⟩
    · intro b hb
      dsimp only
      split
      · exact mem_range.mp hc
      · exact hf b ((mem_insert.mp hb).resolve_left (by assumption))
    · intro b hb d hd e
      rcases mem_insert.mp hb with rfl | hb <;> rcases mem_insert.mp hd with h | hd
      · exact False.elim (e.ne h.symm)
      · simpa [ne d hd] using avoid d hd e
      · subst d
        simpa [ne b hb] using (avoid b hb e.symm).symm
      · simpa [ne b hb, ne d hd] using ok b hb d hd e

/-- The budget is the greedy allowance plus one colour per group removed.
Multiply by the fixed threshold to avoid rounding at each removal. -/
lemma peel (tri : ∀ a b c, G.Adj a b → G.Adj a c → ¬ G.Adj b c)
    (t : ℝ) (ht : 0 < t) (s : Finset V) :
    ∃ k : ℕ, ∃ f, Painted G s k f ∧ k * t < (t + 1) * t + s.card := by
  by_cases high : ∃ a ∈ s, t ≤ ((s.filter (G.Adj a)).card : ℝ)
  · obtain ⟨a,_,large⟩ := high
    let N := s.filter (G.Adj a)
    have sub : N ⊆ s := filter_subset _ _
    have size : (s \ N).card + N.card = s.card := card_sdiff_add_card_eq_card sub
    have pos : 0 < N.card := by exact_mod_cast ht.trans_le large
    have smaller : (s \ N).card < s.card := by omega
    obtain ⟨k,f,⟨hf,ok⟩,budget⟩ := peel tri t ht (s \ N)
    refine ⟨k+1, fun b => if b ∈ N then k else f b, ⟨?_, ?_⟩, ?_⟩
    · intro b hb
      dsimp only
      split
      · exact Nat.lt_succ_self k
      · exact Nat.lt_succ_of_lt (hf b (mem_sdiff.mpr ⟨hb,by assumption⟩))
    · intro b hb c hc e
      dsimp only
      split_ifs with h h' h''
      · exact False.elim (tri a b c (mem_filter.mp h).2 (mem_filter.mp h').2 e)
      · exact (hf c (mem_sdiff.mpr ⟨hc,h'⟩)).ne.symm
      · exact (hf b (mem_sdiff.mpr ⟨hb,h⟩)).ne
      · exact ok b (mem_sdiff.mpr ⟨hb,h⟩) c (mem_sdiff.mpr ⟨hc,h''⟩) e
    · have eq : ((s \ N).card : ℝ) + N.card = s.card := by exact_mod_cast size
      change t ≤ (N.card : ℝ) at large
      push_cast
      linarith
  · push Not at high
    obtain ⟨f,hf⟩ := greedy G s ⌈t⌉₊ (fun a ha => Nat.lt_ceil.mpr (high a ha))
    exact ⟨_,f,hf,lt_of_lt_of_le (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one ht.le) ht)
      (le_add_of_nonneg_right (by positivity))⟩
termination_by s.card

theorem certificate [Fintype V] (hn : 1 ≤ Fintype.card V)
    (tri : ∀ a b c, G.Adj a b → G.Adj a c → ¬ G.Adj b c) :
    ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) < 2 * Real.sqrt (Fintype.card V) + 1 := by
  let t := Real.sqrt (Fintype.card V)
  have ht : 0 < t := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  obtain ⟨k,f,⟨hf,ok⟩,budget⟩ := peel G tri t ht univ
  refine ⟨k, ⟨Coloring.mk (fun v => ⟨f v,hf v (mem_univ _)⟩) ?_⟩, ?_⟩
  · intro a b e h
    exact ok a (mem_univ _) b (mem_univ _) e (congrArg Fin.val h)
  · rw [card_univ] at budget
    have sq : t ^ 2 = Fintype.card V := Real.sq_sqrt (by positivity)
    apply lt_of_mul_lt_mul_right _ ht.le
    change (k : ℝ) * t < (2 * t + 1) * t
    linarith

end Arche.Lessons.Astra.ClaimsColouring1.Strangers
