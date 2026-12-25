import Arche.Lessons.LatticePaths.Cycle

/-! Words with prescribed numbers of two letters, shared by the files on paths and on votes. -/

namespace Arche.Lessons.Next.N7Moves.Words
open Finset

variable {α : Type*} [DecidableEq α]

/-- The words that contain `x` exactly `a` times, `y` exactly `b` times, and nothing else. -/
def words (x y : α) (a b : ℕ) : Finset (List α) :=
  (Multiset.replicate a x + Multiset.replicate b y).lists.toFinset

lemma mem_words {x y : α} {a b : ℕ} {l : List α} :
    l ∈ words x y a b ↔ (l : Multiset α) = Multiset.replicate a x + Multiset.replicate b y :=
  LatticePaths.Cycle.mem_arrangements _ _

variable {x y : α} {a b : ℕ} {l : List α}

lemma length_eq (h : l ∈ words x y a b) : l.length = a + b := by
  have := congrArg Multiset.card (mem_words.mp h)
  simpa using this

lemma count_fst (ne : x ≠ y) (h : l ∈ words x y a b) : l.count x = a := by
  rw [← Multiset.coe_count, mem_words.mp h]
  simp [Multiset.count_replicate, ne.symm]

lemma count_snd (ne : x ≠ y) (h : l ∈ words x y a b) : l.count y = b := by
  rw [← Multiset.coe_count, mem_words.mp h]
  simp [Multiset.count_replicate, ne]

lemma letter (h : l ∈ words x y a b) {z : α} (hz : z ∈ l) : z = x ∨ z = y := by
  have : z ∈ (l : Multiset α) := hz
  rw [mem_words.mp h, Multiset.mem_add] at this
  exact this.imp Multiset.eq_of_mem_replicate Multiset.eq_of_mem_replicate

/-- The definition in terms of the numbers of the letters. -/
lemma mem_words_iff (ne : x ≠ y) :
    l ∈ words x y a b ↔ (∀ z ∈ l, z = x ∨ z = y) ∧ l.count x = a ∧ l.count y = b := by
  refine ⟨fun h => ⟨fun z => letter h, count_fst ne h, count_snd ne h⟩, ?_⟩
  rintro ⟨all, rfl, rfl⟩
  rw [mem_words]
  ext z
  rw [Multiset.coe_count, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases h : z ∈ l
  · rcases all z h with rfl | rfl
    · simp [ne.symm]
    · simp [ne]
  · have hx : x = z → l.count x = 0 := fun e => List.count_eq_zero.mpr (e ▸ h)
    have hy : y = z → l.count y = 0 := fun e => List.count_eq_zero.mpr (e ▸ h)
    rw [List.count_eq_zero.mpr h]
    split_ifs <;> simp_all

lemma rotate_mem (h : l ∈ words x y a b) (j : ℕ) : l.rotate j ∈ words x y a b := by
  rw [mem_words] at h ⊢
  rw [← h]
  exact Multiset.coe_eq_coe.mpr (List.rotate_perm l j)

/-- The number of these words. -/
lemma card_words (ne : x ≠ y) (a b : ℕ) : #(words x y a b) = (a + b).choose a := by
  have := LatticePaths.Cycle.arrangements {x, y} (a + b)
    (Multiset.replicate a x + Multiset.replicate b y) (by simp) (by
      intro z hz
      rw [Multiset.mem_add] at hz
      rcases hz with hz | hz <;> simp [Multiset.eq_of_mem_replicate hz])
  rw [prod_pair ne] at this
  simp only [Multiset.count_add, Multiset.count_replicate, ne, ne.symm, ite_true, ite_false,
    add_zero, zero_add] at this
  have e := Nat.add_choose_mul_factorial_mul_factorial a b
  rw [← Nat.choose_symm_add, mul_assoc] at e
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos a.factorial_pos b.factorial_pos)
    (this.trans e.symm)

/-- All words of length `n` in the letters `x` and `y`. -/
def all (x y : α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => (all x y n).image (x :: ·) ∪ (all x y n).image (y :: ·)

lemma mem_all (n : ℕ) (w : List α) : w ∈ all x y n ↔ w.length = n ∧ ∀ z ∈ w, z = x ∨ z = y := by
  induction n generalizing w with
  | zero => simp only [all, mem_singleton, List.length_eq_zero_iff]; aesop
  | succ n ih =>
    rcases w with _ | ⟨z, w⟩
    · simp [all]
    · simp only [all, mem_union, mem_image, List.cons.injEq, ih, List.length_cons,
        Nat.add_right_cancel_iff, List.forall_mem_cons]
      aesop

/-- The words with prescribed numbers of letters among all words, a form that can be computed. -/
lemma words_eq (ne : x ≠ y) (a b : ℕ) :
    words x y a b = {w ∈ all x y (a + b) | w.count x = a ∧ w.count y = b} := by
  ext w
  rw [mem_filter, mem_all]
  constructor
  · intro h
    exact ⟨⟨length_eq h, fun z => letter h⟩, count_fst ne h, count_snd ne h⟩
  · rintro ⟨⟨-, h⟩, c⟩
    exact (mem_words_iff ne).mpr ⟨h, c⟩

/-- The places of a letter. -/
lemma card_places (l : List α) (d z : α) : #{i ∈ range l.length | l.getD i d = z} = l.count z := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [card_filter] at ih ⊢
    rw [List.length_cons, sum_range_succ', List.count_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, beq_iff_eq]
    rw [ih]

end Arche.Lessons.Next.N7Moves.Words
