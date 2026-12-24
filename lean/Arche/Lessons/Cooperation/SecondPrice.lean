import Arche.Lessons.Cooperation.Groves
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! One object, sealed bids: Clarke's payments are the rule of the second price. -/

namespace Arche.Lessons.Cooperation.SecondPrice
open Finset Groves

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The outcome `j` means that `j` gets the object. It is worth `w i` to bidder `i` if `j = i`,
and `0` otherwise. -/
def worth (w : N → ℝ) (i j : N) : ℝ := if j = i then w i else 0

/-- The sum of the reports at the outcome `j` is the bid of `j`. -/
lemma sum_worth (b : N → ℝ) (j : N) : ∑ i, worth b i j = b j := by simp [worth]

lemma others_self (b : N → ℝ) (k : N) : others (worth b) k k = 0 :=
  sum_eq_zero fun _ hj => ite_eq_right (ne_of_mem_erase hj).symm

lemma others_ne (b : N → ℝ) {i j : N} (h : j ≠ i) : others (worth b) i j = b j := by
  have := sum_eq (worth b) i j
  rw [sum_worth, worth, ite_eq_right h, zero_add] at this
  exact this.symm

omit [Fintype N] in
lemma worth_update (b w : N → ℝ) (i : N) :
    worth (Function.update b i (w i)) = Function.update (worth b) i (worth w i) := by
  funext j x
  rcases eq_or_ne j i with rfl | h
  · simp [worth]
  · simp [worth, h]

/-- The rule gives the object to a bidder with the highest bid. -/
lemma highest {g : (N → N → ℝ) → N} (hg : IsRule g) (b : N → ℝ) (j : N) :
    b j ≤ b (g (worth b)) := by
  simpa only [sum_worth] using hg (worth b) j

/-- The winner pays `m`, if `m` is the highest of the other bids. -/
lemma winner_pays [Nonempty N] {g : (N → N → ℝ) → N} {b : N → ℝ} (pos : ∀ i, 0 ≤ b i) {k j : N}
    (win : g (worth b) = k) (hj : j ≠ k) (top : ∀ i, i ≠ k → b i ≤ b j) :
    payment g clarke (worth b) k = b j := by
  have : clarke k (worth b) = b j := by
    refine le_antisymm (sup'_le _ _ fun x _ => ?_) ?_
    · rcases eq_or_ne x k with rfl | h
      · rw [others_self]; exact pos j
      · rw [others_ne b h]; exact top x h
    · rw [← others_ne b hj]; exact le_sup' (others (worth b) k) (mem_univ j)
  rw [payment, this, win, others_self, sub_zero]

/-- A bidder who does not win pays nothing. -/
lemma loser_pays [Nonempty N] {g : (N → N → ℝ) → N} (hg : IsRule g) {b : N → ℝ}
    (pos : ∀ i, 0 ≤ b i) {i : N} (lose : i ≠ g (worth b)) :
    payment g clarke (worth b) i = 0 := by
  have : clarke i (worth b) = b (g (worth b)) := by
    refine le_antisymm (sup'_le _ _ fun x _ => ?_) ?_
    · rcases eq_or_ne x i with rfl | h
      · rw [others_self]; exact pos _
      · rw [others_ne b h]; exact highest hg b x
    · rw [← others_ne b lose.symm]
      exact le_sup' (others (worth b) i) (mem_univ (g (worth b)))
  rw [payment, this, others_ne b lose.symm, sub_self]

/-- The utility of bidder `i` if the winner has to pay the own bid. -/
def firstPrice (g : (N → N → ℝ) → N) (w b : N → ℝ) (i : N) : ℝ :=
  if g (worth b) = i then w i - b i else 0

omit [DecidableEq N] in
/-- A rule exists for each nonempty finite set of bidders. -/
lemma rule_exists [Nonempty N] : ∃ g : (N → N → ℝ) → N, IsRule g := by
  choose g hg using fun b : N → N → ℝ =>
    exists_max_image univ (fun x => ∑ i, b i x) univ_nonempty
  exact ⟨g, fun b x => (hg b).2 x (mem_univ x)⟩

/-- comb.cooperation.eg-second-price, the general claims for `n ≥ 2` bidders. -/
lemma second_price [Nontrivial N] (g : (N → N → ℝ) → N) (hg : IsRule g) (b : N → ℝ)
    (pos : ∀ i, 0 ≤ b i) :
    (∀ j, ∑ i, worth b i j = b j) ∧
    (∀ j, b j ≤ b (g (worth b))) ∧
    (∃ j, j ≠ g (worth b) ∧ (∀ i, i ≠ g (worth b) → b i ≤ b j) ∧
      payment g clarke (worth b) (g (worth b)) = b j) ∧
    (∀ i, i ≠ g (worth b) → payment g clarke (worth b) i = 0) ∧
    (∀ (w : N → ℝ) (i : N), utility g clarke (worth w i) (worth b) i ≤
      utility g clarke (worth w i) (worth (Function.update b i (w i))) i) := by
  refine ⟨sum_worth b, highest hg b, ?_, fun i => loser_pays hg pos, fun w i => ?_⟩
  · obtain ⟨j0, h0⟩ := exists_ne (g (worth b))
    obtain ⟨j, hj, top⟩ := exists_max_image (univ.erase (g (worth b))) b
      ⟨j0, mem_erase.mpr ⟨h0, mem_univ _⟩⟩
    have top' : ∀ i, i ≠ g (worth b) → b i ≤ b j :=
      fun i hi => top i (mem_erase.mpr ⟨hi, mem_univ _⟩)
    exact ⟨j, ne_of_mem_erase hj, top', winner_pays pos rfl (ne_of_mem_erase hj) top'⟩
  · rw [worth_update]
    exact (groves g hg).1 clarke clarke_independent (worth w) (worth b) i

/-- A bid above all others wins. -/
lemma wins {g : (N → N → ℝ) → N} (hg : IsRule g) {b : N → ℝ} {k : N}
    (h : ∀ j, j ≠ k → b j < b k) : g (worth b) = k := by
  by_contra hne
  exact absurd (highest hg b k) (not_le.mpr (h _ hne))

/-- The numbers of the example: the object is worth 5, 8 and 6. -/
lemma numbers (g : (Fin 3 → Fin 3 → ℝ) → Fin 3) (hg : IsRule g) :
    (g (worth ![5, 8, 6]) = 1 ∧ payment g clarke (worth ![5, 8, 6]) 1 = 6 ∧
      utility g clarke (worth ![5, 8, 6] 1) (worth ![5, 8, 6]) 1 = 2) ∧
    (g (worth ![5, 7, 6]) = 1 ∧ payment g clarke (worth ![5, 7, 6]) 1 = 6 ∧
      utility g clarke (worth ![5, 8, 6] 1) (worth ![5, 7, 6]) 1 = 2) ∧
    g (worth ![5, 5, 6]) = 2 ∧
    (g (worth ![5, 8, 9]) = 2 ∧ payment g clarke (worth ![5, 8, 9]) 2 = 8 ∧
      worth ![5, 8, 6] 2 (g (worth ![5, 8, 9])) = 6) ∧
    firstPrice g ![5, 8, 6] ![5, 8, 6] 1 = 0 ∧ firstPrice g ![5, 8, 6] ![5, 7, 6] 1 = 1 := by
  have w1 : g (worth ![5, 8, 6]) = 1 := wins hg (by intro j; fin_cases j <;> norm_num)
  have w2 : g (worth ![5, 7, 6]) = 1 := wins hg (by intro j; fin_cases j <;> norm_num)
  have w3 : g (worth ![5, 5, 6]) = 2 := wins hg (by intro j; fin_cases j <;> norm_num)
  have w4 : g (worth ![5, 8, 9]) = 2 := wins hg (by intro j; fin_cases j <;> norm_num)
  have p1 : payment g clarke (worth ![5, 8, 6]) 1 = 6 :=
    winner_pays (j := 2) (by intro i; fin_cases i <;> norm_num) w1 (by decide)
      (by intro i; fin_cases i <;> norm_num)
  have p2 : payment g clarke (worth ![5, 7, 6]) 1 = 6 :=
    winner_pays (j := 2) (by intro i; fin_cases i <;> norm_num) w2 (by decide)
      (by intro i; fin_cases i <;> norm_num)
  have p4 : payment g clarke (worth ![5, 8, 9]) 2 = 8 :=
    winner_pays (j := 1) (by intro i; fin_cases i <;> norm_num) w4 (by decide)
      (by intro i; fin_cases i <;> norm_num)
  refine ⟨⟨w1, p1, ?_⟩, ⟨w2, p2, ?_⟩, w3, ⟨w4, p4, ?_⟩, ?_, ?_⟩
  · rw [utility, p1, w1]; norm_num [worth]
  · rw [utility, p2, w2]; norm_num [worth]
  · rw [w4]; norm_num [worth]
  · rw [firstPrice, ite_eq_left w1]; norm_num
  · rw [firstPrice, ite_eq_left w2]; norm_num

/-- comb.cooperation.eg-second-price: the general claims and the numbers of the example. -/
theorem example_second_price :
    (∀ (N : Type) [Fintype N] [DecidableEq N] [Nontrivial N],
      (∃ g : (N → N → ℝ) → N, IsRule g) ∧
      ∀ (g : (N → N → ℝ) → N), IsRule g → ∀ b : N → ℝ, (∀ i, 0 ≤ b i) →
        (∀ j, ∑ i, worth b i j = b j) ∧
        (∀ j, b j ≤ b (g (worth b))) ∧
        (∃ j, j ≠ g (worth b) ∧ (∀ i, i ≠ g (worth b) → b i ≤ b j) ∧
          payment g clarke (worth b) (g (worth b)) = b j) ∧
        (∀ i, i ≠ g (worth b) → payment g clarke (worth b) i = 0) ∧
        (∀ (w : N → ℝ) (i : N), utility g clarke (worth w i) (worth b) i ≤
          utility g clarke (worth w i) (worth (Function.update b i (w i))) i)) ∧
    (∀ g : (Fin 3 → Fin 3 → ℝ) → Fin 3, IsRule g →
      (g (worth ![5, 8, 6]) = 1 ∧ payment g clarke (worth ![5, 8, 6]) 1 = 6 ∧
        utility g clarke (worth ![5, 8, 6] 1) (worth ![5, 8, 6]) 1 = 2) ∧
      (g (worth ![5, 7, 6]) = 1 ∧ payment g clarke (worth ![5, 7, 6]) 1 = 6 ∧
        utility g clarke (worth ![5, 8, 6] 1) (worth ![5, 7, 6]) 1 = 2) ∧
      g (worth ![5, 5, 6]) = 2 ∧
      (g (worth ![5, 8, 9]) = 2 ∧ payment g clarke (worth ![5, 8, 9]) 2 = 8 ∧
        worth ![5, 8, 6] 2 (g (worth ![5, 8, 9])) = 6) ∧
      firstPrice g ![5, 8, 6] ![5, 8, 6] 1 = 0 ∧
      firstPrice g ![5, 8, 6] ![5, 7, 6] 1 = 1) :=
  ⟨fun _ _ _ _ => ⟨rule_exists, second_price⟩, numbers⟩

end Arche.Lessons.Cooperation.SecondPrice
