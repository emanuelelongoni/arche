import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.foundations.generated-subgroup.what-you-can-reach`.
Points and places `1, 2, 3, …` are `0, 1, 2, …`, the books `A, B, C, D` are `0, 1, 2, 3`, and
permutations are composed from right to left. `⟨S⟩` is `Subgroup.closure S`, the smallest subgroup that
contains `S`, and the join of `H` and `K` is `H ⊔ K`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.WhatYouCanReach

/-! ### Moving books -/

/-- An arrangement of the four books: `p i` is the book in the place `i`. -/
abbrev Arr := Equiv.Perm (Fin 4)

/-- Exchange the books in the places `j` and `j + 1`. -/
def move (p : Arr) (j : Fin 3) : Arr := p * Equiv.swap j.castSucc j.succ

/-- The book `x` stands to the left of the book `y`. -/
abbrev Before (p : Arr) (x y : Fin 4) : Prop := p⁻¹ x < p⁻¹ y

/-- The pairs of books that stand in the wrong order, compared with `ABCD`. -/
def wrong (p : Arr) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun q => q.1 < q.2 ∧ Before p q.2 q.1

/-- The numbers of moves that lead from `ABCD` to `p`. -/
def lengths (p : Arr) : Set ℕ := {n | ∃ l : List (Fin 3), l.length = n ∧ l.foldl move 1 = p}

/-- The arrangement with the books `a b c d` from left to right. -/
def Shows (p : Arr) (a b c d : Fin 4) : Prop := p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d

/-- The smallest number of moves is the number of pairs in the wrong order. -/
theorem least_moves (p : Arr) : IsLeast (lengths p) (wrong p).card := by
  have up : ∀ (p : Arr) (j : Fin 3), (wrong (move p j)).card ≤ (wrong p).card + 1 := by
    decide +kernel
  have down : ∀ p : Arr, p ≠ 1 → ∃ j, (wrong (move p j)).card + 1 = (wrong p).card := by
    decide +kernel
  have back : ∀ (p : Arr) (j : Fin 3), move (move p j) j = p := by decide +kernel
  have zero : wrong 1 = ∅ := by decide +kernel
  constructor
  · obtain ⟨n, hn⟩ : ∃ n, (wrong p).card = n := ⟨_, rfl⟩
    rw [hn]
    induction n generalizing p with
    | zero =>
      by_cases h : p = 1
      · exact ⟨[], rfl, h.symm⟩
      · obtain ⟨j, hj⟩ := down p h; omega
    | succ n ih =>
      have h : p ≠ 1 := by rintro rfl; simp [zero] at hn
      obtain ⟨j, hj⟩ := down p h
      obtain ⟨l, hl, e⟩ := ih (move p j) (by omega)
      exact ⟨l ++ [j], by simp [hl], by simp [e, back]⟩
  · rintro n ⟨l, rfl, rfl⟩
    induction l using List.reverseRecOn with
    | nil => simp [zero]
    | append_singleton l j ih =>
      have := up (l.foldl move 1) j
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      omega

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/fewest-exchanges`. The smallest numbers of moves from `ABCD` to `ABDC`, `BADC`, `DABC` and `DCBA`
are `1`, `2`, `3` and `6`. For every arrangement the smallest number is the number of pairs in the wrong
order, and a move changes the order of the two books exchanged and of no other pair. In `BADC` the pairs
`A, B` and `C, D` are wrong, in `DABC` the three pairs with `D`, and in `DCBA` all six. -/
theorem fewest_exchanges :
    (∀ p : Arr, (Shows p 0 1 3 2 → IsLeast (lengths p) 1) ∧ (Shows p 1 0 3 2 → IsLeast (lengths p) 2) ∧
      (Shows p 3 0 1 2 → IsLeast (lengths p) 3) ∧ (Shows p 3 2 1 0 → IsLeast (lengths p) 6)) ∧
    ((∃ p, Shows p 0 1 3 2) ∧ (∃ p, Shows p 1 0 3 2) ∧ (∃ p, Shows p 3 0 1 2) ∧
      ∃ p, Shows p 3 2 1 0) ∧
    (∀ p : Arr, IsLeast (lengths p) (wrong p).card) ∧
    (∀ (p : Arr) (j : Fin 3) (x y : Fin 4), x ≠ y →
      ((Before (move p j) x y ↔ ¬ Before p x y) ↔
        ({x, y} : Finset (Fin 4)) = {p j.castSucc, p j.succ})) ∧
    (∀ p : Arr, (Shows p 1 0 3 2 → wrong p = {(0, 1), (2, 3)}) ∧
      (Shows p 3 0 1 2 → wrong p = {(0, 3), (1, 3), (2, 3)}) ∧
      (Shows p 3 2 1 0 → wrong p = Finset.univ.filter (fun q => q.1 < q.2) ∧
        (wrong p).card = 6)) := by
  have num : ∀ p : Arr, (Shows p 0 1 3 2 → (wrong p).card = 1) ∧
      (Shows p 1 0 3 2 → (wrong p).card = 2) ∧ (Shows p 3 0 1 2 → (wrong p).card = 3) ∧
      (Shows p 3 2 1 0 → (wrong p).card = 6) := by unfold Shows; decide +kernel
  refine ⟨fun p => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_, least_moves, ?_, ?_⟩
  · exact (num p).1 h ▸ least_moves p
  · exact (num p).2.1 h ▸ least_moves p
  · exact (num p).2.2.1 h ▸ least_moves p
  · exact (num p).2.2.2 h ▸ least_moves p
  · unfold Shows; decide +kernel
  · decide +kernel
  · unfold Shows; decide +kernel

/-- `q` can be reached from `p` if one may exchange the books in two places only when the pair of places
is in the list `L`. -/
def Reach (L : List (Fin 4 × Fin 4)) : Arr → Arr → Prop :=
  Relation.ReflTransGen fun p q => ∃ c ∈ L, q = p * Equiv.swap c.1 c.2

/-- The pairs in `L` connect all four places. -/
def Connects (L : List (Fin 4 × Fin 4)) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun x y => (x, y) ∈ L ∨ (y, x) ∈ L) x y

/-- If each step can be undone, so can a path. -/
theorem turn_path {α : Type*} {r : α → α → Prop} (h : ∀ x y, r x y → r y x) {x y : α}
    (p : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .head (h _ _ e) ih

/-- If the pairs connect all places, every arrangement can be reached from every other. -/
theorem reach_of_connects (L : List (Fin 4 × Fin 4)) (ne : ∀ c ∈ L, c.1 ≠ c.2) (h : Connects L)
    (p q : Arr) : Reach L p q := by
  let S : Set Arr := {s | ∃ c ∈ L, s = Equiv.swap c.1 c.2}
  have sw : ∀ s ∈ S, s.IsSwap := by
    rintro _ ⟨c, hc, rfl⟩; exact ⟨c.1, c.2, ne c hc, rfl⟩
  have step : ∀ x y, ∃ g ∈ Subgroup.closure S, g x = y := by
    intro x y
    induction h x y with
    | refl => exact ⟨1, one_mem _, rfl⟩
    | tail _ e ih =>
      obtain ⟨g, hg, rfl⟩ := ih
      rcases e with e | e
      · exact ⟨_, mul_mem (Subgroup.subset_closure ⟨_, e, rfl⟩) hg, by simp⟩
      · exact ⟨_, mul_mem (Subgroup.subset_closure ⟨_, e, rfl⟩) hg, by simp⟩
  have : MulAction.IsPretransitive (Subgroup.closure S) (Fin 4) :=
    ⟨fun x y => by obtain ⟨g, hg, e⟩ := step x y; exact ⟨⟨g, hg⟩, e⟩⟩
  have top : Subgroup.closure S = ⊤ := closure_of_isSwap_of_isPretransitive sw
  have all : ∀ g ∈ Subgroup.closure S, ∀ p : Arr, Reach L p (p * g) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs => obtain ⟨c, hc, rfl⟩ := hs; exact fun p => .single ⟨c, hc, rfl⟩
    | one => intro p; rw [mul_one]; exact .refl
    | mul a b _ _ ha hb => intro p; rw [← mul_assoc]; exact (ha p).trans (hb _)
    | inv a _ ha =>
      have sym : ∀ p q, Reach L p q → Reach L q p := fun p q r => by
        refine turn_path ?_ r
        rintro x y ⟨c, hc, rfl⟩
        exact ⟨c, hc, by simp [mul_assoc]⟩
      intro p
      simpa using sym _ _ (ha (p * a⁻¹))
  simpa using all (p⁻¹ * q) (top ▸ Subgroup.mem_top _) p

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/which-exchanges`. With `12, 23, 34`, with `12, 13, 14` and with `12, 13, 34` every arrangement can
be reached from every other; with the other two lists not. It is always enough that the pairs connect the
four places. The exchange of two places `a, b` other than `1` is that of `1, a`, then `1, b`, then `1, a`.
With `12, 34` every book stays in its half; with `12, 13, 23` the book in the place `4` stays. -/
theorem which_exchanges :
    ((∀ p q, Reach [(0, 1), (1, 2), (2, 3)] p q) ∧ (∀ p q, Reach [(0, 1), (0, 2), (0, 3)] p q) ∧
      (¬ ∀ p q, Reach [(0, 1), (2, 3)] p q) ∧ (∀ p q, Reach [(0, 1), (0, 2), (2, 3)] p q) ∧
      (¬ ∀ p q, Reach [(0, 1), (0, 2), (1, 2)] p q)) ∧
    (∀ L : List (Fin 4 × Fin 4), (∀ c ∈ L, c.1 ≠ c.2) → Connects L → ∀ p q, Reach L p q) ∧
    (∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b →
      Equiv.swap 0 a * Equiv.swap 0 b * Equiv.swap 0 a = Equiv.swap a b) ∧
    (∀ p q, Reach [(0, 1), (2, 3)] p q → ∀ x, p⁻¹ x < 2 ↔ q⁻¹ x < 2) ∧
    (∀ p q, Reach [(0, 1), (0, 2), (1, 2)] p q → p 3 = q 3) := by
  have half : ∀ p q, Reach [(0, 1), (2, 3)] p q → ∀ x, p⁻¹ x < 2 ↔ q⁻¹ x < 2 := by
    intro p q r
    induction r with
    | refl => exact fun _ => Iff.rfl
    | tail _ e ih =>
      obtain ⟨c, hc, rfl⟩ := e
      intro x
      rw [ih x, mul_inv_rev, Equiv.Perm.mul_apply]
      generalize (_ : Arr)⁻¹ x = y
      revert y c; decide
  have last : ∀ p q, Reach [(0, 1), (0, 2), (1, 2)] p q → p 3 = q 3 := by
    intro p q r
    induction r with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨c, hc, rfl⟩ := e
      have : Equiv.swap c.1 c.2 3 = 3 := by revert c; decide
      rw [ih, Equiv.Perm.mul_apply, this]
  -- each place is joined to the first one, in both directions
  have con : ∀ L : List (Fin 4 × Fin 4),
      (∀ x : Fin 4, Relation.ReflTransGen (fun x y => (x, y) ∈ L ∨ (y, x) ∈ L) 0 x) → Connects L :=
    fun L h x y => (turn_path (fun _ _ => Or.symm) (h x)).trans (h y)
  refine ⟨⟨reach_of_connects _ (by decide) (con _ fun x => ?_),
    reach_of_connects _ (by decide) (con _ fun x => ?_),
    fun h => absurd (half 1 (Equiv.swap 0 2) (h _ _) 0) (by decide),
    reach_of_connects _ (by decide) (con _ fun x => ?_),
    fun h => absurd (last 1 (Equiv.swap 0 3) (h _ _)) (by decide)⟩,
    reach_of_connects, by decide, half, last⟩
  · have a : Relation.ReflTransGen (fun x y : Fin 4 => (x, y) ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3)] ∨
      (y, x) ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3)]) 0 1 := .single (by decide)
    have b := a.tail (c := 2) (by decide)
    have c := b.tail (c := 3) (by decide)
    fin_cases x
    exacts [.refl, a, b, c]
  · fin_cases x
    exacts [.refl, .single (by decide), .single (by decide), .single (by decide)]
  · fin_cases x
    exacts [.refl, .single (by decide), .single (by decide),
      (Relation.ReflTransGen.single (b := 2) (by decide)).tail (by decide)]

/-! ### Words and what they reach -/

/-- If `d` is reached and divides all the numbers given, then the numbers reached are its multiples. -/
theorem multiples (S : Set ℤ) (d : ℤ) (h : ∀ s ∈ S, d ∣ s) (hd : d ∈ AddSubgroup.closure S) (x : ℤ) :
    x ∈ AddSubgroup.closure S ↔ d ∣ x := by
  constructor
  · intro hx
    have : AddSubgroup.closure S ≤ AddSubgroup.zmultiples d :=
      (AddSubgroup.closure_le _).mpr fun s hs => Int.mem_zmultiples_iff.mpr (h s hs)
    exact Int.mem_zmultiples_iff.mp (this hx)
  · rintro ⟨k, rfl⟩
    have := AddSubgroup.zsmul_mem _ hd k
    rwa [smul_eq_mul, mul_comm] at this

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/smallest-positive`. The smallest positive integers in the four subgroups are `3`, `1`, `2`, `14`,
and each subgroup consists of the multiples of this number. The sums are those of the explanation. -/
theorem smallest_positive :
    (IsLeast {n : ℤ | 0 < n ∧ n ∈ AddSubgroup.closure {6, 15}} 3 ∧
      IsLeast {n : ℤ | 0 < n ∧ n ∈ AddSubgroup.closure {4, 9}} 1 ∧
      IsLeast {n : ℤ | 0 < n ∧ n ∈ AddSubgroup.closure {12, 18, 20}} 2 ∧
      IsLeast {n : ℤ | 0 < n ∧ n ∈ AddSubgroup.closure {14}} 14) ∧
    (∀ x : ℤ, (x ∈ AddSubgroup.closure {6, 15} ↔ 3 ∣ x) ∧ (x ∈ AddSubgroup.closure {4, 9} ↔ 1 ∣ x) ∧
      (x ∈ AddSubgroup.closure {12, 18, 20} ↔ 2 ∣ x) ∧ (x ∈ AddSubgroup.closure {14} ↔ 14 ∣ x)) ∧
    ((3 : ℤ) = 15 - 2 * 6 ∧ (1 : ℤ) = 9 - 2 * 4 ∧ (2 : ℤ) = 20 - 18) := by
  have a := multiples {6, 15} 3 (by simp) (by
    have h : (15 : ℤ) - (2 : ℤ) • 6 ∈ AddSubgroup.closure ({6, 15} : Set ℤ) :=
      sub_mem (AddSubgroup.subset_closure (by simp))
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) 2)
    exact h)
  have b := multiples {4, 9} 1 (by simp) (by
    have h : (9 : ℤ) - (2 : ℤ) • 4 ∈ AddSubgroup.closure ({4, 9} : Set ℤ) :=
      sub_mem (AddSubgroup.subset_closure (by simp))
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) 2)
    exact h)
  have c := multiples {12, 18, 20} 2 (by simp) (by
    have h : (20 : ℤ) - 18 ∈ AddSubgroup.closure ({12, 18, 20} : Set ℤ) :=
      sub_mem (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp))
    exact h)
  have d := multiples {14} 14 (by simp) (AddSubgroup.subset_closure rfl)
  have least : ∀ (S : Set ℤ) (d : ℤ), 0 < d → (∀ x, x ∈ AddSubgroup.closure S ↔ d ∣ x) →
      IsLeast {n : ℤ | 0 < n ∧ n ∈ AddSubgroup.closure S} d := fun S d hd h =>
    ⟨⟨hd, (h d).mpr dvd_rfl⟩, fun n hn => Int.le_of_dvd hn.1 ((h n).mp hn.2)⟩
  exact ⟨⟨least _ _ (by norm_num) a, least _ _ (by norm_num) b, least _ _ (by norm_num) c,
    least _ _ (by norm_num) d⟩, fun x => ⟨a x, b x, c x, d x⟩, by norm_num⟩

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/undo-a-word`. In every group `b⁻¹a⁻¹ba⁻¹` is the inverse of `ab⁻¹ab`. Each of the other three words
fails to be the inverse for some two permutations of three points. -/
theorem undo_a_word :
    (∀ (G : Type*) [Group G] (a b : G), (a * b⁻¹ * a * b)⁻¹ = b⁻¹ * a⁻¹ * b * a⁻¹) ∧
    (∃ a b : Equiv.Perm (Fin 3), (a * b⁻¹ * a * b)⁻¹ ≠ a⁻¹ * b * a⁻¹ * b⁻¹) ∧
    (∃ a b : Equiv.Perm (Fin 3), (a * b⁻¹ * a * b)⁻¹ ≠ b * a * b⁻¹ * a) ∧
    (∃ a b : Equiv.Perm (Fin 3), (a * b⁻¹ * a * b)⁻¹ ≠ b⁻¹ * a * b * a⁻¹) :=
  ⟨fun G _ a b => by group, by decide, by decide, by decide⟩

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/more-generators`. In every group, `S ⊆ T ⊆ ⟨S⟩` gives `⟨T⟩ = ⟨S⟩`. The two inclusions are those of
the explanation: `T ⊆ ⟨S⟩` gives `⟨T⟩ ⊆ ⟨S⟩`, and `S ⊆ T` gives `⟨S⟩ ⊆ ⟨T⟩`. -/
theorem more_generators :
    ∀ (G : Type*) [Group G] (S T : Set G),
      (S ⊆ T → T ⊆ Subgroup.closure S → Subgroup.closure T = Subgroup.closure S) ∧
      (T ⊆ Subgroup.closure S → Subgroup.closure T ≤ Subgroup.closure S) ∧
      (S ⊆ T → Subgroup.closure S ≤ Subgroup.closure T) :=
  fun _ _ _ _ => ⟨fun h h' => le_antisymm ((Subgroup.closure_le _).mpr h') (Subgroup.closure_mono h),
    (Subgroup.closure_le _).mpr, fun h => Subgroup.closure_mono h⟩

/-! ### What passes from the generators to all -/

/-- The reflection `x ↦ -x` of the line. -/
def u : Equiv.Perm ℝ := Equiv.neg ℝ

/-- The reflection `x ↦ 1 - x` of the line. -/
def v : Equiv.Perm ℝ := Equiv.subLeft 1

/-- Both reflections have order `2`, and first `u` and then `v` is the shift by `1`, of infinite order. -/
theorem mirrors : orderOf u = 2 ∧ orderOf v = 2 ∧ (∀ x, (v * u) x = x + 1) ∧ ¬ IsOfFinOrder (v * u) := by
  have shift : ∀ x, (v * u) x = x + 1 := fun x => by
    change 1 - -x = x + 1; ring
  refine ⟨orderOf_eq_prime ?_ ?_, orderOf_eq_prime ?_ ?_, shift, fun h => ?_⟩
  · ext x; change - -x = x; ring
  · intro h; have : -(1 : ℝ) = 1 := congrArg (fun f : Equiv.Perm ℝ => f 1) h
    norm_num at this
  · ext x; change 1 - (1 - x) = x; ring
  · intro h; have : 1 - (0 : ℝ) = 0 := congrArg (fun f : Equiv.Perm ℝ => f 0) h
    norm_num at this
  · obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have pow : ∀ n : ℕ, ((v * u) ^ n) 0 = n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, shift]; push_cast; rfl
    have := pow n
    rw [e] at this
    have : (n : ℝ) = 0 := this.symm
    exact hn.ne' (by exact_mod_cast this)

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/which-properties`. In every group, if all elements of `S` commute with every element of `G`, so do
all of `⟨S⟩`; and if all lie in `H` and in `K`, so do all of `⟨S⟩`. The other three properties do not pass
on: two reflections of the line have finite order and their product has not; `(1 2)` and `(2 3)` lie in
`H` or in `K`, the permutations that fix `3` and those that fix `1`, and their product `(1 2 3)` in
neither, so that `H ∪ K` is no subgroup; and `(1 2)`, `(2 3)` are of order `2` with a product of
order `3`. -/
theorem which_properties :
    (∀ (G : Type*) [Group G] (S : Set G) (H K : Subgroup G),
      ((∀ g ∈ S, ∀ x : G, g * x = x * g) → ∀ g ∈ Subgroup.closure S, ∀ x : G, g * x = x * g) ∧
      ((∀ g ∈ S, g ∈ H ∧ g ∈ K) → ∀ g ∈ Subgroup.closure S, g ∈ H ∧ g ∈ K)) ∧
    (∃ S : Set (Equiv.Perm ℝ), (∀ g ∈ S, IsOfFinOrder g) ∧
      ¬ ∀ g ∈ Subgroup.closure S, IsOfFinOrder g) ∧
    (∃ (S : Set (Equiv.Perm (Fin 3))) (H K : Subgroup (Equiv.Perm (Fin 3))),
      (∀ g ∈ S, g ∈ H ∨ g ∈ K) ∧ (¬ ∀ g ∈ Subgroup.closure S, g ∈ H ∨ g ∈ K) ∧
      ¬ ∃ L : Subgroup (Equiv.Perm (Fin 3)), (L : Set (Equiv.Perm (Fin 3))) =
        (H : Set (Equiv.Perm (Fin 3))) ∪ (K : Set (Equiv.Perm (Fin 3)))) ∧
    (∃ S : Set (Equiv.Perm (Fin 3)), (∀ g ∈ S, g ^ 2 = 1) ∧
      ¬ ∀ g ∈ Subgroup.closure S, g ^ 2 = 1) ∧
    (orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 ∧
      orderOf (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = 2 ∧
      orderOf (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = 3) ∧
    (orderOf u = 2 ∧ orderOf v = 2 ∧ ∀ x, (v * u) x = x + 1) := by
  have prod : ∀ {G : Type _} [Group G] (a b : G), a * b ∈ Subgroup.closure ({a, b} : Set G) :=
    fun a b => mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  refine ⟨fun G _ S H K => ⟨fun h g hg x => ?_, fun h g hg => ?_⟩, ⟨{v, u}, ?_, fun h => ?_⟩,
    ⟨{Equiv.swap 0 1, Equiv.swap 1 2}, MulAction.stabilizer _ (2 : Fin 3),
      MulAction.stabilizer _ (0 : Fin 3), ?_, fun h => ?_, ?_⟩,
    ⟨{Equiv.swap 0 1, Equiv.swap 1 2}, ?_, fun h => ?_⟩, ⟨?_, ?_, ?_⟩,
    mirrors.1, mirrors.2.1, mirrors.2.2.1⟩
  · have : Subgroup.closure S ≤ Subgroup.center G :=
      (Subgroup.closure_le _).mpr fun s hs => Subgroup.mem_center_iff.mpr fun y => (h s hs y).symm
    exact (Subgroup.mem_center_iff.mp (this hg) x).symm
  · exact ((Subgroup.closure_le (H ⊓ K)).mpr h) hg
  · rintro g (rfl | rfl)
    · exact orderOf_pos_iff.mp (by rw [mirrors.2.1]; norm_num)
    · exact orderOf_pos_iff.mp (by rw [mirrors.1]; norm_num)
  · exact mirrors.2.2.2 (h _ (prod v u))
  · rintro g (rfl | rfl)
    · exact Or.inl (by rw [MulAction.mem_stabilizer_iff]; decide)
    · exact Or.inr (by rw [MulAction.mem_stabilizer_iff]; decide)
  · have := h _ (prod _ _)
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at this
    revert this; decide
  · rintro ⟨L, hL⟩
    have a : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈ L := by
      rw [← SetLike.mem_coe, hL]
      exact Or.inl (by rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]; decide)
    have b : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ∈ L := by
      rw [← SetLike.mem_coe, hL]
      exact Or.inr (by rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]; decide)
    have := mul_mem a b
    rw [← SetLike.mem_coe, hL, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe,
      MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at this
    revert this; decide
  · rintro g (rfl | rfl) <;> decide
  · exact absurd (h _ (prod _ _)) (by decide)
  · exact orderOf_eq_prime (by decide) (by decide)
  · exact orderOf_eq_prime (by decide) (by decide)
  · exact orderOf_eq_prime (by decide) (by decide)

/-- If any two elements of `S` commute, so do any two elements of `⟨S⟩`. -/
theorem commute_closure {G : Type*} [Group G] (S : Set G) (h : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s) :
    ∀ g ∈ Subgroup.closure S, ∀ x ∈ Subgroup.closure S, g * x = x * g := by
  have one : ∀ s ∈ S, ∀ x ∈ Subgroup.closure S, x * s = s * x := fun s hs x hx => by
    have : Subgroup.closure S ≤ Subgroup.centralizer {s} :=
      (Subgroup.closure_le _).mpr fun t ht =>
        Subgroup.mem_centralizer_singleton_iff.mpr (h t ht s hs)
    exact Subgroup.mem_centralizer_singleton_iff.mp (this hx)
  intro g hg x hx
  have : Subgroup.closure S ≤ Subgroup.centralizer {x} :=
    (Subgroup.closure_le _).mpr fun t ht =>
      Subgroup.mem_centralizer_singleton_iff.mpr (one t ht x hx).symm
  exact Subgroup.mem_centralizer_singleton_iff.mp (this hg)

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/commuting-and-own-inverses`. In every group: if `s² = e` for all `s` in `S` and any two elements of
`S` commute, then `g² = e` for all `g` in `⟨S⟩`. For this `⟨S⟩` is abelian, and in an abelian group
`(gh)² = g²h²`, and the elements with `g² = e` form a subgroup. -/
theorem commuting_and_own_inverses :
    (∀ (G : Type*) [Group G] (S : Set G), (∀ s ∈ S, s ^ 2 = 1) →
      (∀ s ∈ S, ∀ t ∈ S, s * t = t * s) →
      (∀ g ∈ Subgroup.closure S, g ^ 2 = 1) ∧
      ∀ g ∈ Subgroup.closure S, ∀ h ∈ Subgroup.closure S, g * h = h * g) ∧
    (∀ (A : Type*) [CommGroup A], (∀ g h : A, (g * h) ^ 2 = g ^ 2 * h ^ 2) ∧
      ∃ L : Subgroup A, (L : Set A) = {g | g ^ 2 = 1}) := by
  refine ⟨fun G _ S sq com => ⟨fun g hg => ?_, commute_closure S com⟩, fun A _ =>
    ⟨fun g h => mul_pow g h 2, (powMonoidHom 2 : A →* A).ker, by ext; simp⟩⟩
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact sq s hs
  | one => exact one_pow 2
  | mul a b ha hb iha ihb =>
    rw [(show Commute a b from commute_closure S com a ha b hb).mul_pow, iha, ihb, one_mul]
  | inv a _ iha => rw [inv_pow, iha, inv_one]

/-- If `a` and `b` commute, then `⟨a, b⟩` consists of the products `aᵏbˡ`. -/
theorem mem_pair {G : Type*} [Group G] (a b : G) (h : a * b = b * a) (x : G) :
    x ∈ Subgroup.closure {a, b} ↔ ∃ k l : ℤ, x = a ^ k * b ^ l := by
  have c : Commute a b := h
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | one => exact ⟨0, 0, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, l, rfl⟩ := hx
      obtain ⟨m, n, rfl⟩ := hy
      refine ⟨k + m, l + n, ?_⟩
      rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (b ^ l), ← (c.zpow_zpow m l).eq]
      simp only [mul_assoc]
    | inv x _ hx =>
      obtain ⟨k, l, rfl⟩ := hx
      exact ⟨-k, -l, by rw [mul_inv_rev, zpow_neg, zpow_neg, ((c.zpow_zpow k l).inv_inv).eq]⟩
  · rintro ⟨k, l, rfl⟩
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) k)
      (zpow_mem (Subgroup.subset_closure (by simp)) l)

/-- If `a` and `b` move different points, then `⟨a, b⟩` has as many elements as the product of the orders
says. -/
theorem card_disjoint {α : Type*} (a b : Equiv.Perm α) (d : a.Disjoint b) :
    Nat.card (Subgroup.closure {a, b}) = orderOf a * orderOf b := by
  let f : Subgroup.zpowers a × Subgroup.zpowers b → Subgroup.closure ({a, b} : Set (Equiv.Perm α)) :=
    fun p => ⟨p.1 * p.2, mul_mem
      ((Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) p.1.2)
      ((Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) p.2.2)⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨_, k, rfl⟩, ⟨_, l, rfl⟩⟩ ⟨⟨_, m, rfl⟩, ⟨_, n, rfl⟩⟩ e
      have e : a ^ k * b ^ l = a ^ m * b ^ n := congrArg Subtype.val e
      have e' : a ^ (-m + k) = b ^ (n + -l) := by
        rw [zpow_add, zpow_add, zpow_neg, zpow_neg, inv_mul_eq_iff_eq_mul, ← mul_assoc,
          eq_mul_inv_iff_mul_eq, e]
      have dis := d.zpow_disjoint_zpow (-m + k) (n + -l)
      rw [← e', Equiv.Perm.disjoint_refl_iff] at dis
      have h1 : a ^ k = a ^ m := by
        rwa [zpow_add, zpow_neg, inv_mul_eq_one, eq_comm] at dis
      have h2 : b ^ l = b ^ n := by rw [h1] at e; exact mul_left_cancel e
      simp only [h1, h2]
    · rintro ⟨x, hx⟩
      obtain ⟨k, l, rfl⟩ := (mem_pair a b d.commute.eq x).mp hx
      exact ⟨⟨⟨_, k, rfl⟩, ⟨_, l, rfl⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers]

/-- A finite set of products `aᵏbˡ` that contains `e` and is closed under multiplication by `a`, `b` and
their inverses is `⟨a, b⟩`. -/
theorem closure_eq {G : Type*} [Group G] (a b : G) (F : Finset G) (one : 1 ∈ F)
    (cl : ∀ x ∈ F, a * x ∈ F ∧ b * x ∈ F ∧ a⁻¹ * x ∈ F ∧ b⁻¹ * x ∈ F)
    (words : ∀ x ∈ F, ∃ k l : Fin 4, x = a ^ (k : ℕ) * b ^ (l : ℕ)) :
    (Subgroup.closure {a, b} : Set G) = F := by
  ext x
  constructor
  · intro hx
    have : ∀ x ∈ Subgroup.closure ({a, b} : Set G), x ∈ F := fun x hx => by
      induction hx using Subgroup.closure_induction_left with
      | one => exact one
      | mul_left s hs y _ ih =>
        rcases hs with rfl | rfl
        exacts [(cl y ih).1, (cl y ih).2.1]
      | inv_mul_cancel s hs y _ ih =>
        rcases hs with rfl | rfl
        exacts [(cl y ih).2.2.1, (cl y ih).2.2.2]
    exact this x hx
  · intro hx
    obtain ⟨k, l, rfl⟩ := words x hx
    exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _)

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/commuting-cycles`, among the permutations of six points. The four subgroups have `4`, `6`, `9` and
`4` elements. In each row the two permutations commute, and the elements are the products `aᵏbˡ`, as for
any two elements that commute. Whenever `a` and `b` move different points, of any set, the number is the
product of the orders. In the last row the elements are `e`, `a`, `b` and `ab = (1 2)`, all different. -/
theorem commuting_cycles :
    (Nat.card (Subgroup.closure {(c[0, 1] : Equiv.Perm (Fin 6)), c[2, 3]}) = 4 ∧
      Nat.card (Subgroup.closure {(c[0, 1] : Equiv.Perm (Fin 6)), c[2, 3, 4]}) = 6 ∧
      Nat.card (Subgroup.closure {(c[0, 1, 2] : Equiv.Perm (Fin 6)), c[3, 4, 5]}) = 9 ∧
      Nat.card (Subgroup.closure {(c[0, 1] * c[2, 3] : Equiv.Perm (Fin 6)), c[2, 3]}) = 4) ∧
    (Commute (c[0, 1] : Equiv.Perm (Fin 6)) c[2, 3] ∧ Commute (c[0, 1] : Equiv.Perm (Fin 6)) c[2, 3, 4] ∧
      Commute (c[0, 1, 2] : Equiv.Perm (Fin 6)) c[3, 4, 5] ∧
      Commute (c[0, 1] * c[2, 3] : Equiv.Perm (Fin 6)) c[2, 3]) ∧
    (∀ (G : Type*) [Group G] (a b : G), a * b = b * a →
      ∀ x, x ∈ Subgroup.closure {a, b} ↔ ∃ k l : ℤ, x = a ^ k * b ^ l) ∧
    (∀ (α : Type*) (a b : Equiv.Perm α), a.Disjoint b →
      Nat.card (Subgroup.closure {a, b}) = orderOf a * orderOf b) ∧
    ((Subgroup.closure {(c[0, 1] * c[2, 3] : Equiv.Perm (Fin 6)), c[2, 3]} :
        Set (Equiv.Perm (Fin 6))) = {1, c[0, 1] * c[2, 3], c[2, 3], c[0, 1]} ∧
      (c[0, 1] * c[2, 3] * c[2, 3] : Equiv.Perm (Fin 6)) = c[0, 1]) := by
  have o2 : orderOf (c[0, 1] : Equiv.Perm (Fin 6)) = 2 := orderOf_eq_prime (by decide) (by decide)
  have o2' : orderOf (c[2, 3] : Equiv.Perm (Fin 6)) = 2 := orderOf_eq_prime (by decide) (by decide)
  have o3 : orderOf (c[2, 3, 4] : Equiv.Perm (Fin 6)) = 3 := orderOf_eq_prime (by decide) (by decide)
  have o3' : orderOf (c[0, 1, 2] : Equiv.Perm (Fin 6)) = 3 := orderOf_eq_prime (by decide) (by decide)
  have o3'' : orderOf (c[3, 4, 5] : Equiv.Perm (Fin 6)) = 3 := orderOf_eq_prime (by decide) (by decide)
  have d1 : (c[0, 1] : Equiv.Perm (Fin 6)).Disjoint c[2, 3] := by
    unfold Equiv.Perm.Disjoint; decide
  have d2 : (c[0, 1] : Equiv.Perm (Fin 6)).Disjoint c[2, 3, 4] := by
    unfold Equiv.Perm.Disjoint; decide
  have d3 : (c[0, 1, 2] : Equiv.Perm (Fin 6)).Disjoint c[3, 4, 5] := by
    unfold Equiv.Perm.Disjoint; decide
  have last := closure_eq (c[0, 1] * c[2, 3] : Equiv.Perm (Fin 6)) c[2, 3]
    {1, c[0, 1] * c[2, 3], c[2, 3], c[0, 1]} (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨d1.commute, d2.commute, d3.commute, by unfold Commute SemiconjBy; decide⟩,
    fun G _ a b => mem_pair a b, fun α a b => card_disjoint a b, by simpa using last, by decide⟩
  · rw [card_disjoint _ _ d1, o2, o2']
  · rw [card_disjoint _ _ d2, o2, o3]
  · rw [card_disjoint _ _ d3, o3', o3'']
  · rw [← SetLike.coe_sort_coe, last, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide +kernel

/-! ### When two factors are enough -/

/-- The join of `⟨a⟩` and `⟨b⟩`, when it is a finite set `F` of products `aᵏbˡ`. -/
theorem join_eq {G : Type*} [Group G] (a b : G) (F : Finset G)
    (h : (Subgroup.closure {a, b} : Set G) = F)
    (words : ∀ x ∈ F, ∃ k l : Fin 4, x = a ^ (k : ℕ) * b ^ (l : ℕ)) :
    ((Subgroup.zpowers a ⊔ Subgroup.zpowers b : Subgroup G) : Set G) = F ∧
    (Subgroup.zpowers a : Set G) * (Subgroup.zpowers b : Set G) = F := by
  have e : Subgroup.zpowers a ⊔ Subgroup.zpowers b = Subgroup.closure {a, b} := by
    rw [Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union,
      Set.singleton_union]
  have j : ((Subgroup.zpowers a ⊔ Subgroup.zpowers b : Subgroup G) : Set G) = F := by rw [e, h]
  refine ⟨j, Set.Subset.antisymm ?_ fun x hx => ?_⟩
  · rw [← j]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Subgroup.mul_mem_sup hx hy
  · obtain ⟨k, l, rfl⟩ := words x hx
    exact Set.mul_mem_mul (Subgroup.npow_mem_zpowers a k) (Subgroup.npow_mem_zpowers b l)

/-- The products `aᵏbˡ` with `k < m` and `l < n`. -/
def prods {G : Type*} [Group G] [DecidableEq G] (a b : G) (m n : ℕ) : Finset G :=
  (Finset.range m ×ˢ Finset.range n).image fun p => a ^ p.1 * b ^ p.2

/-- The subgroups `⟨(1 2 3)⟩` and `⟨(1 2)⟩` of the permutations of four points. -/
theorem second_row :
    ((Subgroup.zpowers c[0, 1, 2] ⊔ Subgroup.zpowers c[0, 1] : Subgroup Arr) : Set Arr) =
        prods (c[0, 1, 2] : Arr) c[0, 1] 3 2 ∧
      (Subgroup.zpowers (c[0, 1, 2] : Arr) : Set Arr) * (Subgroup.zpowers (c[0, 1] : Arr) : Set Arr) =
        prods (c[0, 1, 2] : Arr) c[0, 1] 3 2 :=
  join_eq _ _ _ (closure_eq _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/size-of-the-join`, among the permutations of four points. The joins have `4`, `6` and `4` elements.
In each row the join is the set of the products `hk`. The generators commute in the first and in the last
row, and not in the second; there the join consists of all permutations that fix `4`, which are the
permutations of `1, 2, 3`. -/
theorem size_of_the_join :
    (Nat.card (Subgroup.zpowers c[0, 1] ⊔ Subgroup.zpowers c[2, 3] : Subgroup Arr) = 4 ∧
      Nat.card (Subgroup.zpowers c[0, 1, 2] ⊔ Subgroup.zpowers c[0, 1] : Subgroup Arr) = 6 ∧
      Nat.card (Subgroup.zpowers (c[0, 1] * c[2, 3]) ⊔ Subgroup.zpowers (c[0, 2] * c[1, 3]) :
        Subgroup Arr) = 4) ∧
    ((Subgroup.zpowers (c[0, 1] : Arr) : Set Arr) * (Subgroup.zpowers (c[2, 3] : Arr) : Set Arr) =
        (Subgroup.zpowers c[0, 1] ⊔ Subgroup.zpowers c[2, 3] : Subgroup Arr) ∧
      (Subgroup.zpowers (c[0, 1, 2] : Arr) : Set Arr) * (Subgroup.zpowers (c[0, 1] : Arr) : Set Arr) =
        (Subgroup.zpowers c[0, 1, 2] ⊔ Subgroup.zpowers c[0, 1] : Subgroup Arr) ∧
      (Subgroup.zpowers (c[0, 1] * c[2, 3] : Arr) : Set Arr) *
          (Subgroup.zpowers (c[0, 2] * c[1, 3] : Arr) : Set Arr) =
        (Subgroup.zpowers (c[0, 1] * c[2, 3]) ⊔ Subgroup.zpowers (c[0, 2] * c[1, 3]) :
          Subgroup Arr)) ∧
    (Commute (c[0, 1] : Arr) c[2, 3] ∧ ¬ Commute (c[0, 1, 2] : Arr) c[0, 1] ∧
      Commute (c[0, 1] * c[2, 3] : Arr) (c[0, 2] * c[1, 3])) ∧
    ((Subgroup.zpowers c[0, 1, 2] ⊔ Subgroup.zpowers c[0, 1] : Subgroup Arr) : Set Arr) =
      {g | g 3 = 3} := by
  have r1 := join_eq (c[0, 1] : Arr) c[2, 3] (prods c[0, 1] c[2, 3] 2 2)
    (closure_eq _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have r2 := second_row
  have r3 := join_eq (c[0, 1] * c[2, 3] : Arr) (c[0, 2] * c[1, 3])
    (prods (c[0, 1] * c[2, 3]) (c[0, 2] * c[1, 3]) 2 2)
    (closure_eq _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have num : ∀ (L : Subgroup Arr) (F : Finset Arr), (L : Set Arr) = F → Nat.card L = F.card :=
    fun L F h => by rw [← SetLike.coe_sort_coe, h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨r1.2.trans r1.1.symm, r2.2.trans r2.1.symm, r3.2.trans r3.1.symm⟩, ?_, ?_⟩
  · rw [num _ _ r1.1]; decide +kernel
  · rw [num _ _ r2.1]; decide +kernel
  · rw [num _ _ r3.1]; decide +kernel
  · unfold Commute SemiconjBy; decide
  · rw [r2.1]
    have : ∀ g : Arr, g ∈ prods (c[0, 1, 2] : Arr) c[0, 1] 3 2 ↔ g 3 = 3 := by decide +kernel
    ext g; exact this g

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/order-of-factors`. In every group: if every `kh` is some `h'k'`, then every element of the join of
`H` and `K` is a product `hk`. The step of the explanation is the second part. The elements need not
commute: `⟨(1 2 3)⟩` and `⟨(1 2)⟩` satisfy the condition, and `(1 2 3)` and `(1 2)` do not commute. -/
theorem order_of_factors :
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (∀ k ∈ K, ∀ h ∈ H, ∃ h' ∈ H, ∃ k' ∈ K, k * h = h' * k') →
      ∀ x ∈ H ⊔ K, ∃ h ∈ H, ∃ k ∈ K, x = h * k) ∧
    (∀ (G : Type*) [Group G] (h₁ k₁ h₂ k₂ h' k' : G), k₁ * h₂ = h' * k' →
      h₁ * k₁ * h₂ * k₂ = (h₁ * h') * (k' * k₂)) ∧
    (∃ H K : Subgroup Arr, (∀ k ∈ K, ∀ h ∈ H, ∃ h' ∈ H, ∃ k' ∈ K, k * h = h' * k') ∧
      ¬ ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) := by
  refine ⟨fun G _ H K flip => ?_, fun G _ h₁ k₁ h₂ k₂ h' k' e => ?_, Subgroup.zpowers c[0, 1, 2],
    Subgroup.zpowers c[0, 1], fun k hk h hh => ?_, fun c => ?_⟩
  · let L : Subgroup G :=
      { carrier := {x | ∃ h ∈ H, ∃ k ∈ K, x = h * k}
        one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
          obtain ⟨h', hh', k', hk', e⟩ := flip k₁ hk₁ h₂ hh₂
          exact ⟨_, mul_mem hh₁ hh', _, mul_mem hk' hk₂, by
            rw [← mul_assoc (h₁ * k₁), mul_assoc h₁ k₁, e]; simp only [mul_assoc]⟩
        inv_mem' := by
          rintro _ ⟨h, hh, k, hk, rfl⟩
          obtain ⟨h', hh', k', hk', e⟩ := flip k⁻¹ (inv_mem hk) h⁻¹ (inv_mem hh)
          exact ⟨h', hh', k', hk', by rw [mul_inv_rev, e]⟩ }
    have : H ⊔ K ≤ L := sup_le (fun h hh => ⟨h, hh, 1, one_mem _, by simp⟩)
      fun k hk => ⟨1, one_mem _, k, hk, by simp⟩
    exact fun x hx => this hx
  · rw [mul_assoc h₁, e]; simp only [mul_assoc]
  · have m : k * h ∈ (Subgroup.zpowers c[0, 1, 2] ⊔ Subgroup.zpowers c[0, 1] : Subgroup Arr) :=
      mul_mem ((le_sup_right : Subgroup.zpowers (c[0, 1] : Arr) ≤ _) hk)
        ((le_sup_left : Subgroup.zpowers (c[0, 1, 2] : Arr) ≤ _) hh)
    rw [← SetLike.mem_coe, second_row.1, ← second_row.2] at m
    obtain ⟨h', hh', k', hk', e⟩ := m
    exact ⟨h', hh', k', hk', e.symm⟩
  · exact absurd (c _ (Subgroup.mem_zpowers _) _ (Subgroup.mem_zpowers _)) (by decide)

/-! ### A finite part -/

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/sets-that-generate-z`. The primes, `6, 10, 15`, and the multiples of `3` with `10` generate `ℤ`.
The even numbers generate only the even numbers, and `6, 9, 12, …` only the multiples of `3`, so neither
generates `ℤ`. -/
theorem sets_that_generate_z :
    (AddSubgroup.closure {n : ℤ | ∃ p : ℕ, p.Prime ∧ n = p} = ⊤ ∧
      AddSubgroup.closure {n : ℤ | 2 ∣ n} ≠ ⊤ ∧
      AddSubgroup.closure ({6, 10, 15} : Set ℤ) = ⊤ ∧
      AddSubgroup.closure ({n : ℤ | 3 ∣ n} ∪ {10}) = ⊤ ∧
      AddSubgroup.closure {n : ℤ | ∃ k : ℕ, n = 6 + 3 * k} ≠ ⊤) ∧
    (∀ x : ℤ, (x ∈ AddSubgroup.closure {n : ℤ | 2 ∣ n} ↔ 2 ∣ x) ∧
      (x ∈ AddSubgroup.closure {n : ℤ | ∃ k : ℕ, n = 6 + 3 * k} ↔ 3 ∣ x)) ∧
    ((3 : ℤ) - 2 = 1 ∧ (6 : ℤ) + 10 - 15 = 1 ∧ (10 : ℤ) - 9 = 1) := by
  have top : ∀ S : Set ℤ, (1 : ℤ) ∈ AddSubgroup.closure S → AddSubgroup.closure S = ⊤ := fun S h =>
    (AddSubgroup.eq_top_iff' _).mpr fun x =>
      (multiples S 1 (fun s _ => one_dvd s) h x).mpr (one_dvd x)
  have two := multiples {n : ℤ | 2 ∣ n} 2 (fun _ h => h) (AddSubgroup.subset_closure (dvd_refl 2))
  have three := multiples {n : ℤ | ∃ k : ℕ, n = 6 + 3 * k} 3
    (by rintro _ ⟨k, rfl⟩; omega) (by
      have h : (9 : ℤ) - 6 ∈ AddSubgroup.closure {n : ℤ | ∃ k : ℕ, n = 6 + 3 * k} :=
        sub_mem (AddSubgroup.subset_closure ⟨1, by norm_num⟩)
          (AddSubgroup.subset_closure ⟨0, by norm_num⟩)
      exact h)
  refine ⟨⟨top _ ?_, fun h => ?_, top _ ?_, top _ ?_, fun h => ?_⟩, fun x => ⟨two x, three x⟩,
    by norm_num⟩
  · have h : (3 : ℤ) - 2 ∈ AddSubgroup.closure {n : ℤ | ∃ p : ℕ, p.Prime ∧ n = p} :=
      sub_mem (AddSubgroup.subset_closure ⟨3, Nat.prime_three, rfl⟩)
        (AddSubgroup.subset_closure ⟨2, Nat.prime_two, rfl⟩)
    exact h
  · exact absurd ((two 1).mp (h ▸ AddSubgroup.mem_top _)) (by norm_num)
  · have h : (6 : ℤ) + 10 - 15 ∈ AddSubgroup.closure ({6, 10, 15} : Set ℤ) :=
      sub_mem (add_mem (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp)))
        (AddSubgroup.subset_closure (by simp))
    exact h
  · have h : (10 : ℤ) - 9 ∈ AddSubgroup.closure ({n : ℤ | 3 ∣ n} ∪ {10}) :=
      sub_mem (AddSubgroup.subset_closure (Or.inr rfl))
        (AddSubgroup.subset_closure (Or.inl ⟨3, by norm_num⟩))
    exact h
  · exact absurd ((three 1).mp (h ▸ AddSubgroup.mem_top _)) (by norm_num)

/-- The value of a word. A factor `(x, true)` stands for `x`, and `(x, false)` for `x⁻¹`. -/
def value {G : Type*} [Group G] (w : List (G × Bool)) : G :=
  (w.map fun f => if f.2 then f.1 else f.1⁻¹).prod

/-- `x` occurs in the word `w`, itself or as its inverse. -/
def Occurs {G : Type*} (x : G) (w : List (G × Bool)) : Prop := ∃ f ∈ w, f.1 = x

/-- `w` is a word in elements of `X` with the value `g`. -/
def IsWord {G : Type*} [Group G] (X : Set G) (w : List (G × Bool)) (g : G) : Prop :=
  (∀ x, Occurs x w → x ∈ X) ∧ value w = g

/-- Every element of `⟨X⟩` is the value of a word in elements of `X`. -/
theorem exists_word {G : Type*} [Group G] (X : Set G) (g : G) (hg : g ∈ Subgroup.closure X) :
    ∃ w, IsWord X w g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], by rintro x ⟨f, hf, _⟩; simp at hf, rfl⟩
  | mul_left s hs y _ ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    refine ⟨(s, true) :: w, ?_, by simp [value]⟩
    rintro x ⟨f, hf, rfl⟩
    rcases List.mem_cons.mp hf with rfl | hf
    exacts [hs, hw _ ⟨f, hf, rfl⟩]
  | inv_mul_cancel s hs y _ ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    refine ⟨(s, false) :: w, ?_, by simp [value]⟩
    rintro x ⟨f, hf, rfl⟩
    rcases List.mem_cons.mp hf with rfl | hf
    exacts [hs, hw _ ⟨f, hf, rfl⟩]

/-- The value of a word lies in every subgroup that contains the elements that occur. -/
theorem value_mem {G : Type*} [Group G] (H : Subgroup G) (w : List (G × Bool))
    (h : ∀ x, Occurs x w → x ∈ H) : value w ∈ H := by
  refine Subgroup.list_prod_mem _ fun y hy => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
  have := h f.1 ⟨f, hf, rfl⟩
  split_ifs
  exacts [this, inv_mem this]

/-- `dev.grp.foundations.generated-subgroup.what-you-can-reach/as-many-as-before`. Let `g₁, …, gₙ` generate `G`, and let `X` generate `G`.
First line: each `gᵢ` is a word in elements of `X`.
Second line: if `X` is not empty, the `xᵢ` can be chosen as the line says. (If `X` is empty and `n ≥ 1`,
they cannot; then `G` is trivial.)
Fourth line: it follows from the third.
At the end of the explanation: all the elements that occur in the words generate `G`.
The third line does not follow, and the claim is false: in `ℤ`, written here as `Multiplicative ℤ`, the
number `1` generates and so does `X = {2, 3}`, with `1 = 3 - 2`; but for every word for `1` and every
choice of `x₁` in `X`, the subgroup `⟨x₁⟩` does not contain `1`, and no single element of `X` generates. -/
theorem as_many_as_before :
    (∀ (G : Type*) [Group G] (n : ℕ) (g : Fin n → G) (X : Set G),
      Subgroup.closure (Set.range g) = ⊤ → Subgroup.closure X = ⊤ →
      (∃ w : Fin n → List (G × Bool), ∀ i, IsWord X (w i) (g i)) ∧
      (∀ w : Fin n → List (G × Bool), (∀ i, IsWord X (w i) (g i)) →
        (X.Nonempty → ∃ x : Fin n → G, ∀ i, x i ∈ X ∧ (w i ≠ [] → Occurs (x i) (w i))) ∧
        Subgroup.closure {y | ∃ i, Occurs y (w i)} = ⊤) ∧
      (∀ x : Fin n → G, (∀ i, g i ∈ Subgroup.closure (Set.range x)) →
        Subgroup.closure (Set.range x) = ⊤) ∧
      (X = ∅ → 0 < n → (¬ ∃ x : Fin n → G, ∀ i, x i ∈ X) ∧ ∀ y : G, y = 1)) ∧
    (∃ (g : Fin 1 → Multiplicative ℤ) (X : Set (Multiplicative ℤ)),
      g 0 = .ofAdd 1 ∧ X = {.ofAdd 2, .ofAdd 3} ∧
      Subgroup.closure (Set.range g) = ⊤ ∧ Subgroup.closure X = ⊤ ∧
      (∃ w, IsWord X w (g 0) ∧ w = [(.ofAdd 3, true), (.ofAdd 2, false)]) ∧
      (∀ x : Fin 1 → Multiplicative ℤ, (∀ i, x i ∈ X) →
        g 0 ∉ Subgroup.closure (Set.range x) ∧ Subgroup.closure (Set.range x) ≠ ⊤)) := by
  constructor
  · intro G _ n g X hg hX
    have gen : ∀ H : Subgroup G, (∀ i, g i ∈ H) → H = ⊤ := fun H h => by
      rw [eq_top_iff, ← hg, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩; exact h i
    refine ⟨?_, fun w hw => ⟨fun ⟨x₀, h₀⟩ => ?_, gen _ fun i => ?_⟩, fun x h => gen _ h,
      fun e hn => ⟨?_, fun y => ?_⟩⟩
    · choose w hw using fun i => exists_word X (g i) (hX ▸ Subgroup.mem_top _)
      exact ⟨w, hw⟩
    · have : ∀ i, ∃ x, x ∈ X ∧ (w i ≠ [] → Occurs x (w i)) := fun i => by
        by_cases h : w i = []
        · exact ⟨x₀, h₀, fun h' => absurd h h'⟩
        · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ h
          exact ⟨f.1, (hw i).1 _ ⟨f, hf, rfl⟩, fun _ => ⟨f, hf, rfl⟩⟩
      choose x hx using this
      exact ⟨x, hx⟩
    · rw [← (hw i).2]
      exact value_mem _ _ fun y hy => Subgroup.subset_closure ⟨i, hy⟩
    · rintro ⟨x, hx⟩
      have := hx ⟨0, hn⟩
      rw [e] at this
      exact this
    · have : y ∈ Subgroup.closure X := hX ▸ Subgroup.mem_top y
      rwa [e, Subgroup.closure_empty, Subgroup.mem_bot] at this
  · have top : ∀ H : Subgroup (Multiplicative ℤ), Multiplicative.ofAdd 1 ∈ H → H = ⊤ := fun H h =>
      (Subgroup.eq_top_iff' H).mpr fun x => by
        have := H.zpow_mem h x.toAdd
        rwa [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] at this
    have word : IsWord ({.ofAdd 2, .ofAdd 3} : Set (Multiplicative ℤ))
        [(.ofAdd 3, true), (.ofAdd 2, false)] (.ofAdd 1) := by
      refine ⟨?_, by simp only [value]; decide⟩
      rintro x ⟨f, hf, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp
    have no : ∀ x : Fin 1 → Multiplicative ℤ,
        (∀ i, x i ∈ ({.ofAdd 2, .ofAdd 3} : Set (Multiplicative ℤ))) →
        Multiplicative.ofAdd 1 ∉ Subgroup.closure (Set.range x) := by
      intro x hx h
      rw [Set.range_unique, ← Subgroup.zpowers_eq_closure] at h
      obtain ⟨k, hk⟩ := h
      have hk : k * (x default).toAdd = 1 := congrArg Multiplicative.toAdd hk
      rcases hx default with e | e
      · rw [e, toAdd_ofAdd] at hk; omega
      · rw [Set.mem_singleton_iff.mp e, toAdd_ofAdd] at hk; omega
    refine ⟨fun _ => .ofAdd 1, _, rfl, rfl, top _ (Subgroup.subset_closure ⟨0, rfl⟩), top _ ?_,
      ⟨_, word, rfl⟩, fun x hx => ⟨no x hx, fun h => no x hx (h ▸ Subgroup.mem_top _)⟩⟩
    rw [← word.2]
    exact value_mem _ _ fun y hy => Subgroup.subset_closure (word.1 y hy)

end Arche.Drills.Items.WhatYouCanReach
