import Arche.Lessons.Algorithms.Comparisons

namespace Arche.Lessons.Algorithms.Extremes

open Comparisons Prog

/-! ### The method of (a) -/
section Algorithm
variable {ι : Type}

/-- Compare the numbers in pairs; the larger ones and the smaller ones. -/
def pairs : List ι → Prog ι (List ι × List ι)
  | x :: y :: l => do
    let o ← comp x y
    let r ← pairs l
    return if o = .lt then (y :: r.1, x :: r.2) else (x :: r.1, y :: r.2)
  | _ => pure ([], [])

/-- Look for the largest number, where `x` is the largest so far. -/
def largest (x : ι) : List ι → Prog ι ι
  | [] => pure x
  | y :: l => do if (← comp x y) = .lt then largest y l else largest x l

/-- Look for the smallest number, where `x` is the smallest so far. -/
def smallest (x : ι) : List ι → Prog ι ι
  | [] => pure x
  | y :: l => do if (← comp x y) = .lt then smallest x l else smallest y l

/-- First the pairs, then the largest of the larger ones and the smallest of the smaller ones.
(The default `d` is returned for the empty list.) -/
def both (d : ι) (l : List ι) : Prog ι (ι × ι) := do
  match ← pairs l with
  | (x :: L, y :: S) => return (← largest x L, ← smallest y S)
  | _ => return (d, d)

end Algorithm

/-- The program finds the positions of the largest and of the smallest of `n` different numbers. -/
def Finds {n : ℕ} (P : Prog (Fin n) (Fin n × Fin n)) : Prop :=
  ∀ a : Fin n → ℝ, Function.Injective a →
    (∀ i, a i ≤ a (P.result a).1) ∧ ∀ i, a (P.result a).2 ≤ a i

section Upper
variable {ι : Type} (a : ι → ℝ)

/-- The largest number is the larger one in its pair, and the smallest the smaller one. -/
theorem pairs_spec (m : ℕ) (l : List ι) (hl : l.length = 2 * m) :
    (pairs l).cost a = m ∧ ((pairs l).result a).1.length = m ∧
    ((pairs l).result a).2.length = m ∧
    (∀ i ∈ l, ∃ j ∈ ((pairs l).result a).1, a i ≤ a j) ∧
    ∀ i ∈ l, ∃ j ∈ ((pairs l).result a).2, a j ≤ a i := by
  induction m generalizing l with
  | zero => obtain rfl := List.length_eq_zero_iff.mp hl; simp [pairs]
  | succ m ih =>
    match l, hl with
    | x :: y :: l, hl =>
      obtain ⟨c, l1, l2, u, v⟩ := ih l (by simp at hl; omega)
      simp only [pairs, cost_bind, result_bind, cost_comp, result_comp, cost_pure, result_pure, c]
      refine ⟨by omega, ?_⟩
      by_cases h : a x < a y
      · simp only [compare_lt_iff_lt, h, ↓reduceIte]
        refine ⟨by simp [l1], by simp [l2], fun i hi => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨y, by simp, h.le⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨i, by simp, le_rfl⟩
          · obtain ⟨j, j1, j2⟩ := u i hi; exact ⟨j, List.mem_cons_of_mem _ j1, j2⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨i, by simp, le_rfl⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨x, by simp, h.le⟩
          · obtain ⟨j, j1, j2⟩ := v i hi; exact ⟨j, List.mem_cons_of_mem _ j1, j2⟩
      · simp only [compare_lt_iff_lt, h, ↓reduceIte]
        have h := not_lt.mp h
        refine ⟨by simp [l1], by simp [l2], fun i hi => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨i, by simp, le_rfl⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨x, by simp, h⟩
          · obtain ⟨j, j1, j2⟩ := u i hi; exact ⟨j, List.mem_cons_of_mem _ j1, j2⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨y, by simp, h⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨i, by simp, le_rfl⟩
          · obtain ⟨j, j1, j2⟩ := v i hi; exact ⟨j, List.mem_cons_of_mem _ j1, j2⟩

theorem largest_spec (x : ι) (l : List ι) : (largest x l).cost a = l.length ∧
    ∀ i ∈ x :: l, a i ≤ a ((largest x l).result a) := by
  induction l generalizing x with
  | nil => simp [largest]
  | cons y l ih =>
    simp only [largest, cost_bind, result_bind, cost_comp, result_comp]
    by_cases h : a x < a y
    · obtain ⟨c, u⟩ := ih y
      simp only [compare_lt_iff_lt, h, ↓reduceIte]
      refine ⟨by simp [c]; omega, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h.le.trans (u y (by simp))
      · exact u i hi
    · obtain ⟨c, u⟩ := ih x
      simp only [compare_lt_iff_lt, h, ↓reduceIte]
      refine ⟨by simp [c]; omega, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact u i (by simp)
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (not_lt.mp h).trans (u x (by simp))
      · exact u i (List.mem_cons_of_mem _ hi)

theorem smallest_spec (x : ι) (l : List ι) : (smallest x l).cost a = l.length ∧
    ∀ i ∈ x :: l, a ((smallest x l).result a) ≤ a i := by
  induction l generalizing x with
  | nil => simp [smallest]
  | cons y l ih =>
    simp only [smallest, cost_bind, result_bind, cost_comp, result_comp]
    by_cases h : a x < a y
    · obtain ⟨c, u⟩ := ih x
      simp only [compare_lt_iff_lt, h, ↓reduceIte]
      refine ⟨by simp [c]; omega, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact u i (by simp)
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (u x (by simp)).trans h.le
      · exact u i (List.mem_cons_of_mem _ hi)
    · obtain ⟨c, u⟩ := ih y
      simp only [compare_lt_iff_lt, h, ↓reduceIte]
      refine ⟨by simp [c]; omega, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (u y (by simp)).trans (not_lt.mp h)
      · exact u i hi

/-- Step 1. The method is correct and makes `m + 2 (m - 1)` comparisons. -/
theorem both_spec (d : ι) (m : ℕ) (hm : 1 ≤ m) (l : List ι) (hl : l.length = 2 * m) :
    (both d l).cost a = m + (m - 1) + (m - 1) ∧ (∀ i ∈ l, a i ≤ a ((both d l).result a).1) ∧
      ∀ i ∈ l, a ((both d l).result a).2 ≤ a i := by
  obtain ⟨c, l1, l2, u, v⟩ := pairs_spec a m l hl
  simp only [both, cost_bind, result_bind, c]
  rcases h : (pairs l).result a with ⟨_ | ⟨x, L⟩, _ | ⟨y, S⟩⟩ <;> rw [h] at l1 l2 u v
  · simp at l1; omega
  · simp at l1; omega
  · simp at l2; omega
  obtain ⟨c1, u1⟩ := largest_spec a x L
  obtain ⟨c2, v2⟩ := smallest_spec a y S
  simp only [List.length_cons] at l1 l2
  simp only [cost_bind, result_bind, cost_pure, result_pure, c1, c2]
  refine ⟨by omega, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨j, j1, j2⟩ := u i hi; exact j2.trans (u1 j j1)
  · obtain ⟨j, j1, j2⟩ := v i hi; exact (v2 j j1).trans j2

end Upper

/-! ### The opponent -/
section Lower
variable {n : ℕ}

/-- The answers so far: `(x, y)` stands for the answer that `x` is smaller than `y`. -/
abbrev Answers (n : ℕ) := Finset (Fin n × Fin n)

/-- The numbers agree with all answers so far. -/
def Agree (C : Answers n) (a : Fin n → ℝ) : Prop := ∀ q ∈ C, a q.1 < a q.2

/-- The numbers with the mark `-`: they were the smaller one in some comparison. -/
def minus (C : Answers n) : Finset (Fin n) := C.image Prod.fst
/-- The numbers with the mark `+`: they were the larger one in some comparison. -/
def plus (C : Answers n) : Finset (Fin n) := C.image Prod.snd

/-- A number without the mark `-` may be increased until it is the largest of all. -/
theorem raise (C : Answers n) (a : Fin n → ℝ) (ha : Function.Injective a) (hC : Agree C a)
    (x : Fin n) (hx : x ∉ minus C) :
    ∃ b : Fin n → ℝ, Function.Injective b ∧ Agree C b ∧ ∀ y, y ≠ x → b y < b x := by
  obtain ⟨M, hM⟩ := (Set.finite_range a).bddAbove
  have big : ∀ y, a y < M + 1 := fun y => by linarith [hM ⟨y, rfl⟩]
  have top : ∀ y, y ≠ x → Function.update a x (M + 1) y < Function.update a x (M + 1) x := by
    intro y hy
    rw [Function.update_self, Function.update_of_ne hy]; exact big y
  refine ⟨Function.update a x (M + 1), fun i j h => ?_, fun q hq => ?_, top⟩
  · by_contra e
    by_cases i1 : i = x
    · subst i1; exact (top j (Ne.symm e)).ne' h
    · by_cases j1 : j = x
      · subst j1; exact (top i e).ne h
      · rw [Function.update_of_ne i1, Function.update_of_ne j1] at h; exact e (ha h)
  · have q1 : q.1 ≠ x := fun e => hx (e ▸ Finset.mem_image_of_mem _ hq)
    by_cases q2 : q.2 = x
    · rw [q2]; exact top _ q1
    · rw [Function.update_of_ne q1, Function.update_of_ne q2]; exact hC q hq

/-- A number without the mark `+` may be decreased until it is the smallest of all. -/
theorem lower (C : Answers n) (a : Fin n → ℝ) (ha : Function.Injective a) (hC : Agree C a)
    (x : Fin n) (hx : x ∉ plus C) :
    ∃ b : Fin n → ℝ, Function.Injective b ∧ Agree C b ∧ ∀ y, y ≠ x → b x < b y := by
  obtain ⟨M, hM⟩ := (Set.finite_range a).bddBelow
  have big : ∀ y, M - 1 < a y := fun y => by linarith [hM ⟨y, rfl⟩]
  have top : ∀ y, y ≠ x → Function.update a x (M - 1) x < Function.update a x (M - 1) y := by
    intro y hy
    rw [Function.update_self, Function.update_of_ne hy]; exact big y
  refine ⟨Function.update a x (M - 1), fun i j h => ?_, fun q hq => ?_, top⟩
  · by_contra e
    by_cases i1 : i = x
    · subst i1; exact (top j (Ne.symm e)).ne h
    · by_cases j1 : j = x
      · subst j1; exact (top i e).ne' h
      · rw [Function.update_of_ne i1, Function.update_of_ne j1] at h; exact e (ha h)
  · have q1 : q.2 ≠ x := fun e => hx (e ▸ Finset.mem_image_of_mem _ hq)
    by_cases q2 : q.1 = x
    · rw [q2]; exact top _ q1
    · rw [Function.update_of_ne q1, Function.update_of_ne q2]; exact hC q hq

/-- The program is correct for all inputs that agree with the answers so far. -/
def FindsAfter (C : Answers n) (P : Prog (Fin n) (Fin n × Fin n)) : Prop :=
  ∀ a : Fin n → ℝ, Function.Injective a → Agree C a →
    (∀ i, a i ≤ a (P.result a).1) ∧ ∀ i, a (P.result a).2 ≤ a i

/-- The number of marks. -/
def marks (C : Answers n) : ℕ := (minus C).card + (plus C).card
/-- The numbers without marks. -/
def fresh (C : Answers n) : Finset (Fin n) := (minus C ∪ plus C)ᶜ

/-- Step 2. In the end all numbers but one have the mark `-` and all but one the mark `+`. -/
theorem marks_end (C : Answers n) (a : Fin n → ℝ) (ha : Function.Injective a) (hC : Agree C a)
    (r : Fin n × Fin n) (h : FindsAfter C (.done r)) : 2 * (n - 1) ≤ marks C := by
  have h1 : Finset.univ.erase r.1 ⊆ minus C := by
    intro x hx
    by_contra m
    obtain ⟨b, b1, b2, b3⟩ := raise C a ha hC x m
    exact ((h b b1 b2).1 x).not_gt (b3 r.1 (Finset.ne_of_mem_erase hx).symm)
  have h2 : Finset.univ.erase r.2 ⊆ plus C := by
    intro x hx
    by_contra m
    obtain ⟨b, b1, b2, b3⟩ := lower C a ha hC x m
    exact ((h b b1 b2).2 x).not_gt (b3 r.2 (Finset.ne_of_mem_erase hx).symm)
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at c1 c2
  unfold marks
  omega

theorem minus_insert (C : Answers n) (x y : Fin n) :
    minus (insert (x, y) C) = insert x (minus C) := Finset.image_insert ..
theorem plus_insert (C : Answers n) (x y : Fin n) :
    plus (insert (x, y) C) = insert y (plus C) := Finset.image_insert ..

/-- Any answer gives at most two new marks. -/
theorem marks_two (C : Answers n) (x y : Fin n) : marks (insert (x, y) C) ≤ marks C + 2 := by
  have := Finset.card_insert_le x (minus C)
  have := Finset.card_insert_le y (plus C)
  unfold marks; rw [minus_insert, plus_insert]; omega

theorem marks_one (C : Answers n) (x y : Fin n) (h : x ∈ minus C ∨ y ∈ plus C) :
    marks (insert (x, y) C) ≤ marks C + 1 := by
  have := Finset.card_insert_le x (minus C)
  have := Finset.card_insert_le y (plus C)
  unfold marks; rw [minus_insert, plus_insert]
  rcases h with h | h <;> rw [Finset.insert_eq_of_mem h] <;> omega

theorem fresh_le (C : Answers n) (x y : Fin n) :
    (fresh (insert (x, y) C)).card ≤ (fresh C).card := by
  refine Finset.card_le_card (Finset.compl_subset_compl.mpr ?_)
  rw [minus_insert, plus_insert]
  exact Finset.union_subset_union (Finset.subset_insert ..) (Finset.subset_insert ..)

/-- After a comparison of two numbers without marks both have marks. -/
theorem fresh_two (C : Answers n) (x y : Fin n) (h : x ≠ y) (hx : x ∈ fresh C)
    (hy : y ∈ fresh C) : (fresh (insert (x, y) C)).card + 2 ≤ (fresh C).card := by
  have s : fresh (insert (x, y) C) ⊆ ((fresh C).erase x).erase y := by
    intro z hz
    simp only [fresh, minus_insert, plus_insert, Finset.mem_compl, Finset.mem_union,
      Finset.mem_insert, Finset.mem_erase] at hz ⊢
    tauto
  have c := Finset.card_le_card s
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.symm, hy⟩),
    Finset.card_erase_of_mem hx] at c
  have : 1 < (fresh C).card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, h⟩
  omega

/-- Step 3. If `x` or `y` has a mark, the opponent has numbers in mind, in agreement with all
answers, for which the comparison of `x` and `y` gives at most one new mark. -/
theorem opponent (C : Answers n) (a : Fin n → ℝ) (ha : Function.Injective a) (hC : Agree C a)
    (x y : Fin n) (h : x ≠ y) (m : x ∉ fresh C ∨ y ∉ fresh C) :
    ∃ b : Fin n → ℝ, Function.Injective b ∧ Agree C b ∧
      (b x < b y → marks (insert (x, y) C) ≤ marks C + 1) ∧
      (b y < b x → marks (insert (y, x) C) ≤ marks C + 1) := by
  have half : ∀ x y : Fin n, x ≠ y → x ∉ fresh C → ∃ b : Fin n → ℝ, Function.Injective b ∧
      Agree C b ∧ (b x < b y → marks (insert (x, y) C) ≤ marks C + 1) ∧
      (b y < b x → marks (insert (y, x) C) ≤ marks C + 1) := by
    intro x y h m
    have m : x ∈ minus C ∨ x ∈ plus C := by simpa [fresh, or_iff_not_imp_left] using m
    by_cases p : x ∈ plus C
    · by_cases q : x ∈ minus C
      -- both marks: `x` can get no new one
      · exact ⟨a, ha, hC, fun _ => marks_one C x y (.inl q), fun _ => marks_one C y x (.inr p)⟩
      -- only `+`: make `x` larger
      · obtain ⟨b, b1, b2, b3⟩ := raise C a ha hC x q
        exact ⟨b, b1, b2, fun l => absurd l (b3 y h.symm).not_gt,
          fun _ => marks_one C y x (.inr p)⟩
    -- only `-`: make `x` smaller
    · obtain ⟨b, b1, b2, b3⟩ := lower C a ha hC x p
      exact ⟨b, b1, b2, fun _ => marks_one C x y (.inl (m.resolve_right p)),
        fun l => absurd l (b3 y h.symm).not_gt⟩
  rcases m with m | m
  · exact half x y h m
  · obtain ⟨b, b1, b2, b3, b4⟩ := half y x h.symm m
    exact ⟨b, b1, b2, b4, b3⟩

/-- Step 4. Against the opponent, the marks in the end are at most the marks now, one for each
comparison, and one more for each of the `u` comparisons of two numbers without marks. -/
theorem count (P : Prog (Fin n) (Fin n × Fin n)) (C : Answers n) (a : Fin n → ℝ)
    (ha : Function.Injective a) (hC : Agree C a) (h : FindsAfter C P) :
    ∃ (b : Fin n → ℝ) (u : ℕ), Function.Injective b ∧ Agree C b ∧
      2 * (n - 1) ≤ marks C + P.cost b + u ∧ 2 * u ≤ (fresh C).card := by
  induction P generalizing C a with
  | done r => exact ⟨a, 0, ha, hC, by simpa using (marks_end C a ha hC r h).trans (by omega),
      by omega⟩
  | ask x y k ih =>
    have co : ∀ b : Fin n → ℝ, (ask x y k).cost b = (k (compare (b x) (b y))).cost b + 1 :=
      fun _ => rfl
    have re : ∀ b : Fin n → ℝ, (ask x y k).result b = (k (compare (b x) (b y))).result b :=
      fun _ => rfl
    have sub : ∀ (q : Fin n × Fin n) (b : Fin n → ℝ), Agree (insert q C) b →
        b q.1 < b q.2 ∧ Agree C b := fun q b hb =>
      ⟨hb q (Finset.mem_insert_self ..), fun p hp => hb p (Finset.mem_insert_of_mem hp)⟩
    by_cases e : x = y
    -- a number compared with itself teaches nothing
    · subst e
      have eq : ∀ b : Fin n → ℝ, compare (b x) (b x) = .eq := fun b => compare_eq_iff_eq.mpr rfl
      obtain ⟨b, u, b1, b2, b3, b4⟩ := ih .eq C a ha hC fun b b1 b2 => by
        have := h b b1 b2
        rwa [re, eq] at this
      exact ⟨b, u, b1, b2, by rw [co, eq]; omega, b4⟩
    -- the rest of the program after the answer that `x` or that `y` is smaller
    have goL : ∀ b : Fin n → ℝ, Function.Injective b → Agree C b → b x < b y →
        ∃ (c : Fin n → ℝ) (u : ℕ), Function.Injective c ∧ Agree C c ∧
          2 * (n - 1) ≤ marks (insert (x, y) C) + ((ask x y k).cost c - 1) + u ∧
          1 ≤ (ask x y k).cost c ∧ 2 * u ≤ (fresh (insert (x, y) C)).card := by
      intro b b1 b2 l
      obtain ⟨c, u, c1, c2, c3, c4⟩ := ih .lt (insert (x, y) C) b b1
        (fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact l
          · exact b2 q hq)
        fun c c1 c2 => by
          obtain ⟨s, t⟩ := sub _ c c2
          have := h c c1 t
          rwa [re, compare_lt_iff_lt.mpr s] at this
      obtain ⟨s, t⟩ := sub _ c c2
      exact ⟨c, u, c1, t, by rw [co, compare_lt_iff_lt.mpr s]; simpa using c3,
        by rw [co]; omega, c4⟩
    have goG : ∀ b : Fin n → ℝ, Function.Injective b → Agree C b → b y < b x →
        ∃ (c : Fin n → ℝ) (u : ℕ), Function.Injective c ∧ Agree C c ∧
          2 * (n - 1) ≤ marks (insert (y, x) C) + ((ask x y k).cost c - 1) + u ∧
          1 ≤ (ask x y k).cost c ∧ 2 * u ≤ (fresh (insert (y, x) C)).card := by
      intro b b1 b2 l
      obtain ⟨c, u, c1, c2, c3, c4⟩ := ih .gt (insert (y, x) C) b b1
        (fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact l
          · exact b2 q hq)
        fun c c1 c2 => by
          obtain ⟨s, t⟩ := sub _ c c2
          have := h c c1 t
          rwa [re, compare_gt_iff_gt.mpr s] at this
      obtain ⟨s, t⟩ := sub _ c c2
      exact ⟨c, u, c1, t, by rw [co, compare_gt_iff_gt.mpr s]; simpa using c3,
        by rw [co]; omega, c4⟩
    by_cases f : x ∈ fresh C ∧ y ∈ fresh C
    -- two numbers without marks: two marks, but two numbers fewer without marks
    · rcases lt_or_gt_of_ne (ha.ne e) with l | l
      · obtain ⟨c, u, c1, c2, c3, c4, c5⟩ := goL a ha hC l
        have := marks_two C x y
        have := fresh_two C x y e f.1 f.2
        exact ⟨c, u + 1, c1, c2, by omega, by omega⟩
      · obtain ⟨c, u, c1, c2, c3, c4, c5⟩ := goG a ha hC l
        have := marks_two C y x
        have := fresh_two C y x (Ne.symm e) f.2 f.1
        exact ⟨c, u + 1, c1, c2, by omega, by omega⟩
    · obtain ⟨b, b1, b2, b3, b4⟩ := opponent C a ha hC x y e (not_and_or.mp f)
      rcases lt_or_gt_of_ne (b1.ne e) with l | l
      · obtain ⟨c, u, c1, c2, c3, c4, c5⟩ := goL b b1 b2 l
        have := b3 l
        have := fresh_le C x y
        exact ⟨c, u, c1, c2, by omega, by omega⟩
      · obtain ⟨c, u, c1, c2, c3, c4, c5⟩ := goG b b1 b2 l
        have := b4 l
        have := fresh_le C y x
        exact ⟨c, u, c1, c2, by omega, by omega⟩

end Lower

/-- x.comb.algorithms.largest-and-smallest.solution. For `2m` different numbers, `m ≥ 1`, there is
a program that finds the largest and the smallest with `3m - 2` comparisons for every input, and
every program that finds them needs at least `3m - 2` for some input. -/
theorem largest_and_smallest (m : ℕ) (hm : 1 ≤ m) :
    (∃ P : Prog (Fin (2 * m)) (Fin (2 * m) × Fin (2 * m)), Finds P ∧
      ∀ a : Fin (2 * m) → ℝ, Function.Injective a → P.cost a = 3 * m - 2) ∧
    ∀ P : Prog (Fin (2 * m)) (Fin (2 * m) × Fin (2 * m)), Finds P →
      ∃ a : Fin (2 * m) → ℝ, Function.Injective a ∧ 3 * m - 2 ≤ P.cost a := by
  constructor
  · have s := fun a : Fin (2 * m) → ℝ =>
      both_spec a ⟨0, by omega⟩ m hm (List.finRange (2 * m)) (by simp)
    refine ⟨both ⟨0, by omega⟩ (List.finRange (2 * m)), fun a _ => ?_, fun a _ => ?_⟩
    · exact ⟨fun i => (s a).2.1 i (List.mem_finRange i), fun i => (s a).2.2 i (List.mem_finRange i)⟩
    · rw [(s a).1]; omega
  · intro P hP
    obtain ⟨b, u, b1, -, b3, b4⟩ := count P ∅ (fun i => ((i : ℕ) : ℝ))
      (fun i j h => Fin.ext (Nat.cast_injective h)) (fun q hq => by simp at hq)
      (fun a ha _ => hP a ha)
    refine ⟨b, b1, ?_⟩
    have m0 : marks (∅ : Answers (2 * m)) = 0 := rfl
    have f0 : (fresh (∅ : Answers (2 * m))).card ≤ 2 * m := by
      simpa using Finset.card_le_univ (fresh (∅ : Answers (2 * m)))
    omega

end Arche.Lessons.Algorithms.Extremes
