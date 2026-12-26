import Arche.Lessons.Next.N7Moves.Words

namespace Arche.Lessons.Next.N7Moves.TimeBehind
open Finset hiding ext
open Words LatticePaths.Cycle

/-! ### Definitions -/

/-- The sequences of `n` steps `1` and `n` steps `-1`. -/
def paths (n : ℕ) : Finset (List ℤ) := words 1 (-1) n n

/-- The height after `i` steps. -/
def height (w : List ℤ) (i : ℕ) : ℤ := (w.take i).sum

/-- The step number `i` (from `0`) leads up from a height below zero. -/
def UpBelow (w : List ℤ) (i : ℕ) : Prop := w.getD i 0 = 1 ∧ height w i < 0

/-- The step number `i` leads down from a height that is not above zero. -/
def DownBelow (w : List ℤ) (i : ℕ) : Prop := w.getD i 0 = -1 ∧ height w i ≤ 0

instance (w : List ℤ) : DecidablePred (UpBelow w) := fun _ => by unfold UpBelow; infer_instance
instance (w : List ℤ) : DecidablePred (DownBelow w) := fun _ => by
  unfold DownBelow; infer_instance

/-- The number of steps below zero. -/
def below (w : List ℤ) : ℕ := #{i ∈ range w.length | UpBelow w i ∨ DownBelow w i}

/-- The number of steps up below zero. -/
def ups (w : List ℤ) : ℕ := #{i ∈ range w.length | UpBelow w i}

lemma height_succ (w : List ℤ) {i : ℕ} (h : i < w.length) :
    height w (i + 1) = height w i + w.getD i 0 := by
  rw [height, List.sum_take_succ _ _ h, height, List.getD_eq_getElem _ _ h]

/-! ### Step 1 -/

set_option linter.unusedSimpArgs false in
/-- Between the heights `h` and `h + 1` a path goes up once more than down if this lies between
its beginning and its end, and otherwise as often up as down (with signs). -/
lemma crossings (w : List ℤ) (steps : ∀ x ∈ w, x = 1 ∨ x = -1) (h : ℤ) (i : ℕ)
    (hi : i ≤ w.length) :
    (#{j ∈ range i | w.getD j 0 = 1 ∧ height w j = h} : ℤ) -
      #{j ∈ range i | w.getD j 0 = -1 ∧ height w j = h + 1} =
    (if h < height w i then 1 else 0) - (if h < 0 then 1 else 0) := by
  induction i with
  | zero => simp only [height, List.take_zero, List.sum_nil]; by_cases h0 : h < 0 <;> simp [h0]
  | succ i ih =>
    have ih := ih (by omega)
    have hw := height_succ w (show i < w.length by omega)
    have st := steps (w.getD i 0) (by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    simp only [card_filter, Nat.cast_sum, sum_range_succ] at ih ⊢
    rw [hw]
    rcases st with e | e <;> rw [e] <;> push_cast at ih ⊢ <;>
      by_cases h0 : h < 0 <;>
      simp only [h0, ite_true, ite_false, show ¬ ((-1 : ℤ) = 1) by decide,
        show ¬ ((1 : ℤ) = -1) by decide, true_and, false_and] at ih ⊢ <;>
      (repeat' split at ih) <;> (repeat' split) <;> omega

/-- For a path that ends at zero there are as many steps down as steps up below zero. -/
lemma downs_eq (w : List ℤ) (steps : ∀ x ∈ w, x = 1 ∨ x = -1) (zero : w.sum = 0) :
    #{i ∈ range w.length | DownBelow w i} = ups w := by
  let H := (range w.length).image (height w) ∪ (range w.length).image (fun i => height w i - 1)
  have hd : ∀ i ∈ (range w.length).filter (DownBelow w), height w i - 1 ∈ H.filter (· < 0) := by
    intro i hi
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hi), by have := h.2; omega⟩
  have hu : ∀ i ∈ (range w.length).filter (UpBelow w), height w i ∈ H.filter (· < 0) := by
    intro i hi
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hi), h.2⟩
  rw [ups, card_eq_sum_card_fiberwise hd, card_eq_sum_card_fiberwise hu]
  refine sum_congr rfl fun h hh => ?_
  have h0 : h < 0 := (mem_filter.mp hh).2
  have c := crossings w steps h w.length le_rfl
  rw [show height w w.length = 0 by rw [height, List.take_length, zero], sub_self,
    sub_eq_zero] at c
  rw [filter_filter, filter_filter]
  have c' := Nat.cast_injective (R := ℤ) c
  convert c'.symm using 3
  · simp only [DownBelow, and_assoc]
    exact and_congr_right fun _ => by omega
  · simp only [UpBelow, and_assoc]
    exact and_congr_right fun _ => by omega

/-- There are twice as many steps below zero as steps up below zero. -/
lemma below_eq (w : List ℤ) (steps : ∀ x ∈ w, x = 1 ∨ x = -1) (zero : w.sum = 0) :
    below w = 2 * ups w := by
  have d : Disjoint ((range w.length).filter (UpBelow w))
      ((range w.length).filter (DownBelow w)) := by
    refine disjoint_filter.mpr fun i _ a b => ?_
    have := a.1.symm.trans b.1
    omega
  rw [below, filter_or, card_union_of_disjoint d, downs_eq w steps zero, ups]
  ring

/-! ### Step 2

The sequence `l` is continued with the period `m`, its length, and `S l i` is the height `h(i)`.
-/

/-- The tilted heights `g(i) = h(i) - i/m`. -/
def g (l : List ℤ) (i : ℕ) : ℚ := S l i - i / l.length

variable {l : List ℤ}

lemma g_period (hs : l.sum = 1) (i : ℕ) : g l (i + l.length) = g l i := by
  have : (l.length : ℚ) ≠ 0 := by exact_mod_cast (length_pos hs one_pos).ne'
  rw [g, g, S_period hs]
  push_cast
  field_simp
  ring

lemma tilt {i j : ℕ} (h1 : j < i) (h2 : i < j + l.length) :
    (g l i < g l j ↔ S l i ≤ S l j) ∧ g l i ≠ g l j := by
  have hm : (0:ℚ) < l.length := by exact_mod_cast (by omega : 0 < l.length)
  let t : ℚ := (i - j) / l.length
  have t0 : 0 < t := div_pos (sub_pos.mpr (by exact_mod_cast h1)) hm
  have t1 : t < 1 := by
    rw [div_lt_one hm, sub_lt_iff_lt_add']
    exact_mod_cast h2
  have e : g l i - g l j = ((S l i - S l j : ℤ) : ℚ) - t := by
    simp only [g, t]; push_cast; ring
  by_cases h : S l i ≤ S l j
  · have : ((S l i - S l j : ℤ) : ℚ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr h
    exact ⟨iff_of_true (by linarith) h, by linarith⟩
  · have : (1:ℚ) ≤ ((S l i - S l j : ℤ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ S l i - S l j)
    exact ⟨iff_of_false (by linarith) h, by linarith⟩

/-! ### Step 3 -/

/-- The up-places: the next step is `1`. -/
def upPlaces (l : List ℤ) : Finset ℕ := {j ∈ range l.length | ext l j = 1}

/-- The sequence `w_j`: leave the step after `j` out and begin after it. -/
def cut (l : List ℤ) (j : ℕ) : List ℤ := (l.rotate j).tail

lemma rotate_eq (hm : 0 < l.length) (j : ℕ) : l.rotate j = ext l j :: cut l j := by
  have h : 0 < (l.rotate j).length := by rwa [List.length_rotate]
  have a := List.getElem_rotate l j 0 h
  simp only [zero_add] at a
  rw [cut, ext, List.getD_eq_getElem _ _ (Nat.mod_lt _ hm), ← a, ← List.head_eq_getElem_zero
    (List.ne_nil_of_length_pos h), List.cons_head_tail]

lemma length_cut (l : List ℤ) (j : ℕ) : (cut l j).length = l.length - 1 := by simp [cut]

/-- The step number `r` of `w_j`. -/
lemma cut_step (j r : ℕ) (hr : r < l.length - 1) : (cut l j).getD r 0 = ext l (j + 1 + r) := by
  have hm : 0 < l.length := by omega
  have h : r + 1 < (l.rotate j).length := by rw [List.length_rotate]; omega
  have a : (l.rotate j).getD (r + 1) 0 = (cut l j).getD r 0 := by
    rw [rotate_eq hm j, List.getD_cons_succ]
  rw [← a, List.getD_eq_getElem _ _ h, List.getElem_rotate, ext,
    List.getD_eq_getElem _ _ (Nat.mod_lt _ hm)]
  congr 2
  ring

/-- The path of `w_j` begins at the height `h(j) + 1`, which is its zero. -/
lemma cut_height (j r : ℕ) (hj : ext l j = 1) (hr : r < l.length - 1) :
    height (cut l j) r = S l (j + 1 + r) - (S l j + 1) := by
  have a := rotation_sum l j (r + 1) (by omega)
  rw [rotate_eq (by omega) j, List.take_succ_cons, List.sum_cons, hj] at a
  rw [height, show j + 1 + r = j + (r + 1) by ring]
  linarith

/-- The number of steps up below zero of `w_j` is the number of up-places with a smaller `g`. -/
lemma ups_cut (hs : l.sum = 1) {j : ℕ} (hj : ext l j = 1) :
    ups (cut l j) = #{i ∈ upPlaces l | g l i < g l j} := by
  have hm := length_pos hs one_pos
  have a : ups (cut l j) =
      #{i ∈ Ico j (j + l.length) | ext l i = 1 ∧ g l i < g l j} := by
    refine card_bij (fun r _ => j + 1 + r) ?_ (fun _ _ _ _ e => by simpa using e) ?_
    · intro r hr
      obtain ⟨hr, up, low⟩ := mem_filter.mp hr
      rw [mem_range, length_cut] at hr
      rw [cut_step j r hr] at up
      rw [cut_height j r hj hr] at low
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, up,
        (tilt (by omega) (by omega)).1.mpr (by omega)⟩
    · intro i hi
      obtain ⟨hi, up, low⟩ := mem_filter.mp hi
      rw [mem_Ico] at hi
      have ne : j ≠ i := by rintro rfl; exact lt_irrefl _ low
      have hr : i - (j + 1) < l.length - 1 := by omega
      have e : j + 1 + (i - (j + 1)) = i := by omega
      refine ⟨i - (j + 1), mem_filter.mpr ⟨by rwa [mem_range, length_cut], ?_, ?_⟩, e⟩
      · rw [cut_step j _ hr, e, up]
      · have := (tilt (by omega) (by omega)).1.mp low
        rw [cut_height j _ hj hr, e]
        omega
  have per : Function.Periodic (fun i => ext l i = 1 ∧ g l i < g l j) l.length := fun i => by
    simp only [g_period hs, ext, Nat.add_mod_right]
  rw [a, Nat.filter_Ico_card_eq_of_periodic _ _ _ per, Nat.count_eq_card_filter_range, upPlaces,
    filter_filter]

/-- If the values of `f` on `A` are different, the numbers of the smaller values are
`0, 1, …, |A| - 1`, each once. -/
lemma ranks {A : Finset ℕ} {f : ℕ → ℚ} (inj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → f i ≠ f j) {k : ℕ}
    (hk : k < #A) : #{j ∈ A | #{i ∈ A | f i < f j} = k} = 1 := by
  let r (j : ℕ) := #{i ∈ A | f i < f j}
  have mono {i j : ℕ} (hi : i ∈ A) (h : f i < f j) : r i < r j := by
    refine card_lt_card ⟨fun x hx => ?_, fun h' => ?_⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans h⟩
    · exact lt_irrefl _ (mem_filter.mp (h' (mem_filter.mpr ⟨hi, h⟩))).2
  have rinj : Set.InjOn r A := fun i hi j hj e => by
    by_contra ne
    rcases (inj i hi j hj ne).lt_or_gt with h | h
    · exact (mono hi h).ne e
    · exact (mono hj h).ne' e
  have onto : A.image r = range #A := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      rw [mem_range]
      refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
      exact lt_irrefl _ (mem_filter.mp (h hj)).2
    · rw [card_image_of_injOn rinj, card_range]
  obtain ⟨j, hj, e⟩ := mem_image.mp (onto ▸ mem_range.mpr hk : k ∈ A.image r)
  refine card_eq_one.mpr ⟨j, ?_⟩
  ext i
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hi, h⟩; exact rinj hi hj (h.trans e.symm)
  · rintro rfl; exact ⟨hj, e⟩

/-- For each `k` there is exactly one up-place `j` for which `w_j` has `k` steps up below zero. -/
lemma one_place (hs : l.sum = 1) {k : ℕ} (hk : k < #(upPlaces l)) :
    #{j ∈ range l.length | ext l j = 1 ∧ ups (cut l j) = k} = 1 := by
  have lt {i j : ℕ} (h : i < j) (hj : j ∈ upPlaces l) : g l j ≠ g l i :=
    (tilt h (by have := mem_range.mp (mem_filter.mp hj).1; omega)).2
  have := ranks (A := upPlaces l) (f := g l) (fun i hi j hj ne => by
    rcases ne.lt_or_gt with h | h
    · exact (lt h hj).symm
    · exact lt h hi) hk
  rw [← this, ← filter_filter]
  refine congrArg card (filter_congr fun j hj => ?_)
  rw [ups_cut hs (mem_filter.mp hj).2]

/-! ### Step 4 -/

/-- For each place `j` the sequences with one more step up, for which `j` is an up-place, belong to
the sequences `w`: one recovers `x` from `j` and `w_j`. -/
lemma column (n k j : ℕ) (hj : j < 2 * n + 1) :
    #{x ∈ words (1:ℤ) (-1) (n + 1) n | ext x j = 1 ∧ ups (cut x j) = k} =
      #{w ∈ paths n | ups w = k} := by
  have cons (w : List ℤ) : 1 :: w ∈ words (1:ℤ) (-1) (n + 1) n ↔ w ∈ paths n := by
    rw [paths, mem_words, mem_words, ← Multiset.cons_coe, Multiset.replicate_succ,
      Multiset.cons_add, Multiset.cons_inj_right]
  have len {x : List ℤ} (hx : x ∈ words (1:ℤ) (-1) (n + 1) n) : x.length = 2 * n + 1 := by
    rw [length_eq hx]; ring
  have back {x : List ℤ} (hx : x ∈ words (1:ℤ) (-1) (n + 1) n) (i : ℕ) (hi : i + j = 2 * n + 1) :
      (x.rotate i).rotate j = x ∧ (x.rotate j).rotate i = x := by
    rw [List.rotate_rotate, List.rotate_rotate, add_comm j i, hi, ← len hx, List.rotate_length]
    exact ⟨rfl, rfl⟩
  have there {w : List ℤ} (hw : w ∈ paths n) :
      ext ((1 :: w).rotate (2 * n + 1 - j)) j = 1 ∧ cut ((1 :: w).rotate (2 * n + 1 - j)) j = w := by
    have hx := (cons w).mpr hw
    have e := rotate_eq (l := (1 :: w).rotate (2 * n + 1 - j))
      (by rw [len (rotate_mem hx _)]; omega) j
    rw [(back hx _ (by omega)).1] at e
    obtain ⟨a, b⟩ := List.cons.inj e
    exact ⟨a.symm, b.symm⟩
  refine card_bij' (fun x _ => cut x j) (fun w _ => (1 :: w).rotate (2 * n + 1 - j)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, up, h⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨(cons _).mp ?_, h⟩
    have e := rotate_eq (by rw [len hx]; omega) j
    rw [up] at e
    exact e ▸ rotate_mem hx j
  · intro w hw
    obtain ⟨hw, h⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨rotate_mem ((cons w).mpr hw) _, (there hw).1, by rw [(there hw).2, h]⟩
  · intro x hx
    obtain ⟨hx, up, -⟩ := mem_filter.mp hx
    have e := rotate_eq (by rw [len hx]; omega) j
    rw [up] at e
    simp only [← e]
    exact (back hx _ (by omega)).2
  · intro w hw
    exact (there (mem_filter.mp hw).1).2

/-- Count the pairs of a sequence `x` and an up-place `j` with `k` steps up of `w_j` below zero. -/
lemma double_count (n k : ℕ) (hk : k ≤ n) :
    (2 * n + 1).choose n = (2 * n + 1) * #{w ∈ paths n | ups w = k} := by
  have row (x : List ℤ) (hx : x ∈ words (1:ℤ) (-1) (n + 1) n) :
      #{j ∈ range (2 * n + 1) | ext x j = 1 ∧ ups (cut x j) = k} = 1 := by
    have len : x.length = 2 * n + 1 := by rw [length_eq hx]; ring
    have sum : x.sum = 1 := by
      rw [← Multiset.sum_coe, mem_words.mp hx]
      simp
    have many : #(upPlaces x) = n + 1 := by
      rw [← count_fst (by decide : (1:ℤ) ≠ -1) hx, ← card_places x 0 1, upPlaces]
      refine congrArg card (filter_congr fun j hj => ?_)
      rw [ext, Nat.mod_eq_of_lt (mem_range.mp hj)]
    rw [← len]
    exact one_place sum (by omega)
  have E := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := words (1:ℤ) (-1) (n + 1) n) (t := range (2 * n + 1))
    (fun x j => ext x j = 1 ∧ ups (cut x j) = k)
  simp only [bipartiteAbove, bipartiteBelow] at E
  rw [sum_congr rfl row, sum_congr rfl fun j hj => column n k j (mem_range.mp hj), sum_const,
    sum_const, card_range, smul_eq_mul, smul_eq_mul, mul_one, card_words (by decide),
    show n + 1 + n = 2 * n + 1 by ring] at E
  rw [← E]
  exact (Nat.choose_symm_of_eq_add (by ring))

lemma path_steps {n : ℕ} {w : List ℤ} (h : w ∈ paths n) :
    (∀ x ∈ w, x = 1 ∨ x = -1) ∧ w.sum = 0 := by
  refine ⟨fun x => letter h, ?_⟩
  rw [← Multiset.sum_coe, mem_words.mp h]
  simp

/-- comb.moves.time-behind.proof. There are `C(2n, n)` sequences; (a) the number of steps below
zero is even; (b) for each `k` with `0 ≤ k ≤ n` exactly `C(2n, n) / (n+1)` sequences have `2k`
steps below zero. -/
theorem timeBehind (n : ℕ) :
    #(paths n) = (2 * n).choose n ∧
    (∀ w ∈ paths n, Even (below w)) ∧
    (∀ k ≤ n, (#{w ∈ paths n | below w = 2 * k} : ℚ) = 1 / (n + 1) * (2 * n).choose n) := by
  refine ⟨by rw [paths, card_words (by decide), two_mul], fun w hw => ?_, fun k hk => ?_⟩
  · rw [below_eq w (path_steps hw).1 (path_steps hw).2]
    exact even_two_mul _
  · have e : #{w ∈ paths n | below w = 2 * k} = #{w ∈ paths n | ups w = k} := by
      refine congrArg card (filter_congr fun w hw => ?_)
      rw [below_eq w (path_steps hw).1 (path_steps hw).2]
      omega
    have a := double_count n k hk
    have b := Nat.add_one_mul_choose_eq (2 * n) n
    rw [← Nat.choose_symm_of_eq_add (show 2 * n + 1 = n + (n + 1) by ring), a, mul_assoc] at b
    have c := Nat.eq_of_mul_eq_mul_left (by omega) b
    have c' : ((2 * n).choose n : ℚ) = #{w ∈ paths n | ups w = k} * (n + 1) := by exact_mod_cast c
    rw [e, c']
    field_simp

/-! ### Four tosses -/

/-- All sequences of `n` steps `1` or `-1`. -/
def tosses (n : ℕ) : Finset (List ℤ) := all 1 (-1) n

/-- comb.moves.eg-four-tosses. The table of the paths that end at zero, which is the case `n = 2` of
`timeBehind`, and the count for all sixteen sequences. -/
theorem fourTosses :
    (paths 2 = {[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1], [-1, 1, 1, -1], [-1, 1, -1, 1],
        [-1, -1, 1, 1]} ∧
      below [1, 1, -1, -1] = 0 ∧ below [1, -1, 1, -1] = 0 ∧ below [1, -1, -1, 1] = 2 ∧
      below [-1, 1, 1, -1] = 2 ∧ below [-1, 1, -1, 1] = 4 ∧ below [-1, -1, 1, 1] = 4 ∧
      (∀ k ≤ 2, #{w ∈ paths 2 | below w = 2 * k} = 2) ∧
      (1 / 3 * (Nat.choose 4 2) : ℚ) = 2) ∧
    ((∀ w : List ℤ, w ∈ tosses 4 ↔ w.length = 4 ∧ ∀ x ∈ w, x = 1 ∨ x = -1) ∧
      #(tosses 4) = 16 ∧
      #{w ∈ tosses 4 | below w = 0} = 6 ∧ #{w ∈ tosses 4 | below w = 2} = 4 ∧
      #{w ∈ tosses 4 | below w = 4} = 6 ∧
      {w ∈ tosses 4 | below w = 0} = {[1, 1, 1, 1], [1, 1, 1, -1], [1, 1, -1, 1], [1, -1, 1, 1],
        [1, 1, -1, -1], [1, -1, 1, -1]} ∧
      {w ∈ tosses 4 | below w = 0} = {w ∈ tosses 4 | ∀ i ∈ range 5, 0 ≤ height w i} ∧
      {w ∈ tosses 4 | below w = 0}.image (List.map (- ·)) = {w ∈ tosses 4 | below w = 4} ∧
      -- The likelihood of an equal division is smaller among all sequences: `4/16 < 2/6`.
      #{w ∈ tosses 4 | below w = 2} * #(paths 2) < #{w ∈ paths 2 | below w = 2} * #(tosses 4)) := by
  have third : (1 / 3 * (Nat.choose 4 2) : ℚ) = 2 := by
    rw [show Nat.choose 4 2 = 6 by decide]; norm_num
  refine ⟨⟨by rw [paths, words_eq (by decide)]; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, fun k hk => ?_, third⟩,
    mem_all 4, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by rw [paths, words_eq (by decide)]; decide +kernel⟩
  have := (timeBehind 2).2.2 k hk
  have t : (#{w ∈ paths 2 | below w = 2 * k} : ℚ) = 2 := by
    rw [this, ← third]; norm_num
  exact_mod_cast t

end Arche.Lessons.Next.N7Moves.TimeBehind
