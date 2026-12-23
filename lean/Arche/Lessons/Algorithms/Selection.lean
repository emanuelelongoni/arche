import Arche.Lessons.Algorithms.Comparisons

namespace Arche.Lessons.Algorithms.Selection

open Comparisons Prog

/-! ### The algorithm -/
section Algorithm
variable {ι : Type} [DecidableEq ι]

/-- Compare `x` with every entry of the list. An answer is remembered as the pair
(position of the smaller number, position of the larger number). -/
def versus (x : ι) : List ι → Prog ι (List (ι × ι))
  | [] => pure []
  | y :: l => do
    let o ← comp x y
    let T ← versus x l
    return (if o = .lt then (x, y) else (y, x)) :: T

/-- Compare every pair of numbers. -/
def table : List ι → Prog ι (List (ι × ι))
  | [] => pure []
  | x :: l => do
    let S ← versus x l
    let T ← table l
    return S ++ T

/-- Compare every pair, and read off the number that is the larger one in `k - 1` pairs. (The
default `d` is returned if there is none.) -/
def direct (d : ι) (k : ℕ) (l : List ι) : Prog ι ι := do
  let T ← table l
  return (l.find? fun x => T.countP (fun q => q.2 = x) + 1 = k).getD d

/-- The medians of the groups of five; at most four numbers remain without a group. -/
def medians (d : ι) : List ι → Prog ι (List ι)
  | x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: l => do
    let c ← direct d 3 [x₁, x₂, x₃, x₄, x₅]
    let M ← medians d l
    return c :: M
  | _ => pure []

/-- Compare `p` with the entries of the list: the smaller ones and the larger ones. -/
def split (p : ι) : List ι → Prog ι (List ι × List ι)
  | [] => pure ([], [])
  | y :: l => do
    let o ← comp y p
    let r ← split p l
    return match o with
      | .lt => (y :: r.1, r.2)
      | .eq => r
      | .gt => (r.1, y :: r.2)

/-- The algorithm of Step 1. The first argument bounds the depth of the recursion; the length of
the list is enough, since the lists become shorter. -/
def select (d : ι) : ℕ → ℕ → List ι → Prog ι ι
  | 0, _, _ => pure d
  | f + 1, k, l =>
    if l.length ≤ 50 then direct d k l else do
      let M ← medians d l
      let p ← select d f ((M.length + 1) / 2) M
      let (A, B) ← split p (l.erase p)
      if k ≤ A.length then select d f k A
      else if k = A.length + 1 then return p
      else select d f (k - A.length - 1) B

end Algorithm

variable {ι : Type} [DecidableEq ι] (a : ι → ℝ)

/-- The number of entries of the list with a smaller number. -/
noncomputable def below (l : List ι) (x : ι) : ℕ := l.countP fun y => a y < a x

/-- The number at `x` is the `k`-th smallest of the list. -/
def IsKth (k : ℕ) (l : List ι) (x : ι) : Prop := x ∈ l ∧ below a l x + 1 = k

/-! ### Comparing all pairs -/

omit [DecidableEq ι] in
theorem versus_cost (x : ι) (l : List ι) : (versus x l).cost a = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [versus, ih]; omega

omit [DecidableEq ι] in
theorem table_cost (l : List ι) : 2 * (table l).cost a = l.length * (l.length - 1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [table, cost_bind, versus_cost, cost_pure, List.length_cons]
    rcases l with _ | ⟨y, l⟩
    · simp [table]
    · simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      nlinarith

theorem versus_self (ha : Function.Injective a) (x : ι) (l : List ι) (hx : x ∉ l) :
    ((versus x l).result a).countP (fun q => q.2 = x) = below a l x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨n, m⟩ := not_or.mp (List.mem_cons.not.mp hx)
    have ih := ih m
    simp only [versus, result_bind, result_comp, result_pure, List.countP_cons, below] at ih ⊢
    rw [ih]
    rcases lt_or_gt_of_ne (ha.ne n) with h | h
    · simp [compare_lt_iff_lt.mpr h, h.not_gt, Ne.symm n]
    · simp [compare_gt_iff_gt.mpr h, h]

theorem versus_other (ha : Function.Injective a) (x z : ι) (l : List ι) (hx : x ∉ l)
    (hl : l.Nodup) (hz : z ≠ x) :
    ((versus x l).result a).countP (fun q => q.2 = z) = if z ∈ l ∧ a x < a z then 1 else 0 := by
  induction l with
  | nil => simp [versus]
  | cons y l ih =>
    obtain ⟨n, m⟩ := not_or.mp (List.mem_cons.not.mp hx)
    obtain ⟨hy, hl⟩ := List.nodup_cons.mp hl
    have ih := ih m hl
    simp only [versus, result_bind, result_comp, result_pure, List.countP_cons] at ih ⊢
    rw [ih]
    rcases lt_or_gt_of_ne (ha.ne n) with h | h
    · by_cases e : z = y
      · subst e; simp [compare_lt_iff_lt.mpr h, h, hy]
      · simp [compare_lt_iff_lt.mpr h, e, Ne.symm e]
    · by_cases e : z = y
      · subst e; simp [compare_gt_iff_gt.mpr h, h.not_gt, hy, Ne.symm hz]
      · simp [compare_gt_iff_gt.mpr h, e, Ne.symm hz]

/-- The table of all answers tells how many numbers are smaller than a given one. -/
theorem table_count (ha : Function.Injective a) (l : List ι) (hl : l.Nodup) (z : ι) (hz : z ∈ l) :
    ((table l).result a).countP (fun q => q.2 = z) = below a l z := by
  have out : ∀ (l : List ι) (z : ι), z ∉ l →
      ((table l).result a).countP (fun q => q.2 = z) = 0 := by
    intro l z hz
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨n, m⟩ := not_or.mp (List.mem_cons.not.mp hz)
      simp only [table, result_bind, result_pure, List.countP_append, ih m, Nat.add_zero]
      clear ih
      induction l with
      | nil => rfl
      | cons y l ih =>
        obtain ⟨n', m'⟩ := not_or.mp (List.mem_cons.not.mp m)
        have ih := ih (by simp [n, m']) m'
        simp only [versus, result_bind, result_comp, result_pure, List.countP_cons, ih]
        split_ifs <;> simp_all [eq_comm]
  induction l with
  | nil => simp at hz
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
    simp only [table, result_bind, result_pure, List.countP_append]
    by_cases e : z = x
    · subst e
      rw [versus_self a ha z l hx, out l z hx]
      simp [below]
    · have m : z ∈ l := (List.mem_cons.mp hz).resolve_left e
      rw [versus_other a ha x z l hx hl e, ih hl m]
      simp [below, List.countP_cons, m, Nat.add_comm]

/-- Every rank from `1` to `n` occurs: different numbers have different ranks below `n`. -/
theorem exists_kth (ha : Function.Injective a) (l : List ι) (hl : l.Nodup) (k : ℕ) (h1 : 1 ≤ k)
    (hk : k ≤ l.length) : ∃ x, IsKth a k l x := by
  have mono : ∀ x ∈ l, ∀ y, a x < a y → below a l x < below a l y := by
    intro x hx y h
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
    have e1 := List.countP_mono_left (p := fun z => decide (a z < a x))
        (q := fun z => decide (a z < a y)) (l := s)
        (fun z _ hz => by simpa using (of_decide_eq_true hz).trans h)
    have e2 := List.countP_mono_left (p := fun z => decide (a z < a x))
        (q := fun z => decide (a z < a y)) (l := t)
        (fun z _ hz => by simpa using (of_decide_eq_true hz).trans h)
    simp only [below, List.countP_append, List.countP_cons, h, lt_irrefl]
    simp
    omega
  have lt : ∀ x ∈ l, below a l x < l.length := by
    intro x hx
    refine lt_of_le_of_ne List.countP_le_length fun e => ?_
    have := List.countP_eq_length.mp e x hx
    simp at this
  have sur := Finset.surj_on_of_inj_on_of_card_le (s := l.toFinset) (t := Finset.range l.length)
    (fun x _ => below a l x) (fun x hx => Finset.mem_range.mpr (lt x (List.mem_toFinset.mp hx)))
    (fun x y hx hy e => by
      by_contra n
      rcases lt_or_gt_of_ne (ha.ne n) with h | h
      · exact (mono x (List.mem_toFinset.mp hx) y h).ne e
      · exact (mono y (List.mem_toFinset.mp hy) x h).ne' e)
    (by rw [List.toFinset_card_of_nodup hl, Finset.card_range])
    (k - 1) (Finset.mem_range.mpr (by omega))
  obtain ⟨x, hx, e⟩ := sur
  exact ⟨x, List.mem_toFinset.mp hx, by omega⟩

theorem direct_correct (ha : Function.Injective a) (d : ι) (l : List ι) (hl : l.Nodup) (k : ℕ)
    (h1 : 1 ≤ k) (hk : k ≤ l.length) : IsKth a k l ((direct d k l).result a) := by
  obtain ⟨x, hx, e⟩ := exists_kth a ha l hl k h1 hk
  simp only [direct, result_bind, result_pure]
  rcases h : l.find? (fun x => ((table l).result a).countP (fun q => q.2 = x) + 1 = k) with _ | y
  · have := List.find?_eq_none.mp h x hx
    rw [table_count a ha l hl x hx] at this
    simp [e] at this
  · have m := List.mem_of_find?_eq_some h
    have := List.find?_some h
    rw [table_count a ha l hl y m] at this
    exact ⟨m, by simpa using this⟩

theorem direct_cost (d : ι) (k : ℕ) (l : List ι) :
    2 * (direct d k l).cost a = l.length * (l.length - 1) := by
  simpa [direct] using table_cost a l

/-! ### The medians of the groups -/

theorem medians_length (d : ι) (l : List ι) :
    ((medians d l).result a).length = l.length / 5 := by
  fun_induction medians d l with
  | case1 x₁ x₂ x₃ x₄ x₅ l ih => simp [ih]; omega
  | case2 l h =>
    simp only [result_pure, List.length_nil]
    rcases l with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, l⟩⟩⟩⟩⟩
    all_goals first | (simp; done) | exact (h _ _ _ _ _ _ rfl).elim

/-- Five numbers have ten pairs. -/
theorem medians_cost (d : ι) (l : List ι) : (medians d l).cost a = 10 * (l.length / 5) := by
  fun_induction medians d l with
  | case1 x₁ x₂ x₃ x₄ x₅ l ih =>
    have := direct_cost a d 3 [x₁, x₂, x₃, x₄, x₅]
    simp only [List.length_cons, List.length_nil] at this
    simp only [cost_bind, cost_pure, ih, List.length_cons]
    omega
  | case2 l h =>
    simp only [cost_pure]
    rcases l with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, l⟩⟩⟩⟩⟩
    all_goals first | (simp; done) | exact (h _ _ _ _ _ _ rfl).elim

theorem medians_sub (ha : Function.Injective a) (d : ι) (l : List ι) (hl : l.Nodup) :
    ((medians d l).result a).Nodup ∧ ∀ x ∈ (medians d l).result a, x ∈ l := by
  fun_induction medians d l with
  | case1 x₁ x₂ x₃ x₄ x₅ l ih =>
    have hl' : ([x₁, x₂, x₃, x₄, x₅] ++ l).Nodup := hl
    obtain ⟨n5, nl, dis⟩ := List.nodup_append.mp hl'
    obtain ⟨i1, i2⟩ := ih nl
    have c := (direct_correct a ha d _ n5 3 (by norm_num) (by simp)).1
    simp only [result_bind, result_pure]
    refine ⟨List.nodup_cons.mpr ⟨fun m => dis _ c _ (i2 _ m) rfl, i1⟩, fun x hx => ?_⟩
    change x ∈ [x₁, x₂, x₃, x₄, x₅] ++ l
    rcases List.mem_cons.mp hx with rfl | m
    · exact List.mem_append_left _ c
    · exact List.mem_append_right _ (i2 x m)
  | case2 l h => simp

omit [DecidableEq ι] in
theorem countP_le_compl (l : List ι) (x : ι) :
    l.countP (fun y => a x ≤ a y) + below a l x = l.length := by
  have := List.length_eq_countP_add_countP (fun y => decide (a y < a x)) (l := l)
  rw [this, below, Nat.add_comm]
  congr 1
  exact List.countP_congr fun y _ => by simp

theorem countP_le (ha : Function.Injective a) (l : List ι) (hl : l.Nodup) (x : ι) (hx : x ∈ l) :
    l.countP (fun y => a y ≤ a x) = below a l x + 1 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    obtain ⟨hy, hl⟩ := List.nodup_cons.mp hl
    by_cases e : x = y
    · subst e
      have : l.countP (fun y => a y ≤ a x) = l.countP (fun y => a y < a x) :=
        List.countP_congr fun y m => by
          have : a y ≠ a x := ha.ne fun e => hy (e ▸ m)
          simpa using ⟨fun h => lt_of_le_of_ne h this, le_of_lt⟩
      simp [below, this]
    · have := ih hl ((List.mem_cons.mp hx).resolve_left e)
      have n : a y ≠ a x := ha.ne (Ne.symm e)
      simp only [below, List.countP_cons] at this ⊢
      rw [this]
      have : (a y ≤ a x) ↔ (a y < a x) := ⟨fun h => lt_of_le_of_ne h n, le_of_lt⟩
      simp only [this]
      omega

/-- In the group of a median that is at most `t`, three numbers are at most `t`; and the same for
the numbers that are at least `t`. -/
theorem groups (ha : Function.Injective a) (d : ι) (l : List ι) (hl : l.Nodup) (t : ℝ) :
    3 * ((medians d l).result a).countP (fun y => a y ≤ t) ≤ l.countP (fun y => a y ≤ t) ∧
    3 * ((medians d l).result a).countP (fun y => t ≤ a y) ≤ l.countP (fun y => t ≤ a y) := by
  fun_induction medians d l with
  | case1 x₁ x₂ x₃ x₄ x₅ l ih =>
    have hl' : ([x₁, x₂, x₃, x₄, x₅] ++ l).Nodup := hl
    obtain ⟨n5, nl, -⟩ := List.nodup_append.mp hl'
    obtain ⟨i1, i2⟩ := ih nl
    obtain ⟨c, r⟩ := direct_correct a ha d _ n5 3 (by norm_num) (by simp)
    simp only [result_bind, result_pure]
    set m := (direct d 3 [x₁, x₂, x₃, x₄, x₅]).result a
    have g1 := countP_le a ha _ n5 m c
    have g2 := countP_le_compl a [x₁, x₂, x₃, x₄, x₅] m
    have len : [x₁, x₂, x₃, x₄, x₅].length = 5 := rfl
    change _ ≤ ([x₁, x₂, x₃, x₄, x₅] ++ l).countP _ ∧ _ ≤ ([x₁, x₂, x₃, x₄, x₅] ++ l).countP _
    rw [List.countP_append, List.countP_append,
      List.countP_cons (l := (medians d l).result a), List.countP_cons (l := (medians d l).result a)]
    constructor
    · by_cases h : a m ≤ t
      · have := List.countP_mono_left (p := fun y => decide (a y ≤ a m))
          (q := fun y => decide (a y ≤ t)) (l := [x₁, x₂, x₃, x₄, x₅])
          (fun z _ hz => by simpa using (of_decide_eq_true hz).trans h)
        simp only [h, decide_true, ite_true]
        omega
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]
        omega
    · by_cases h : t ≤ a m
      · have := List.countP_mono_left (p := fun y => decide (a m ≤ a y))
          (q := fun y => decide (t ≤ a y)) (l := [x₁, x₂, x₃, x₄, x₅])
          (fun z _ hz => by simpa using h.trans (of_decide_eq_true hz))
        simp only [h, decide_true, ite_true]
        omega
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]
        omega
  | case2 l h => simp

/-! ### Splitting by the pivot -/

omit [DecidableEq ι] in
theorem split_result (p : ι) (l : List ι) : (split p l).result a =
    (l.filter fun y => a y < a p, l.filter fun y => a p < a y) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [split, result_bind, result_comp, result_pure, ih]
    rcases h : compare (a y) (a p) with _ | _ | _
    · have h := compare_lt_iff_lt.mp h
      simp [h, h.not_gt]
    · have h := compare_eq_iff_eq.mp h
      simp [h]
    · have h := compare_gt_iff_gt.mp h
      simp [h, h.not_gt]

omit [DecidableEq ι] in
theorem split_cost (p : ι) (l : List ι) : (split p l).cost a = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [split, ih]; omega

/-- Leaving out the pivot does not change the two lists. -/
theorem split_erase (l : List ι) (hl : l.Nodup) (p : ι) : (split p (l.erase p)).result a =
    (l.filter fun y => a y < a p, l.filter fun y => a p < a y) := by
  rw [split_result, hl.erase_eq_filter, List.filter_filter, List.filter_filter]
  congr 1 <;> refine List.filter_congr fun y _ => ?_
  · by_cases e : y = p <;> simp [e]
  · by_cases e : y = p <;> simp [e]

/-- Step 2. With `m = ⌊n/5⌋` groups, `2|A| + 3m ≤ 2n` and `2|B| + 3m ≤ 2n`. -/
theorem sides (ha : Function.Injective a) (d : ι) (l : List ι) (hl : l.Nodup) (p : ι)
    (hp : IsKth a ((((medians d l).result a).length + 1) / 2) ((medians d l).result a) p) :
    2 * (l.filter fun y => a y < a p).length + 3 * (l.length / 5) ≤ 2 * l.length ∧
    2 * (l.filter fun y => a p < a y).length + 3 * (l.length / 5) ≤ 2 * l.length := by
  obtain ⟨g1, g2⟩ := groups a ha d l hl (a p)
  obtain ⟨n, -⟩ := medians_sub a ha d l hl
  have m := medians_length a d l
  have c1 := countP_le a ha _ n p hp.1
  have c2 := countP_le_compl a ((medians d l).result a) p
  have r := hp.2
  have k1 := countP_le_compl a l p
  have k2 := List.length_eq_countP_add_countP (fun y => decide (a p < a y)) (l := l)
  have k3 : l.countP (fun y => ¬ (decide (a p < a y)) = true) = l.countP (fun y => a y ≤ a p) :=
    List.countP_congr fun y _ => by simp
  rw [k3] at k2
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  unfold below at *
  omega

/-! ### The algorithm is correct and fast -/

/-- Steps 1 and 3, by induction on the length of the list. -/
theorem select_spec (ha : Function.Injective a) (d : ι) (f k : ℕ) (l : List ι) (hl : l.Nodup)
    (hf : l.length ≤ f) (h1 : 1 ≤ k) (hk : k ≤ l.length) :
    IsKth a k l ((select d f k l).result a) ∧ (select d f k l).cost a ≤ 40 * l.length := by
  induction f generalizing k l with
  | zero => omega
  | succ f ih =>
    rw [select]
    split_ifs with h50
    · refine ⟨direct_correct a ha d l hl k h1 hk, ?_⟩
      have := direct_cost a d k l
      have : l.length * (l.length - 1) ≤ l.length * 50 := Nat.mul_le_mul_left _ (by omega)
      omega
    · obtain ⟨mn, ms⟩ := medians_sub a ha d l hl
      have mlen := medians_length a d l
      obtain ⟨pk, pc⟩ := ih ((((medians d l).result a).length + 1) / 2)
        ((medians d l).result a) mn (by omega) (by omega) (by omega)
      obtain ⟨sA, sB⟩ := sides a ha d l hl _ pk
      have mc := medians_cost a d l
      simp only [result_bind, cost_bind]
      set p := (select d f ((((medians d l).result a).length + 1) / 2)
        ((medians d l).result a)).result a with hp
      have pl : p ∈ l := ms p pk.1
      have sc := split_cost a p (l.erase p)
      rw [List.length_erase_of_mem pl] at sc
      rw [split_erase a l hl p, sc]
      set A := l.filter fun y => a y < a p with hA
      set B := l.filter fun y => a p < a y with hB
      have Al : A.length = below a l p := (List.countP_eq_length_filter ..).symm
      have total : A.length + 1 + B.length = l.length := by
        have k1 := countP_le a ha l hl p pl
        have k2 := List.length_eq_countP_add_countP (fun y => decide (a p < a y)) (l := l)
        have k3 : l.countP (fun y => ¬ (decide (a p < a y)) = true) =
            l.countP (fun y => a y ≤ a p) := List.countP_congr fun y _ => by simp
        have k4 : B.length = l.countP fun y => a p < a y := (List.countP_eq_length_filter ..).symm
        rw [k3, k1] at k2
        omega
      dsimp only
      split_ifs with c1 c2
      · obtain ⟨⟨x1, x2⟩, x3⟩ := ih k A (hl.filter _) (by omega) h1 c1
        set x := (select d f k A).result a
        obtain ⟨xl, xp⟩ := List.mem_filter.mp x1
        have xp : a x < a p := by simpa using xp
        refine ⟨⟨xl, ?_⟩, by omega⟩
        rw [← x2, below, below, hA, List.countP_filter]
        congr 1
        exact List.countP_congr fun y _ => by simpa using fun h => h.trans xp
      · refine ⟨⟨pl, by simp only [result_pure]; omega⟩, ?_⟩
        simp only [cost_pure]; omega
      · obtain ⟨⟨x1, x2⟩, x3⟩ := ih (k - A.length - 1) B (hl.filter _) (by omega) (by omega)
          (by omega)
        set x := (select d f (k - A.length - 1) B).result a
        obtain ⟨xl, xp⟩ := List.mem_filter.mp x1
        have xp : a p < a x := by simpa using xp
        refine ⟨⟨xl, ?_⟩, by omega⟩
        -- smaller than `x` are the numbers up to `p` and those between `p` and `x`
        have cut : below a l x = l.countP (fun y => a y ≤ a p) + below a B x := by
          rw [below, below, hB, List.countP_filter]
          clear_value x p
          clear * - xp
          induction l with
          | nil => rfl
          | cons y l ih =>
            simp only [List.countP_cons, ih]
            by_cases u : a y ≤ a p
            · simp [u, u.trans_lt xp, u.not_gt]; omega
            · simp [u, not_le.mp u]; split_ifs <;> omega
        rw [cut, countP_le a ha l hl p pl]
        omega

/-- comb.algorithms.selection.proof. For `1 ≤ k ≤ n` the program finds for every input of `n`
different numbers a position at which the `k`-th smallest stands: exactly `k - 1` of the numbers
are smaller. It makes at most `40 n` comparisons. The median is the case `k = ⌈n/2⌉`. -/
theorem selection (n : ℕ) :
    (∀ k, 1 ≤ k → k ≤ n → ∃ P : Prog (Fin n) (Fin n), ∀ a : Fin n → ℝ, Function.Injective a →
      (Finset.univ.filter fun j => a j < a (P.result a)).card + 1 = k ∧ P.cost a ≤ 40 * n) ∧
    (1 ≤ n → ∃ P : Prog (Fin n) (Fin n), ∀ a : Fin n → ℝ, Function.Injective a →
      (Finset.univ.filter fun j => a j < a (P.result a)).card + 1 = ⌈(n : ℝ) / 2⌉₊ ∧
      P.cost a ≤ 40 * n) := by
  have main : ∀ k, 1 ≤ k → k ≤ n → ∃ P : Prog (Fin n) (Fin n), ∀ a : Fin n → ℝ,
      Function.Injective a →
      (Finset.univ.filter fun j => a j < a (P.result a)).card + 1 = k ∧ P.cost a ≤ 40 * n := by
    intro k h1 hk
    refine ⟨select ⟨0, by omega⟩ n k (List.finRange n), fun a ha => ?_⟩
    obtain ⟨⟨-, r⟩, c⟩ := select_spec a ha ⟨0, by omega⟩ n k (List.finRange n)
      (List.nodup_finRange n) (by simp) h1 (by simpa using hk)
    rw [List.length_finRange] at c
    refine ⟨?_, c⟩
    refine Eq.trans (congrArg (· + 1) ?_) r
    rw [below, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext j
    simp
  refine ⟨main, fun h => main _ ?_ ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  · exact Nat.ceil_le.mpr (by have : (0 : ℝ) ≤ n := by positivity
                              linarith)

end Arche.Lessons.Algorithms.Selection
