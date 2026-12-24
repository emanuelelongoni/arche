import Arche.Lessons.Algorithms.Comparisons
import Arche.Lessons.Complexity.Sorting

namespace Arche.Lessons.Algorithms.MergeSort

open Comparisons Prog

/-! ### The algorithm -/
section Algorithm
variable {ι : Type}

/-- Compare the first numbers and move the smaller one, the one of the first list if they are
equal. When one list is empty, append the rest of the other. -/
def merge : List ι → List ι → Prog ι (List ι)
  | [], ys => pure ys
  | x :: xs, [] => pure (x :: xs)
  | x :: xs, y :: ys => do
    match ← comp x y with
    | .gt => return y :: (← merge (x :: xs) ys)
    | _ => return x :: (← merge xs (y :: ys))
termination_by xs ys => xs.length + ys.length

/-- Cut after `⌊n/2⌋` numbers, sort both pieces, merge. -/
def mergeSort : List ι → Prog ι (List ι)
  | [] => pure []
  | [x] => pure [x]
  | x :: y :: l => do
    let s ← mergeSort ((x :: y :: l).take ((x :: y :: l).length / 2))
    let t ← mergeSort ((x :: y :: l).drop ((x :: y :: l).length / 2))
    merge s t
termination_by l => l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

end Algorithm

variable {ι : Type} (a : ι → ℝ)

/-- The numbers at the positions of the list increase. -/
def Increasing (l : List ι) : Prop := l.Pairwise fun i j => a i ≤ a j

/-- Step 1, the result: the merged list has the same entries and is increasing. -/
theorem merge_correct (s t : List ι) (hs : Increasing a s) (ht : Increasing a t) :
    ((merge s t).result a).Perm (s ++ t) ∧ Increasing a ((merge s t).result a) := by
  fun_induction merge s t with
  | case1 ys => exact ⟨by simp, by simpa using ht⟩
  | case2 x xs => exact ⟨by simp, by simpa using hs⟩
  | case3 x xs y ys ih1 ih2 =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp ht
    simp only [result_bind, result_comp]
    rcases h : compare (a x) (a y) with _ | _ | _ <;> simp only [result_bind, result_pure]
    -- the smaller first number is at most every number that is still in the pieces
    · obtain ⟨p, q⟩ := ih2 hxs ht
      have xy : a x ≤ a y := (compare_lt_iff_lt.mp h).le
      refine ⟨by simpa using p, List.pairwise_cons.mpr ⟨fun z hz => ?_, q⟩⟩
      rcases List.mem_append.mp (p.mem_iff.mp hz) with m | m
      · exact hx z m
      · rcases List.mem_cons.mp m with rfl | m
        · exact xy
        · exact xy.trans (hy z m)
    · obtain ⟨p, q⟩ := ih2 hxs ht
      have xy : a x ≤ a y := (compare_eq_iff_eq.mp h).le
      refine ⟨by simpa using p, List.pairwise_cons.mpr ⟨fun z hz => ?_, q⟩⟩
      rcases List.mem_append.mp (p.mem_iff.mp hz) with m | m
      · exact hx z m
      · rcases List.mem_cons.mp m with rfl | m
        · exact xy
        · exact xy.trans (hy z m)
    · obtain ⟨p, q⟩ := ih1 hs hys
      have yx : a y ≤ a x := (compare_gt_iff_gt.mp h).le
      refine ⟨(p.cons y).trans List.perm_middle.symm, List.pairwise_cons.mpr ⟨fun z hz => ?_, q⟩⟩
      rcases List.mem_append.mp (p.mem_iff.mp hz) with m | m
      · rcases List.mem_cons.mp m with rfl | m
        · exact yx
        · exact yx.trans (hx z m)
      · exact hy z m

/-- Step 1, the cost: each comparison moves one number, and the last one is moved without. -/
theorem merge_cost (s t : List ι) (hs : s ≠ []) (ht : t ≠ []) :
    (merge s t).cost a + 1 ≤ s.length + t.length := by
  fun_induction merge s t with
  | case1 ys => exact absurd rfl hs
  | case2 x xs => exact absurd rfl ht
  | case3 x xs y ys ih1 ih2 =>
    have l1 : (merge xs (y :: ys)).cost a + 1 ≤ xs.length + (y :: ys).length := by
      by_cases e : xs = []
      · subst e; simp [merge]
      · exact ih2 e ht
    have l2 : (merge (x :: xs) ys).cost a + 1 ≤ (x :: xs).length + ys.length := by
      by_cases e : ys = []
      · subst e; simp [merge]
      · exact ih1 hs e
    simp only [cost_bind, cost_comp, result_comp]
    simp only [List.length_cons] at l1 l2 ⊢
    rcases compare (a x) (a y) with _ | _ | _ <;> simp only [cost_bind, cost_pure] <;> omega

/-- Step 2. Merge sort returns the given numbers in increasing order. -/
theorem mergeSort_correct (l : List ι) :
    ((mergeSort l).result a).Perm l ∧ Increasing a ((mergeSort l).result a) := by
  fun_induction mergeSort l with
  | case1 => exact ⟨by simp, by simp [Increasing]⟩
  | case2 x => exact ⟨by simp, by simp [Increasing]⟩
  | case3 x y l ih1 ih2 =>
    simp only [result_bind]
    obtain ⟨p, q⟩ := merge_correct a _ _ ih1.2 ih2.2
    refine ⟨p.trans ((ih1.1.append ih2.1).trans ?_), q⟩
    rw [List.take_append_drop]

/-- Step 3. For `n ≤ 2 ^ k` at most `n k` comparisons are made. -/
theorem mergeSort_cost (k : ℕ) (l : List ι) (hl : l.length ≤ 2 ^ k) :
    (mergeSort l).cost a ≤ l.length * k := by
  induction k generalizing l with
  | zero =>
    match l, hl with
    | [], _ => simp [mergeSort]
    | [x], _ => simp [mergeSort]
  | succ k ih =>
    match l, hl with
    | [], _ => simp [mergeSort]
    | [x], _ => simp [mergeSort]
    | x :: y :: l, hl =>
      rw [mergeSort]
      simp only [cost_bind]
      generalize hL : x :: y :: l = L at hl ⊢
      have two : 2 ≤ L.length := by rw [← hL]; simp
      have e1 : (L.take (L.length / 2)).length = L.length / 2 := by simp; omega
      have e2 : (L.drop (L.length / 2)).length = L.length - L.length / 2 := by simp
      rw [pow_succ] at hl
      have c1 := ih (L.take (L.length / 2)) (by omega)
      have c2 := ih (L.drop (L.length / 2)) (by omega)
      have p1 := (mergeSort_correct a (L.take (L.length / 2))).1.length_eq
      have p2 := (mergeSort_correct a (L.drop (L.length / 2))).1.length_eq
      have m := merge_cost a ((mergeSort (L.take (L.length / 2))).result a)
        ((mergeSort (L.drop (L.length / 2))).result a)
        (by rw [← List.length_pos_iff]; omega) (by rw [← List.length_pos_iff]; omega)
      rw [e1] at c1 p1; rw [e2] at c2 p2
      have s : L.length / 2 * k + (L.length - L.length / 2) * k = L.length * k := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [Nat.mul_succ]
      omega

/-- (b) for a list of `n` positions. -/
theorem mergeSort_cost_log (l : List ι) :
    ((mergeSort l).cost a : ℝ) ≤ l.length * ⌈Real.logb 2 l.length⌉ := by
  have h := mergeSort_cost a (Nat.clog 2 l.length) l (Nat.le_pow_clog (by norm_num) _)
  have e : ⌈Real.logb 2 l.length⌉ = (Nat.clog 2 l.length : ℤ) := by
    have := Real.ceil_logb_natCast (b := 2) (r := (l.length : ℝ)) (by positivity)
    rw [Int.clog_natCast] at this
    exact_mod_cast this
  rw [e]
  exact_mod_cast h

/-! ### Every method -/
section LowerBound
variable {n : ℕ}

/-- A comparison program sorts `n` different numbers if for every such input it returns all
positions, in the order in which their numbers increase. -/
def Sorts (P : Prog (Fin n) (List (Fin n))) : Prop :=
  ∀ a : Fin n → ℝ, Function.Injective a →
    (P.result a).Perm (List.finRange n) ∧ Increasing a (P.result a)

/-- The order of the numbers that a sorted list of positions reveals. -/
noncomputable def decode (l : List (Fin n)) : Equiv.Perm (Fin n) :=
  open Classical in if h : ∃ p : Equiv.Perm (Fin n), l = List.ofFn p.symm then h.choose else 1

theorem decode_eq (p : Equiv.Perm (Fin n)) (l : List (Fin n)) (hl : l.Perm (List.finRange n))
    (hs : l.Pairwise fun i j => p i ≤ p j) : decode l = p := by
  have key : l = List.ofFn p.symm := by
    refine List.Perm.eq_of_pairwise (le := fun i j => p i ≤ p j)
      (fun i j _ _ h h' => p.injective (le_antisymm h h')) hs ?_ ?_
    · rw [List.pairwise_ofFn]
      intro i j h
      simpa using h.le
    · refine hl.trans ?_
      rw [List.perm_ext_iff_of_nodup (List.nodup_finRange n)
        (List.nodup_ofFn.mpr p.symm.injective)]
      intro i
      simp only [List.mem_finRange, List.mem_ofFn, true_iff]
      exact ⟨p i, by simp⟩
  have ex : ∃ q : Equiv.Perm (Fin n), l = List.ofFn q.symm := ⟨p, key⟩
  rw [decode, dite_eq_left ex]
  have h := ex.choose_spec.symm.trans key
  have h' := List.ofFn_injective h
  have : ex.choose.symm = p.symm := Equiv.ext (congrFun h')
  simpa using congrArg Equiv.symm this

/-- A program for sorting, read as a tree of the certified lower bound. -/
noncomputable def toTree : Prog (Fin n) (List (Fin n)) → Complexity.Sorting.Tree n
  | .done l => .done (decode l)
  | .ask i j k => if i = j then .ask i j (toTree (k .eq)) (toTree (k .eq))
      else .ask i j (toTree (k .lt)) (toTree (k .gt))

theorem run_toTree (p : Equiv.Perm (Fin n)) (P : Prog (Fin n) (List (Fin n))) :
    Complexity.Sorting.run p (toTree P) =
      (decode (P.result fun i => ((p i : ℕ) : ℝ)), P.cost fun i => ((p i : ℕ) : ℝ)) := by
  induction P with
  | done l => rfl
  | ask i j k ih =>
    set a : Fin n → ℝ := fun i => ((p i : ℕ) : ℝ) with ha
    have r : (ask i j k).result a = (k (compare (a i) (a j))).result a := rfl
    have c : (ask i j k).cost a = (k (compare (a i) (a j))).cost a + 1 := rfl
    rw [r, c, toTree]
    have cast : ∀ i j, p i < p j ↔ a i < a j := by intro i j; simp [ha]
    by_cases e : i = j
    · subst e
      simp [Complexity.Sorting.run, ih]
    · rw [ite_eq_right e]
      rcases lt_or_gt_of_ne (fun h => e (p.injective h)) with h | h
      · rw [compare_lt_iff_lt.mpr ((cast i j).mp h)]
        simp [Complexity.Sorting.run, ih, h]
      · rw [compare_gt_iff_gt.mpr ((cast j i).mp h)]
        simp [Complexity.Sorting.run, ih, h.not_gt]

/-- The certified lower bound `logic.complexity.sorting` for programs of the model. -/
theorem sorts_cost (hn : 1 ≤ n) (P : Prog (Fin n) (List (Fin n))) (hP : Sorts P) :
    ∃ a : Fin n → ℝ, Function.Injective a ∧
      (n : ℝ) * Real.logb 2 n - n * Real.logb 2 (Real.exp 1) ≤ P.cost a := by
  have inj : ∀ p : Equiv.Perm (Fin n), Function.Injective fun i => ((p i : ℕ) : ℝ) := by
    intro p i j h
    exact p.injective (Fin.ext (Nat.cast_injective h))
  obtain ⟨p, h1, h2⟩ := Complexity.Sorting.sorting hn (toTree P) fun p => by
    rw [run_toTree]
    obtain ⟨x, y⟩ := hP _ (inj p)
    exact decode_eq p _ x (y.imp fun h => Fin.le_def.mpr (Nat.cast_le.mp h))
  rw [run_toTree] at h1
  refine ⟨_, inj p, h2.trans ?_⟩
  exact_mod_cast h1

/-- comb.algorithms.merge-sort.proof. For every input `a` of `n ≥ 1` numbers merge sort returns
all positions, each once, so that the numbers there increase (a), with at most `n ⌈log₂ n⌉`
comparisons (b). Its largest cost `w` for `n` different numbers exists, and every program that
sorts `n` different numbers needs for some input more than `w - 3n` comparisons (c). -/
theorem merge_sort (n : ℕ) (hn : 1 ≤ n) :
    (∀ a : Fin n → ℝ,
      (((mergeSort (List.finRange n)).result a).map a).Perm (List.ofFn a) ∧
      (((mergeSort (List.finRange n)).result a).map a).Pairwise (· ≤ ·) ∧
      ((mergeSort (List.finRange n)).cost a : ℝ) ≤ n * ⌈Real.logb 2 n⌉) ∧
    Sorts (mergeSort (List.finRange n)) ∧
    ∃ w : ℕ, IsGreatest {c | ∃ a : Fin n → ℝ, Function.Injective a ∧
        c = (mergeSort (List.finRange n)).cost a} w ∧
      ∀ P : Prog (Fin n) (List (Fin n)), Sorts P →
        ∃ a : Fin n → ℝ, Function.Injective a ∧ (w : ℝ) - 3 * n < P.cost a := by
  have b : ∀ a : Fin n → ℝ,
      ((mergeSort (List.finRange n)).cost a : ℝ) ≤ n * ⌈Real.logb 2 n⌉ := fun a => by
    simpa using mergeSort_cost_log a (List.finRange n)
  refine ⟨fun a => ?_, fun a _ => mergeSort_correct a _, ?_⟩
  · obtain ⟨p, q⟩ := mergeSort_correct a (List.finRange n)
    refine ⟨?_, List.pairwise_map.mpr q, b a⟩
    rw [List.ofFn_eq_map]
    exact p.map a
  -- Step 4.
  · set S := {c | ∃ a : Fin n → ℝ, Function.Injective a ∧
        c = (mergeSort (List.finRange n)).cost a}
    have ne : S.Nonempty := ⟨_, fun i => ((i : ℕ) : ℝ),
      fun i j h => Fin.ext (Nat.cast_injective h), rfl⟩
    have bdd : BddAbove S := by
      refine ⟨(List.finRange n).length * Nat.clog 2 (List.finRange n).length, ?_⟩
      rintro c ⟨a, -, rfl⟩
      exact mergeSort_cost a _ _ (Nat.le_pow_clog (by norm_num) _)
    have mem := Nat.sSup_mem ne bdd
    refine ⟨sSup S, ⟨mem, fun c hc => le_csSup bdd hc⟩, fun P hP => ?_⟩
    obtain ⟨a, ha, low⟩ := sorts_cost hn P hP
    refine ⟨a, ha, ?_⟩
    obtain ⟨a', -, hw⟩ := mem
    have up := b a'
    rw [← hw] at up
    have np : (0 : ℝ) < n := by exact_mod_cast hn
    have w1 : (n : ℝ) * ⌈Real.logb 2 n⌉ < n * Real.logb 2 n + n := by
      nlinarith [Int.ceil_lt_add_one (Real.logb 2 (n : ℝ))]
    have e4 : Real.logb 2 (Real.exp 1) < 2 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (Real.exp_pos 1)]
      have := Real.exp_one_lt_d9
      norm_num
      linarith
    nlinarith

end LowerBound
end Arche.Lessons.Algorithms.MergeSort
