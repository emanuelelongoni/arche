import Arche.Lessons.Algorithms.Comparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort

namespace Arche.Lessons.Algorithms.Quicksort

open Comparisons Prog

/-! ### The algorithm -/
section Algorithm
variable {ι : Type}

/-- Compare `p` with every entry of the list: the smaller ones and the larger ones, both in their
old order. Neither list is longer than the given one. -/
def split (p : ι) : (l : List ι) →
    Prog ι {r : List ι × List ι // r.1.length ≤ l.length ∧ r.2.length ≤ l.length}
  | [] => pure ⟨([], []), by simp⟩
  | y :: l => do
    let o ← comp p y
    let r ← split p l
    return match o with
      | .gt => ⟨(y :: r.1.1, r.1.2), by have := r.2; simp; omega⟩
      | .eq => ⟨r.1, by have := r.2; simp; omega⟩
      | .lt => ⟨(r.1.1, y :: r.1.2), by have := r.2; simp; omega⟩

/-- The first entry is the pivot; both lists are sorted in the same way. -/
def quicksort : List ι → Prog ι (List ι)
  | [] => pure []
  | [x] => pure [x]
  | p :: y :: l => do
    let r ← split p (y :: l)
    let s ← quicksort r.1.1
    let t ← quicksort r.1.2
    return s ++ p :: t
termination_by l => l.length
decreasing_by all_goals have := r.2; simp only [List.length_cons] at *; omega

end Algorithm

section Run
variable {ι : Type} (a : ι → ℝ)

/-- The entries with a number smaller than that at `p`. -/
noncomputable def small (p : ι) (l : List ι) : List ι := l.filter fun y => a y < a p
/-- The entries with a number larger than that at `p`. -/
noncomputable def large (p : ι) (l : List ι) : List ι := l.filter fun y => a p < a y

theorem split_run (p : ι) (l : List ι) :
    ((split p l).result a).1 = (small a p l, large a p l) ∧
      (split p l).log a = l.map fun y => (p, y) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons y l ih =>
    simp only [split, result_bind, result_comp, result_pure, log_bind, log_comp, log_pure, ih.2]
    refine ⟨?_, by simp⟩
    rcases h : compare (a p) (a y) with _ | _ | _
    · have h := compare_lt_iff_lt.mp h
      simp [ih.1, small, large, h, h.not_gt]
    · have h := compare_eq_iff_eq.mp h
      simp [ih.1, small, large, h]
    · have h := compare_gt_iff_gt.mp h
      simp [ih.1, small, large, h, h.not_gt]

theorem run_cons (p : ι) (l : List ι) :
    (quicksort (p :: l)).result a =
      (quicksort (small a p l)).result a ++ p :: (quicksort (large a p l)).result a ∧
    (quicksort (p :: l)).log a = (l.map fun y => (p, y)) ++
      ((quicksort (small a p l)).log a ++ (quicksort (large a p l)).log a) := by
  rcases l with _ | ⟨y, l⟩
  · simp [quicksort, small, large]
  · obtain ⟨h1, h2⟩ := split_run a p (y :: l)
    rw [quicksort]
    simp [h1, h2]

/-- Induction along the calls of quicksort. -/
theorem calls {M : List ι → Prop} (nil : M [])
    (cons : ∀ p l, M (small a p l) → M (large a p l) → M (p :: l)) (l : List ι) : M l := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases l with _ | ⟨p, l⟩
    · exact nil
    · have s1 : (small a p l).length ≤ l.length := List.length_filter_le ..
      have s2 : (large a p l).length ≤ l.length := List.length_filter_le ..
      simp only [List.length_cons] at h
      exact cons p l (ih _ (by omega) _ rfl) (ih _ (by omega) _ rfl)

/-- Quicksort sorts: the result has the same entries, and their numbers increase. -/
theorem quicksort_correct (ha : Function.Injective a) (l : List ι) (hl : l.Nodup) :
    ((quicksort l).result a).Perm l ∧ ((quicksort l).result a).Pairwise fun i j => a i < a j := by
  induction l using calls a with
  | nil => simp [quicksort]
  | cons p l ih1 ih2 =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨p1, q1⟩ := ih1 (hl.filter _)
    obtain ⟨p2, q2⟩ := ih2 (hl.filter _)
    rw [(run_cons a p l).1]
    constructor
    · refine List.perm_middle.trans (List.Perm.cons p ((p1.append p2).trans ?_))
      have : large a p l = l.filter fun y => ! decide (a y < a p) :=
        List.filter_congr fun y m => by
          have : a y ≠ a p := ha.ne fun e => hp (e ▸ m)
          rcases lt_or_gt_of_ne this with h | h <;> simp [h, h.not_gt]
      rw [this]
      exact List.filter_append_perm ..
    · have m1 : ∀ x ∈ (quicksort (small a p l)).result a, a x < a p := fun x hx => by
        simpa using (List.mem_filter.mp (p1.mem_iff.mp hx)).2
      have m2 : ∀ x ∈ (quicksort (large a p l)).result a, a p < a x := fun x hx => by
        simpa using (List.mem_filter.mp (p2.mem_iff.mp hx)).2
      refine List.pairwise_append.mpr ⟨q1, List.pairwise_cons.mpr ⟨m2, q2⟩, fun x hx y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact m1 x hx
      · exact (m1 x hx).trans (m2 y hy)

/-- Only the numbers that stand in the list matter, not their names. -/
theorem cost_map {κ : Type} (g : κ → ι) (l : List κ) :
    (quicksort l).cost (a ∘ g) = (quicksort (l.map g)).cost a := by
  induction l using calls (a ∘ g) with
  | nil => simp [quicksort]
  | cons p l ih1 ih2 =>
    have e1 : small a (g p) (l.map g) = (small (a ∘ g) p l).map g := by
      simp [small, List.filter_map, Function.comp_def]
    have e2 : large a (g p) (l.map g) = (large (a ∘ g) p l).map g := by
      simp [large, List.filter_map, Function.comp_def]
    rw [← length_log, ← length_log, List.map_cons, (run_cons _ p l).2, (run_cons a (g p) _).2]
    simp only [List.length_append, List.length_map, length_log, ih1, ih2, e1, e2]

/-! ### Step 1: which pairs are compared -/

/-- Only different entries of the list are compared. -/
theorem log_mem (l : List ι) (hl : l.Nodup) :
    ∀ q ∈ (quicksort l).log a, q.1 ∈ l ∧ q.2 ∈ l ∧ q.1 ≠ q.2 := by
  induction l using calls a with
  | nil => simp [quicksort]
  | cons p l ih1 ih2 =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    intro q hq
    rw [(run_cons a p l).2] at hq
    rcases List.mem_append.mp hq with m | m
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp m
      exact ⟨by simp, List.mem_cons_of_mem _ hy, fun e => hp ((show p = y from e) ▸ hy)⟩
    · rcases List.mem_append.mp m with m | m
      · obtain ⟨x, y, z⟩ := ih1 (hl.filter _) q m
        exact ⟨List.mem_cons_of_mem _ (List.mem_of_mem_filter x),
          List.mem_cons_of_mem _ (List.mem_of_mem_filter y), z⟩
      · obtain ⟨x, y, z⟩ := ih2 (hl.filter _) q m
        exact ⟨List.mem_cons_of_mem _ (List.mem_of_mem_filter x),
          List.mem_cons_of_mem _ (List.mem_of_mem_filter y), z⟩

variable [DecidableEq ι]

/-- How often `i` and `j` are compared, in either order. -/
def times (i j : ι) (L : List (ι × ι)) : ℕ := L.countP fun q => q = (i, j) ∨ q = (j, i)

/-- The first entry of the list whose number is one of those from `a i` to `a j`. -/
noncomputable def firstBetween (i j : ι) (l : List ι) : Option ι :=
  l.find? fun x => a i ≤ a x ∧ a x ≤ a j

omit [DecidableEq ι] in
theorem first_filter (i j : ι) (l : List ι) (f : ι → Bool)
    (h : ∀ x, a i ≤ a x → a x ≤ a j → f x = true) :
    firstBetween a i j (l.filter f) = firstBetween a i j l := by
  unfold firstBetween
  rw [List.find?_filter]
  congr 1
  funext x
  by_cases m : a i ≤ a x ∧ a x ≤ a j
  · simp [m, h x m.1 m.2]
  · simp [m]

theorem times_zero (i j : ι) (L : List (ι × ι)) (h : ∀ q ∈ L, q ≠ (i, j) ∧ q ≠ (j, i)) :
    times i j L = 0 :=
  List.countP_eq_zero.mpr fun q hq => by simpa using h q hq

/-- The pivot `i` or `j` is compared exactly once with the other one. -/
theorem times_pivot (i j p : ι) (l : List ι) (hl : l.Nodup) (hij : i ≠ j)
    (h : p = i ∧ j ∈ l ∨ p = j ∧ i ∈ l) : times i j (l.map fun y => (p, y)) = 1 := by
  unfold times
  rw [List.countP_map]
  rcases h with ⟨rfl, m⟩ | ⟨rfl, m⟩
  · rw [← List.count_eq_one_of_mem hl m, List.count]
    exact List.countP_congr fun y _ => by simp [hij]
  · rw [← List.count_eq_one_of_mem hl m, List.count]
    exact List.countP_congr fun y _ => by simp [Ne.symm hij]

/-- Step 1. `i` and `j` are compared once if the first of the numbers from `a i` to `a j` in the
list is one of these two, and never otherwise. -/
theorem compared (l : List ι) (hl : l.Nodup) (i j : ι) (hi : i ∈ l)
    (hj : j ∈ l) (hij : a i < a j) : times i j ((quicksort l).log a) =
      if firstBetween a i j l = some i ∨ firstBetween a i j l = some j then 1 else 0 := by
  have ne : i ≠ j := fun e => hij.ne (congrArg a e)
  induction l using calls a with
  | nil => simp at hi
  | cons p l ih1 ih2 =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    have outS : ∀ x, ¬ a x < a p → ∀ q ∈ (quicksort (small a p l)).log a, q.1 ≠ x ∧ q.2 ≠ x := by
      intro x hx q hq
      obtain ⟨u, v, -⟩ := log_mem a _ (hl.filter _) q hq
      constructor <;> rintro rfl
      · exact hx (by simpa using (List.mem_filter.mp u).2)
      · exact hx (by simpa using (List.mem_filter.mp v).2)
    have outL : ∀ x, ¬ a p < a x → ∀ q ∈ (quicksort (large a p l)).log a, q.1 ≠ x ∧ q.2 ≠ x := by
      intro x hx q hq
      obtain ⟨u, v, -⟩ := log_mem a _ (hl.filter _) q hq
      constructor <;> rintro rfl
      · exact hx (by simpa using (List.mem_filter.mp u).2)
      · exact hx (by simpa using (List.mem_filter.mp v).2)
    have zi : ∀ L : List (ι × ι), (∀ q ∈ L, q.1 ≠ i ∧ q.2 ≠ i) → times i j L = 0 := fun L h =>
      times_zero i j L fun q hq => ⟨fun e => (h q hq).1 (by rw [e]), fun e => (h q hq).2 (by rw [e])⟩
    have zj : ∀ L : List (ι × ι), (∀ q ∈ L, q.1 ≠ j ∧ q.2 ≠ j) → times i j L = 0 := fun L h =>
      times_zero i j L fun q hq => ⟨fun e => (h q hq).2 (by rw [e]), fun e => (h q hq).1 (by rw [e])⟩
    have app : times i j ((quicksort (p :: l)).log a) = times i j (l.map fun y => (p, y)) +
        (times i j ((quicksort (small a p l)).log a) +
          times i j ((quicksort (large a p l)).log a)) := by
      rw [(run_cons a p l).2]; simp only [times, List.countP_append]
    have piv0 : p ≠ i → p ≠ j → times i j (l.map fun y => (p, y)) = 0 := fun h1 h2 =>
      times_zero i j _ fun q hq => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hq
        exact ⟨fun e => h1 (congrArg Prod.fst e), fun e => h2 (congrArg Prod.fst e)⟩
    rw [app]
    by_cases between : a i ≤ a p ∧ a p ≤ a j
    -- the pivot is one of the numbers from `a i` to `a j`
    · have f : firstBetween a i j (p :: l) = some p := by
        simp [firstBetween, between.1, between.2]
      rw [f]
      by_cases pi : p = i
      · subst pi
        rw [times_pivot p j p l hl ne (.inl ⟨rfl, (List.mem_cons.mp hj).resolve_left ne.symm⟩),
          zi _ (outS p (lt_irrefl _)), zi _ (outL p (lt_irrefl _))]
        simp
      by_cases pj : p = j
      · subst pj
        rw [times_pivot i p p l hl ne (.inr ⟨rfl, (List.mem_cons.mp hi).resolve_left ne⟩),
          zj _ (outS p (lt_irrefl _)), zj _ (outL p (lt_irrefl _))]
        simp
      · rw [piv0 pi pj, zj _ (outS j between.2.not_gt), zi _ (outL i between.1.not_gt)]
        simp [pi, pj]
    -- otherwise all these numbers stay together
    · have pi : p ≠ i := fun e => between (by rw [e]; exact ⟨le_rfl, hij.le⟩)
      have pj : p ≠ j := fun e => between (by rw [e]; exact ⟨hij.le, le_rfl⟩)
      have hi := (List.mem_cons.mp hi).resolve_left pi.symm
      have hj := (List.mem_cons.mp hj).resolve_left pj.symm
      have f : firstBetween a i j (p :: l) = firstBetween a i j l := by
        unfold firstBetween
        rw [List.find?_cons_of_neg]
        simpa using between
      rw [f, piv0 pi pj]
      by_cases c : a i ≤ a p
      -- the pivot is larger than all of them
      · have c' : a j < a p := lt_of_not_ge fun h => between ⟨c, h⟩
        rw [zj _ (outL j c'.not_gt), ih1 (hl.filter _)
          (List.mem_filter.mpr ⟨hi, by simpa using hij.trans c'⟩)
          (List.mem_filter.mpr ⟨hj, by simpa using c'⟩), small, first_filter]
        · simp
        · intro x _ h; simpa using h.trans_lt c'
      -- the pivot is smaller than all of them
      · have c' : a p < a i := not_le.mp c
        rw [zi _ (outS i c'.not_gt), ih2 (hl.filter _)
          (List.mem_filter.mpr ⟨hi, by simpa using c'⟩)
          (List.mem_filter.mpr ⟨hj, by simpa using c'.trans hij⟩), large, first_filter]
        · simp
        · intro x h _; simpa using c'.trans_le h

end Run

/-! ### All pairs -/
section Pairs
variable {n : ℕ}

/-- The pairs `i < j`. -/
def ordered (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 < q.2

theorem length_eq_sum (L : List (Fin n × Fin n)) (h : ∀ q ∈ L, q.1 ≠ q.2) :
    L.length = ∑ q ∈ ordered n, times q.1 q.2 L := by
  induction L with
  | nil => simp [times]
  | cons r L ih =>
    have ih := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hr := h r List.mem_cons_self
    simp only [times, List.countP_cons, Finset.sum_add_distrib, List.length_cons] at ih ⊢
    rw [← ih]
    congr 1
    symm
    rcases lt_or_gt_of_ne hr with l | l
    · rw [Finset.sum_eq_single r]
      · simp
      · rintro ⟨u, v⟩ hq hne
        have hq : u < v := (Finset.mem_filter.mp hq).2
        have : r ≠ (v, u) := by rintro rfl; exact hq.not_gt l
        simp [Ne.symm hne, this]
      · intro m; exact absurd (show _ ∈ ordered n from Finset.mem_filter.mpr ⟨Finset.mem_univ _, l⟩) m
    · rw [Finset.sum_eq_single (r.2, r.1)]
      · simp
      · rintro ⟨u, v⟩ hq hne
        have hq : u < v := (Finset.mem_filter.mp hq).2
        have h1 : r ≠ (u, v) := by rintro rfl; exact hq.not_gt l
        have h2 : r ≠ (v, u) := by rintro rfl; exact hne rfl
        simp [h1, h2]
      · intro m; exact absurd (show _ ∈ ordered n from Finset.mem_filter.mpr ⟨Finset.mem_univ _, l⟩) m

theorem card_ordered (n : ℕ) : (ordered n).card = n * (n - 1) / 2 := by
  rw [← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range (fun i => i) n]
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (by intro x _; simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.card_Iio j]
  refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
  · intro q hq
    simp only [ordered, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact Finset.mem_Iio.mpr (hq.2 ▸ hq.1)
  · intro q hq r hr e
    exact Prod.ext e ((Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm)
  · intro i hi
    exact ⟨(i, j), by simpa [ordered] using hi, rfl⟩

/-- The list in which the numbers `z 0 < z 1 < ⋯` stand in the order `σ`. -/
def order (σ : Equiv.Perm (Fin n)) : List (Fin n) := (List.finRange n).map σ

theorem order_nodup (σ : Equiv.Perm (Fin n)) : (order σ).Nodup :=
  (List.nodup_finRange n).map σ.injective
theorem mem_order (σ : Equiv.Perm (Fin n)) (i : Fin n) : i ∈ order σ :=
  List.mem_map.mpr ⟨σ.symm i, List.mem_finRange _, by simp⟩

/-- The first number of the list that belongs to `S`. -/
def firstIn (S : Finset (Fin n)) (l : List (Fin n)) : Option (Fin n) := l.find? (· ∈ S)

theorem cost_eq_sum (z : Fin n → ℝ) (hz : StrictMono z) (σ : Equiv.Perm (Fin n)) :
    (quicksort (order σ)).cost z = ∑ q ∈ ordered n,
      if firstIn (Finset.Icc q.1 q.2) (order σ) = some q.1 ∨
        firstIn (Finset.Icc q.1 q.2) (order σ) = some q.2 then 1 else 0 := by
  rw [← length_log, length_eq_sum _ fun q hq => (log_mem z _ (order_nodup σ) q hq).2.2]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [compared z _ (order_nodup σ) _ _ (mem_order σ _) (mem_order σ _)
    (hz (Finset.mem_filter.mp hq).2)]
  have : firstBetween z q.1 q.2 (order σ) = firstIn (Finset.Icc q.1 q.2) (order σ) := by
    unfold firstBetween firstIn
    congr 1
    funext x
    simp [hz.le_iff_le]
  rw [this]

/-! ### Step 2: the probability for one pair -/

theorem first_swap (S : Finset (Fin n)) (s t : Fin n) (hs : s ∈ S) (ht : t ∈ S)
    (σ : Equiv.Perm (Fin n)) :
    firstIn S (order (Equiv.swap s t * σ)) = (firstIn S (order σ)).map (Equiv.swap s t) := by
  have e : order (Equiv.swap s t * σ) = (order σ).map (Equiv.swap s t) := by
    simp [order, List.map_map, Equiv.Perm.coe_mul]
  rw [e, firstIn, List.find?_map, firstIn]
  congr 2
  funext x
  simp only [Function.comp, decide_eq_decide]
  by_cases h1 : x = s
  · subst h1; simp [hs, ht]
  by_cases h2 : x = t
  · subst h2; simp [hs, ht]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Each element of `S` is equally likely to stand first among the elements of `S`. -/
theorem first_count (S : Finset (Fin n)) (s : Fin n) (hs : s ∈ S) :
    S.card * (Finset.univ.filter fun σ => firstIn S (order σ) = some s).card = n.factorial := by
  have same : ∀ t ∈ S, (Finset.univ.filter fun σ => firstIn S (order σ) = some t).card =
      (Finset.univ.filter fun σ => firstIn S (order σ) = some s).card := by
    intro t ht
    refine Finset.card_bij (fun σ _ => Equiv.swap s t * σ) ?_ ?_ ?_
    · intro σ h
      have h := (Finset.mem_filter.mp h).2
      simp [first_swap S s t hs ht, h]
    · intro σ _ τ _ e; exact mul_left_cancel e
    · intro σ h
      have h := (Finset.mem_filter.mp h).2
      exact ⟨Equiv.swap s t * σ, by simp [first_swap S s t hs ht, h], by
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
  have total : ∑ t ∈ S, (Finset.univ.filter fun σ => firstIn S (order σ) = some t).card =
      n.factorial := by
    rw [← Finset.card_biUnion]
    · have e : n.factorial = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rw [e]
      congr 1
      refine Finset.eq_univ_iff_forall.mpr fun σ => ?_
      have : (firstIn S (order σ)).isSome := by
        rw [firstIn, List.find?_isSome]
        exact ⟨s, mem_order σ s, by simpa using hs⟩
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp this
      exact Finset.mem_biUnion.mpr ⟨t, by simpa using List.find?_some ht, by simpa using ht⟩
    · intro t _ u _ ne
      refine Finset.disjoint_filter.mpr fun σ _ h1 h2 => ne ?_
      exact Option.some_injective _ (h1.symm.trans h2)
  rw [Finset.sum_congr rfl same, Finset.sum_const, smul_eq_mul] at total
  exact total

/-- Step 2. Among all orders the part `2 / (j - i + 1)` leads to a comparison. -/
theorem probability (q : Fin n × Fin n) (hq : q ∈ ordered n) :
    (∑ σ : Equiv.Perm (Fin n), (if firstIn (Finset.Icc q.1 q.2) (order σ) = some q.1 ∨
        firstIn (Finset.Icc q.1 q.2) (order σ) = some q.2 then 1 else 0 : ℝ)) / n.factorial =
      2 / ((q.2 - q.1 + 1 : ℕ) : ℝ) := by
  have lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
  set S := Finset.Icc q.1 q.2 with hS
  have cS : S.card = (q.2 - q.1 + 1 : ℕ) := by
    rw [hS, Fin.card_Icc]; have := Fin.lt_def.mp lt; omega
  have c1 := first_count S q.1 (Finset.mem_Icc.mpr ⟨le_rfl, lt.le⟩)
  have c2 := first_count S q.2 (Finset.mem_Icc.mpr ⟨lt.le, le_rfl⟩)
  rw [Finset.sum_boole, Finset.filter_or, Finset.card_union_of_disjoint, ← cS]
  · have p : (0 : ℝ) < S.card := by rw [cS]; positivity
    have f : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [div_eq_div_iff f.ne' p.ne', Nat.cast_add]
    have c1 := congrArg (Nat.cast (R := ℝ)) c1
    have c2 := congrArg (Nat.cast (R := ℝ)) c2
    rw [Nat.cast_mul] at c1 c2
    linarith
  · refine Finset.disjoint_filter.mpr fun σ _ h1 h2 => lt.ne ?_
    exact Option.some_injective _ (h1.symm.trans h2)

/-! ### Steps 3 and 4: the sum -/

/-- There are `n + 1 - d` pairs with `j - i + 1 = d`. -/
theorem card_distance (d : ℕ) (h2 : 2 ≤ d) (hd : d ≤ n) :
    ((ordered n).filter fun q => (q.2 - q.1 + 1 : ℕ) = d).card = n + 1 - d := by
  rw [← Finset.card_range (n + 1 - d)]
  refine Finset.card_bij (fun q _ => (q.1 : ℕ)) ?_ ?_ ?_
  · intro q hq
    obtain ⟨h, e⟩ := Finset.mem_filter.mp hq
    have := Fin.lt_def.mp (Finset.mem_filter.mp h).2
    have := q.2.isLt
    exact Finset.mem_range.mpr (by omega)
  · intro q hq r hr e
    obtain ⟨h, e1⟩ := Finset.mem_filter.mp hq
    obtain ⟨h', e2⟩ := Finset.mem_filter.mp hr
    have := Fin.lt_def.mp (Finset.mem_filter.mp h).2
    have := Fin.lt_def.mp (Finset.mem_filter.mp h').2
    exact Prod.ext (Fin.ext e) (Fin.ext (by omega))
  · intro i hi
    have := Finset.mem_range.mp hi
    refine ⟨(⟨i, by omega⟩, ⟨i + d - 1, by omega⟩), ?_, rfl⟩
    simp only [ordered, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega

/-- `H_n = 1 + 1/2 + ⋯ + 1/n`. -/
noncomputable def H (n : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 n, 1 / (d : ℝ)

/-- Step 3, the sum over all pairs. -/
theorem sum_pairs (hn : 1 ≤ n) :
    ∑ q ∈ ordered n, 2 / ((q.2 - q.1 + 1 : ℕ) : ℝ) = 2 * (n + 1) * H n - 4 * n := by
  have maps : ∀ q ∈ ordered n, (q.2 - q.1 + 1 : ℕ) ∈ Finset.Icc 2 n := by
    intro q hq
    have := Fin.lt_def.mp (Finset.mem_filter.mp hq).2
    have := q.2.isLt
    exact Finset.mem_Icc.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  have step : ∀ d ∈ Finset.Icc 2 n,
      ∑ q ∈ (ordered n).filter (fun q => (q.2 - q.1 + 1 : ℕ) = d),
        2 / ((q.2 - q.1 + 1 : ℕ) : ℝ) = 2 * (n + 1) * (1 / (d : ℝ)) - 2 := by
    intro d hd
    obtain ⟨h2, hd⟩ := Finset.mem_Icc.mp hd
    rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const,
      card_distance d h2 hd, nsmul_eq_mul, Nat.cast_sub (by omega)]
    have : (d : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [Finset.sum_congr rfl step, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Icc, nsmul_eq_mul]
  have h : H n = 1 + ∑ d ∈ Finset.Icc 2 n, 1 / (d : ℝ) := by
    rw [H, ← Finset.add_sum_Ioc_eq_sum_Icc hn]
    simp [← Finset.Icc_succ_left_eq_Ioc]
  rw [h, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Step 4. `1/d` is at most the integral of `1/x` from `d - 1` to `d`, so `H_n ≤ 1 + ln n`. -/
theorem H_le (hn : 1 ≤ n) : H n ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [H]
  | succ n hn ih =>
    have np : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : H (n + 1) = H n + 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [H, Finset.sum_Icc_succ_top (by omega)]; rfl
    have int : 1 / ((n + 1 : ℕ) : ℝ) ≤ ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), 1 / x := by
      have le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) le
        (f := fun _ => 1 / ((n + 1 : ℕ) : ℝ)) (g := fun x => 1 / x)
        intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_one_div (fun x hx => by
          rw [Set.uIcc_of_le le] at hx; exact (np.trans_le hx.1).ne') continuousOn_id)
        (fun x hx => one_div_le_one_div_of_le (np.trans_le hx.1) hx.2)
      simpa using this
    rw [integral_one_div_of_pos np (by positivity), Real.log_div (by positivity) np.ne'] at int
    rw [hs]
    linarith

theorem bound (hn : 1 ≤ n) : 2 * (n + 1) * H n - 4 * n ≤ 2 * n * Real.log n := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have h := H_le hn
  have l := Real.log_le_sub_one_of_pos np
  nlinarith

/-! ### The theorem -/

/-- Any order of the numbers is an order of the increasing list. -/
theorem cost_sorted (a : Fin n → ℝ) (ha : Function.Injective a) :
    ∃ (z : Fin n → ℝ) (τ : Equiv.Perm (Fin n)), StrictMono z ∧ (StrictMono a → z = a ∧ τ = 1) ∧
      ∀ σ : Equiv.Perm (Fin n), (quicksort (List.finRange n)).cost (a ∘ σ) =
        (quicksort (order (τ * σ))).cost z := by
  by_cases s : StrictMono a
  · exact ⟨a, 1, s, fun _ => ⟨rfl, rfl⟩, fun σ => by rw [cost_map, one_mul]; rfl⟩
  · refine ⟨a ∘ Tuple.sort a, (Tuple.sort a)⁻¹,
      (Tuple.monotone_sort a).strictMono_of_injective (ha.comp (Tuple.sort a).injective),
      fun h => absurd h s, fun σ => ?_⟩
    have : a ∘ σ = (a ∘ Tuple.sort a) ∘ ((Tuple.sort a)⁻¹ * σ : Equiv.Perm (Fin n)) := by
      funext i; simp
    rw [this, cost_map]; rfl

/-- comb.algorithms.quicksort.proof. Quicksort sorts every list of `n` different numbers. For
`n ≥ 1` the average number of comparisons over the `n!` orders of given numbers is exactly
`2 (n + 1) H_n - 4 n` (a), which is at most `2 n ln n` (b); no list needs more than
`n (n - 1) / 2` comparisons, and an increasing list needs exactly that many (c). -/
theorem quicksort_cost (n : ℕ) :
    (∀ a : Fin n → ℝ, Function.Injective a →
      ((quicksort (List.finRange n)).result a).Perm (List.finRange n) ∧
      ((quicksort (List.finRange n)).result a).Pairwise fun i j => a i < a j) ∧
    (1 ≤ n → ∀ a : Fin n → ℝ, Function.Injective a →
      (∑ σ : Equiv.Perm (Fin n), ((quicksort (List.finRange n)).cost (a ∘ σ) : ℝ)) / n.factorial =
        2 * (n + 1) * H n - 4 * n) ∧
    (1 ≤ n → 2 * (n + 1) * H n - 4 * n ≤ 2 * n * Real.log n) ∧
    (∀ a : Fin n → ℝ, Function.Injective a →
      (quicksort (List.finRange n)).cost a ≤ n * (n - 1) / 2) ∧
    ∀ a : Fin n → ℝ, StrictMono a →
      (quicksort (List.finRange n)).cost a = n * (n - 1) / 2 := by
  refine ⟨fun a ha => quicksort_correct a ha _ (List.nodup_finRange n), fun hn a ha => ?_,
    bound, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨z, τ, hz, -, h⟩ := cost_sorted a ha
    simp only [h]
    have re := Equiv.sum_comp (Equiv.mulLeft τ) fun σ => ((quicksort (order σ)).cost z : ℝ)
    simp only [Equiv.coe_mulLeft] at re
    rw [re, ← sum_pairs hn]
    simp only [cost_eq_sum z hz, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    -- the expectation of the sum is the sum of the expectations
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun q hq => probability q hq
  · obtain ⟨z, τ, hz, -, h⟩ := cost_sorted a ha
    have h := h 1
    rw [Equiv.Perm.coe_one, Function.comp_id] at h
    rw [h, cost_eq_sum z hz, ← card_ordered, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun q _ => by split_ifs <;> simp
  · have h := cost_map a (1 : Equiv.Perm (Fin n)) (List.finRange n)
    rw [Equiv.Perm.coe_one, Function.comp_id] at h
    rw [h, ← card_ordered, Finset.card_eq_sum_ones]
    refine (cost_eq_sum a ha 1).trans (Finset.sum_congr rfl fun q hq => ?_)
    have lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    -- the smallest of the numbers stands first
    have first : firstIn (Finset.Icc q.1 q.2) (order 1) = some q.1 := by
      have srt : (order (1 : Equiv.Perm (Fin n))).Pairwise (· < ·) := by
        simpa [order] using List.pairwise_lt_finRange n
      have mem := mem_order (1 : Equiv.Perm (Fin n)) q.1
      generalize order (1 : Equiv.Perm (Fin n)) = L at srt mem
      induction L with
      | nil => simp at mem
      | cons x L ih =>
        obtain ⟨hx, srt⟩ := List.pairwise_cons.mp srt
        by_cases e : q.1 = x
        · subst e; simp [firstIn, lt.le]
        · have m := (List.mem_cons.mp mem).resolve_left e
          have := ih srt m
          unfold firstIn at this ⊢
          rw [List.find?_cons_of_neg, this]
          simp [(hx _ m)]
    simp [first]

end Pairs
end Arche.Lessons.Algorithms.Quicksort
