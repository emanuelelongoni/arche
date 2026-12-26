import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

/-!
# Two lists that share out all numbers

The proof of `cat.sides.two-lists`: a walk of steps to the right and steps up is built from `f`,
its steps are numbered, and the numbers of the two kinds of steps are the two lists.
-/

namespace Arche.Lessons.Next.N6Sides.Lists

/-- The maps `f` of the statement: `f 0 = 0`, `f` does not decrease and has no bound. -/
structure Staircase (f : ℕ → ℕ) : Prop where
  zero : f 0 = 0
  step : ∀ m, f m ≤ f (m + 1)
  unbounded : ∀ y, ∃ m, y < f m

/-- `g y` is the greatest `m` with `f m ≤ y`. -/
def IsOther (f g : ℕ → ℕ) : Prop := ∀ y, IsGreatest {m | f m ≤ y} (g y)

/-- The list `e 0, e 1, …` runs through the set `A` in increasing order. -/
def RunsThrough (e : ℕ → ℕ) (A : Set ℕ) : Prop := StrictMono e ∧ Set.range e = A

variable {f g : ℕ → ℕ}

theorem Staircase.mono (hf : Staircase f) : Monotone f := monotone_nat_of_le_succ hf.step

/-- The greatest `m` with `f m ≤ y` exists. -/
theorem exists_other (hf : Staircase f) : ∃ g, IsOther f g := by
  have h : ∀ y, ∃ m, IsGreatest {m | f m ≤ y} m := fun y => by
    obtain ⟨M, hM⟩ := hf.unbounded y
    have hb : BddAbove {m | f m ≤ y} := ⟨M, fun m (hm : f m ≤ y) => by
      by_contra hlt
      have := hf.mono (not_le.1 hlt).le
      omega⟩
    have hne : {m | f m ≤ y}.Nonempty := ⟨0, by simp [hf.zero]⟩
    exact ⟨_, Nat.sSup_mem hne hb, fun m hm => le_csSup hb hm⟩
  exact ⟨fun y => (h y).choose, fun y => (h y).choose_spec⟩

/-- `f m ≤ y` if and only if `m ≤ g y`. -/
theorem le_iff (hf : Staircase f) (hg : IsOther f g) (m y : ℕ) : f m ≤ y ↔ m ≤ g y :=
  ⟨fun h => (hg y).2 h, fun h => (hf.mono h).trans (hg y).1⟩

/-! ### Step 1: the walk -/

/-- The place after `k` steps: the number of steps to the right and the number of steps up.
From `(r, u)` the walk goes to the right if `f (r + 1) ≤ u`, and up otherwise. -/
def walk (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => if f ((walk f k).1 + 1) ≤ (walk f k).2 then ((walk f k).1 + 1, (walk f k).2)
      else ((walk f k).1, (walk f k).2 + 1)

/-- The step with the number `k + 1` goes to the right. -/
def Right (f : ℕ → ℕ) (k : ℕ) : Prop := f ((walk f k).1 + 1) ≤ (walk f k).2

instance (f : ℕ → ℕ) : DecidablePred (Right f) := fun _ => Nat.decLe _ _

theorem walk_right {k : ℕ} (h : Right f k) :
    walk f (k + 1) = ((walk f k).1 + 1, (walk f k).2) := by
  rw [walk]; exact ite_eq_left h

theorem walk_up {k : ℕ} (h : ¬ Right f k) :
    walk f (k + 1) = ((walk f k).1, (walk f k).2 + 1) := by
  rw [walk]; exact ite_eq_right h

/-- The coordinates count the steps of the two kinds among the first `k`. -/
theorem walk_count (f : ℕ → ℕ) (k : ℕ) :
    walk f k = (Nat.count (Right f) k, Nat.count (fun i => ¬ Right f i) k) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    by_cases h : Right f k
    · rw [walk_right h, Nat.count_succ, Nat.count_succ, ite_eq_left h, ite_eq_right (not_not.2 h), ih]; rfl
    · rw [walk_up h, Nat.count_succ, Nat.count_succ, ite_eq_right h, ite_eq_left h, ih]; rfl

/-- The number of a step is the number of all steps up to it. -/
theorem walk_sum (f : ℕ → ℕ) (k : ℕ) : (walk f k).1 + (walk f k).2 = k := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    by_cases h : Right f k
    · rw [walk_right h]; dsimp only; omega
    · rw [walk_up h]; dsimp only; omega

theorem walk_mono (f : ℕ → ℕ) : Monotone (walk f) := by
  refine monotone_nat_of_le_succ fun k => ?_
  by_cases h : Right f k
  · rw [walk_right h]; exact ⟨Nat.le_succ _, le_rfl⟩
  · rw [walk_up h]; exact ⟨le_rfl, Nat.le_succ _⟩

/-- The walk never goes higher than `f (r + 1)`. -/
theorem walk_le (hf : Staircase f) (k : ℕ) : (walk f k).2 ≤ f ((walk f k).1 + 1) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    by_cases h : Right f k
    · rw [walk_right h]; exact ih.trans (hf.step _)
    · rw [walk_up h]; exact not_le.1 h

/-- Exactly `f m` steps up come before the `m`-th step to the right. -/
theorem ups_before (hf : Staircase f) {k m : ℕ} (h : Right f k) (hm : (walk f k).1 + 1 = m) :
    (walk f k).2 = f m := by
  subst hm; exact le_antisymm (walk_le hf k) h

/-- There are infinitely many steps to the right, because after finitely many steps up the height
`f (r + 1)` is reached. -/
theorem many_right (f : ℕ → ℕ) (N : ℕ) : ∃ k ≥ N, Right f k := by
  by_contra hno
  push Not at hno
  have h : ∀ j, walk f (N + j) = ((walk f N).1, (walk f N).2 + j) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [← add_assoc, walk_up (hno _ (Nat.le_add_right _ _)), ih, add_assoc]
  refine hno (N + f ((walk f N).1 + 1)) (Nat.le_add_right _ _) ?_
  rw [Right, h]
  exact Nat.le_add_left _ _

/-- There are infinitely many steps up, because `f` has no bound. -/
theorem many_up (hf : Staircase f) (N : ℕ) : ∃ k ≥ N, ¬ Right f k := by
  by_contra hno
  push Not at hno
  have h : ∀ j, walk f (N + j) = ((walk f N).1 + j, (walk f N).2) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [← add_assoc, walk_right (hno _ (Nat.le_add_right _ _)), ih, add_assoc]
  obtain ⟨M, hM⟩ := hf.unbounded (walk f N).2
  have h1 := hno (N + M) (Nat.le_add_right _ _)
  rw [Right, h] at h1
  have h2 : f M ≤ f ((walk f N).1 + M + 1) := hf.mono (by omega)
  dsimp only at h1
  omega

/-- The `m`-th step to the right exists. -/
theorem exists_right (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) : ∃ k, Right f k ∧ (walk f k).1 + 1 = m := by
  have hinf : (Set.ofPred (Right f)).Infinite := Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => by
    obtain ⟨k, hk, h⟩ := many_right f (N + 1)
    have := hN h
    omega
  refine ⟨Nat.nth (Right f) (m - 1), Nat.nth_mem_of_infinite hinf _, ?_⟩
  rw [walk_count]
  dsimp only
  rw [Nat.count_nth_of_infinite hinf]
  omega

/-- The `n`-th step up exists. -/
theorem exists_up (hf : Staircase f) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k, ¬ Right f k ∧ (walk f k).2 + 1 = n := by
  have hinf : (Set.ofPred (fun i => ¬ Right f i)).Infinite :=
    Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => by
      obtain ⟨k, hk, h⟩ := many_up hf (N + 1)
      have := hN h
      omega
  refine ⟨Nat.nth (fun i => ¬ Right f i) (n - 1), Nat.nth_mem_of_infinite hinf _, ?_⟩
  rw [walk_count]
  dsimp only
  rw [Nat.count_nth_of_infinite hinf]
  omega

/-- The `m`-th step to the right comes before the `n`-th step up if and only if `m ≤ g (n - 1)`. -/
theorem before_iff (hf : Staircase f) (hg : IsOther f g) {k l m n : ℕ}
    (hk : Right f k) (hm : (walk f k).1 + 1 = m) (hl : ¬ Right f l) (hn : (walk f l).2 + 1 = n) :
    k < l ↔ m ≤ g (n - 1) := by
  rw [← le_iff hf hg, ← ups_before hf hk hm]
  constructor
  · intro h
    have := (walk_mono f h.le).2
    omega
  · intro h
    by_contra hlt
    have hne : l ≠ k := fun e => hl (e ▸ hk)
    have h1 := (walk_mono f (show l + 1 ≤ k by omega)).2
    rw [walk_up hl] at h1
    dsimp only at h1
    omega

/-- Exactly `g (n - 1)` steps to the right come before the `n`-th step up. -/
theorem rights_before (hf : Staircase f) (hg : IsOther f g) {l n : ℕ}
    (hl : ¬ Right f l) (hn : (walk f l).2 + 1 = n) : (walk f l).1 = g (n - 1) := by
  have key : ∀ m, 1 ≤ m → (m ≤ (walk f l).1 ↔ m ≤ g (n - 1)) := fun m hm => by
    obtain ⟨k, hk, hkm⟩ := exists_right f hm
    rw [← before_iff hf hg hk hkm hl hn]
    constructor
    · intro h
      by_contra hlt
      have := (walk_mono f (not_lt.1 hlt)).1
      omega
    · intro h
      have h1 := (walk_mono f (show k + 1 ≤ l from h)).1
      rw [walk_right hk] at h1
      dsimp only at h1
      omega
  refine le_antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos (walk f l).1 with h | h
    · omega
    · exact (key _ h).1 le_rfl
  · rcases Nat.eq_zero_or_pos (g (n - 1)) with h | h
    · omega
    · exact (key _ h).2 le_rfl

/-! ### Step 2: the numbers of the steps -/

/-- The step with the number `N` is the `m`-th step to the right exactly if `m + f m = N`. -/
theorem number_right (hf : Staircase f) {m N : ℕ} (hm : 1 ≤ m) :
    m + f m = N + 1 ↔ Right f N ∧ (walk f N).1 + 1 = m := by
  have back : ∀ k, Right f k → (walk f k).1 + 1 = m → m + f m = k + 1 := fun k hk hkm => by
    have h1 := walk_sum f k
    have h2 := ups_before hf hk hkm
    omega
  refine ⟨fun h => ?_, fun h => back N h.1 h.2⟩
  obtain ⟨k, hk, hkm⟩ := exists_right f hm
  have h1 := back k hk hkm
  obtain rfl : k = N := by omega
  exact ⟨hk, hkm⟩

/-- The step with the number `N` is the `n`-th step up exactly if `n + g (n - 1) = N`. -/
theorem number_up (hf : Staircase f) (hg : IsOther f g) {n N : ℕ} (hn : 1 ≤ n) :
    n + g (n - 1) = N + 1 ↔ ¬ Right f N ∧ (walk f N).2 + 1 = n := by
  have back : ∀ k, ¬ Right f k → (walk f k).2 + 1 = n → n + g (n - 1) = k + 1 :=
    fun k hk hkn => by
      have h1 := walk_sum f k
      have h2 := rights_before hf hg hk hkn
      omega
  refine ⟨fun h => ?_, fun h => back N h.1 h.2⟩
  obtain ⟨k, hk, hkn⟩ := exists_up hf hn
  have h1 := back k hk hkn
  obtain rfl : k = N := by omega
  exact ⟨hk, hkn⟩

/-- Part (a): each positive integer occurs exactly once in exactly one of the two lists. -/
theorem share_out (hf : Staircase f) (hg : IsOther f g) {N : ℕ} (hN : 1 ≤ N) :
    ((∃! m, 1 ≤ m ∧ m + f m = N) ∧ ¬ ∃ n, 1 ≤ n ∧ n + g (n - 1) = N) ∨
    ((¬ ∃ m, 1 ≤ m ∧ m + f m = N) ∧ ∃! n, 1 ≤ n ∧ n + g (n - 1) = N) := by
  obtain ⟨N, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  by_cases h : Right f N
  · refine Or.inl ⟨⟨(walk f N).1 + 1, ⟨by omega, (number_right hf (by omega)).2 ⟨h, rfl⟩⟩, ?_⟩, ?_⟩
    · rintro m ⟨hm, e⟩
      exact ((number_right hf hm).1 e).2.symm
    · rintro ⟨n, hn, e⟩
      exact ((number_up hf hg hn).1 e).1 h
  · refine Or.inr ⟨?_, ⟨(walk f N).2 + 1, ⟨by omega, (number_up hf hg (by omega)).2 ⟨h, rfl⟩⟩, ?_⟩⟩
    · rintro ⟨m, hm, e⟩
      exact h ((number_right hf hm).1 e).1
    · rintro n ⟨hn, e⟩
      exact ((number_up hf hg hn).1 e).2.symm

/-! ### Step 3: from two sets to a map -/

/-- A set has only one list that runs through it in increasing order: `a₁ < a₂ < ⋯`. -/
theorem runs_nth {e : ℕ → ℕ} {A : Set ℕ} (h : RunsThrough e A) (n : ℕ) :
    e n = Nat.nth (· ∈ A) n := by
  have hA : (Set.ofPred (· ∈ A)).Infinite := by
    change A.Infinite
    rw [← h.2]; exact Set.infinite_range_of_injective h.1.injective
  have h1 : Set.range e = Set.range (Nat.nth (· ∈ A)) := by
    rw [Nat.range_nth_of_infinite hA, h.2]; rfl
  exact congrFun ((h.1.range_inj_of_wellFoundedLT (Nat.nth_strictMono hA)).1 h1) n

theorem nth_runs {A : Set ℕ} (hA : A.Infinite) : RunsThrough (Nat.nth (· ∈ A)) A :=
  ⟨Nat.nth_strictMono hA, Nat.range_nth_of_infinite hA⟩

open Classical in
/-- Below `x ≥ 1` there are, besides `0`, the elements of `A` and those of `B`. -/
theorem count_both {A B : Set ℕ} (hAB : A ∪ B = {n | 1 ≤ n}) (hd : Disjoint A B) (x : ℕ) :
    1 + Nat.count (· ∈ A) (x + 1) + Nat.count (· ∈ B) (x + 1) = x + 1 := by
  have hm : ∀ n, n ∈ A ∨ n ∈ B ↔ 1 ≤ n := fun n => by
    rw [← Set.mem_union, hAB]; rfl
  induction x with
  | zero =>
    have h0 := hm 0
    have ha : 0 ∉ A := fun h => by have := h0.1 (Or.inl h); omega
    have hb : 0 ∉ B := fun h => by have := h0.1 (Or.inr h); omega
    simp [Nat.count_succ, ha, hb]
  | succ x ih =>
    rw [Nat.count_succ _ (x + 1), Nat.count_succ _ (x + 1)]
    rcases (hm (x + 1)).2 (by omega) with h | h
    · rw [ite_eq_left h, ite_eq_right (Set.disjoint_left.1 hd h)]; omega
    · rw [ite_eq_left h, ite_eq_right (Set.disjoint_right.1 hd h)]; omega

open Classical in
/-- `a_m - m` is the number of elements of `B` below `a_m`. -/
theorem sub_eq_count {A B : Set ℕ} (hAB : A ∪ B = {n | 1 ≤ n}) (hd : Disjoint A B)
    (hA : A.Infinite) (m : ℕ) :
    Nat.nth (· ∈ A) m = (m + 1) + Nat.count (· ∈ B) (Nat.nth (· ∈ A) m) := by
  have h1 : Nat.nth (· ∈ A) m ∈ A := Nat.nth_mem_of_infinite hA m
  have h2 : 1 ≤ Nat.nth (· ∈ A) m := by
    have : Nat.nth (· ∈ A) m ∈ A ∪ B := Or.inl h1
    rwa [hAB] at this
  have h3 := count_both hAB hd (Nat.nth (· ∈ A) m - 1)
  rw [Nat.sub_add_cancel h2, Nat.count_nth_of_infinite (p := (· ∈ A)) hA] at h3
  omega

/-- The map `f 0 = 0`, `f m = a_m - m`. -/
noncomputable def fromSet (A : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.nth (· ∈ A) m - (m + 1)

open Classical in
theorem fromSet_staircase {A B : Set ℕ} (hAB : A ∪ B = {n | 1 ≤ n}) (hd : Disjoint A B)
    (hA : A.Infinite) (hB : B.Infinite) : Staircase (fromSet A) := by
  have hc : ∀ m, fromSet A (m + 1) = Nat.count (· ∈ B) (Nat.nth (· ∈ A) m) := fun m => by
    have := sub_eq_count hAB hd hA m
    rw [fromSet]; omega
  refine ⟨rfl, fun m => ?_, fun y => ?_⟩
  · cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      rw [hc, hc]
      exact Nat.count_monotone _ ((Nat.nth_strictMono hA).monotone (Nat.le_succ m))
  · refine ⟨Nat.nth (· ∈ B) (y + 1) + 1, ?_⟩
    rw [hc]
    have h1 := Nat.count_monotone (· ∈ B) ((Nat.nth_strictMono (p := (· ∈ A)) hA).le_apply
      (x := Nat.nth (· ∈ B) (y + 1)))
    rw [Nat.count_nth_of_infinite (p := (· ∈ B)) hB] at h1
    omega

/-- The second list runs through the numbers that are not in the first. -/
theorem second_runs (hf : Staircase f) (hg : IsOther f g) {A B : Set ℕ}
    (hAB : A ∪ B = {n | 1 ≤ n}) (hd : Disjoint A B)
    (h : Set.range (fun m => (m + 1) + f (m + 1)) = A) :
    RunsThrough (fun n => (n + 1) + g n) B := by
  constructor
  · refine strictMono_nat_of_lt_succ fun n => ?_
    have : g n ≤ g (n + 1) := (hg (n + 1)).2 ((hg n).1.trans (Nat.le_succ n))
    omega
  · ext N
    have hA : N ∈ A ↔ ∃ m, 1 ≤ m ∧ m + f m = N := by
      rw [← h]
      constructor
      · rintro ⟨m, rfl⟩; exact ⟨m + 1, by omega, rfl⟩
      · rintro ⟨m, hm, rfl⟩; exact ⟨m - 1, by simp only [Nat.sub_add_cancel hm]⟩
    have hG : N ∈ Set.range (fun n => (n + 1) + g n) ↔ ∃ n, 1 ≤ n ∧ n + g (n - 1) = N := by
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨n + 1, by omega, rfl⟩
      · rintro ⟨n, hn, rfl⟩; exact ⟨n - 1, by simp only [Nat.sub_add_cancel hn]⟩
    have hU : N ∈ A ∨ N ∈ B ↔ 1 ≤ N := by rw [← Set.mem_union, hAB]; rfl
    rw [hG]
    constructor
    · rintro hn
      have hN : 1 ≤ N := by obtain ⟨n, h1, h2⟩ := hn; omega
      refine (hU.2 hN).resolve_left fun ha => ?_
      rcases share_out hf hg hN with h1 | h1
      · exact h1.2 hn
      · exact h1.1 (hA.1 ha)
    · intro hb
      rcases share_out hf hg (hU.1 (Or.inr hb)) with h1 | h1
      · exact (Set.disjoint_right.1 hd hb (hA.2 h1.1.exists)).elim
      · exact h1.2.exists

/-- `cat.sides.two-lists.proof`. For each `f` with `f 0 = 0` that does not decrease and has no
bound, the map `g` exists, it is determined by `f m ≤ y ↔ m ≤ g y`, and (a) each positive integer
occurs exactly once in exactly one of the two lists. (b) If the positive integers are divided into
two infinite sets `A` and `B`, there is exactly one such `f` whose first list runs through `A` in
increasing order, and its second list runs through `B` in increasing order. In (b) the lists are
written with the index `m + 1` in place of `m`. -/
theorem two_lists :
    (∀ f, Staircase f → (∃! g, IsOther f g) ∧ ∀ g, IsOther f g →
      (∀ m y, f m ≤ y ↔ m ≤ g y) ∧
      ∀ N, 1 ≤ N →
        ((∃! m, 1 ≤ m ∧ m + f m = N) ∧ ¬ ∃ n, 1 ≤ n ∧ n + g (n - 1) = N) ∨
        ((¬ ∃ m, 1 ≤ m ∧ m + f m = N) ∧ ∃! n, 1 ≤ n ∧ n + g (n - 1) = N)) ∧
    (∀ A B : Set ℕ, A ∪ B = {n | 1 ≤ n} → Disjoint A B → A.Infinite → B.Infinite →
      (∃! f, Staircase f ∧ RunsThrough (fun m => (m + 1) + f (m + 1)) A) ∧
      ∀ f g, Staircase f → RunsThrough (fun m => (m + 1) + f (m + 1)) A → IsOther f g →
        RunsThrough (fun n => (n + 1) + g n) B) := by
  refine ⟨fun f hf => ⟨?_, fun g hg => ⟨le_iff hf hg, fun N hN => share_out hf hg hN⟩⟩,
    fun A B hAB hd hA hB => ⟨?_, fun f g hf hr hg => second_runs hf hg hAB hd hr.2⟩⟩
  · obtain ⟨g, hg⟩ := exists_other hf
    exact ⟨g, hg, fun g' hg' => funext fun y => (hg' y).unique (hg y)⟩
  · refine ⟨fromSet A, ⟨fromSet_staircase hAB hd hA hB, ?_⟩, ?_⟩
    · have e : (fun m => (m + 1) + fromSet A (m + 1)) = Nat.nth (· ∈ A) := funext fun m => by
        classical
        have := sub_eq_count hAB hd hA m
        rw [fromSet]; omega
      rw [e]
      exact nth_runs hA
    · rintro f ⟨hf, hr⟩
      funext m
      cases m with
      | zero => exact hf.zero
      | succ m =>
        have := runs_nth hr m
        rw [fromSet, ← this]; omega

/-! ### How the theorem is used -/

/-- Let `B` be struck out from the positive integers, where the `(n + 1)`-th element of `B` is
`(n + 1) + G n`, and let infinitely many numbers be left. By (b) there is a map `f` with
`f m ≤ y ↔ m ≤ G y` such that the `m`-th number that is left is `m + f m`. -/
theorem left_over {G : ℕ → ℕ} {A B : Set ℕ} (hAB : A ∪ B = {n | 1 ≤ n}) (hd : Disjoint A B)
    (hA : A.Infinite) (hB : RunsThrough (fun n => (n + 1) + G n) B) :
    ∃ f, Staircase f ∧ (∀ m y, f m ≤ y ↔ m ≤ G y) ∧
      ∀ m, 1 ≤ m → Nat.nth (· ∈ A) (m - 1) = m + f m := by
  have hBi : B.Infinite := by
    rw [← hB.2]; exact Set.infinite_range_of_injective hB.1.injective
  obtain ⟨⟨f, ⟨hf, hr⟩, -⟩, h2⟩ := two_lists.2 A B hAB hd hA hBi
  obtain ⟨g, hg⟩ := exists_other hf
  have hgG : g = G := funext fun n => by
    have h3 := runs_nth (h2 f g hf hr hg) n
    rw [← runs_nth hB n] at h3
    omega
  subst hgG
  refine ⟨f, hf, le_iff hf hg, fun m hm => ?_⟩
  have := runs_nth hr (m - 1)
  rw [Nat.sub_add_cancel hm] at this
  exact this.symm

/-- If a list `b` has gaps again and again, infinitely many numbers are not in it. -/
theorem left_infinite {b : ℕ → ℕ} (hb : StrictMono b) (h : ∀ n, 1 ≤ n → b n + 1 < b (n + 1)) :
    {n | 1 ≤ n ∧ n ∉ Set.range b}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
  have h1 : b (N + 1) + 1 ∈ {n | 1 ≤ n ∧ n ∉ Set.range b} := by
    refine ⟨by omega, ?_⟩
    rintro ⟨k, hk⟩
    have h2 := h (N + 1) (by omega)
    have h3 : N + 1 < k := hb.lt_iff_lt.1 (by omega)
    have h4 : k < N + 1 + 1 := hb.lt_iff_lt.1 (by omega)
    omega
  have h5 := hN h1
  have h6 := hb.le_apply (x := N + 1)
  omega

end Arche.Lessons.Next.N6Sides.Lists
