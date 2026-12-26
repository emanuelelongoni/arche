import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! `set.order.busy-plan.proof`: whom did the last job wait for? Jobs, plans, busy plans, and Graham's
bound of 1966. The time is counted in whole hours; "the hour `t`" is the hour after the time `t`. -/

namespace Arche.Lessons.Next.N8Order.BusyPlan

open Finset

/-- Jobs with a strict partial order `before` and with a positive whole number of hours for each. -/
structure Work (J : Type*) where
  /-- `before i j`: the job `i` must be finished before `j` begins. -/
  before : J → J → Prop
  irrefl : ∀ i, ¬ before i i
  trans : ∀ i j k, before i j → before j k → before i k
  hours : J → ℕ
  pos : ∀ j, 0 < hours j

variable {J : Type*} [Fintype J] (W : Work J)

/-- The jobs that are worked at in the hour after the time `t`, if `j` begins at `s j`. -/
def atWork (s : J → ℕ) (t : ℕ) : Finset J :=
  univ.filter fun j => s j ≤ t ∧ t < s j + W.hours j

/-- A plan for `m` workers: in no hour more than `m` jobs are worked at, and the order is respected. -/
structure IsPlan (m : ℕ) (s : J → ℕ) : Prop where
  workers : ∀ t, (atWork W s t).card ≤ m
  order : ∀ i j, W.before i j → s i + W.hours i ≤ s j

/-- Nobody waits without need: if at the time `t` the job `j` has not begun and all jobs before it are
finished, then `m` jobs are worked at in the hour after `t`, or `j` begins at `t`. -/
def Busy (m : ℕ) (s : J → ℕ) : Prop :=
  ∀ t j, t ≤ s j → (∀ i, W.before i j → s i + W.hours i ≤ t) → (atWork W s t).card = m ∨ s j = t

/-- The length of a plan: the largest of the numbers `s j + p j`. -/
def length (s : J → ℕ) : ℕ := univ.sup fun j => s j + W.hours j

/-- A chain: of two different jobs in it one is before the other. -/
def Chain (C : Finset J) : Prop := ∀ i ∈ C, ∀ j ∈ C, i ≠ j → W.before i j ∨ W.before j i

open Classical in
/-- `L`, the largest sum of the hours of the jobs in a chain. -/
noncomputable def longest : ℕ := (univ.filter (Chain W)).sup fun C => ∑ j ∈ C, W.hours j

/-- `S`, the sum of all hours. -/
def total : ℕ := ∑ j, W.hours j

variable {W} {m : ℕ} {s : J → ℕ}

lemma mem_atWork {t : ℕ} {j : J} : j ∈ atWork W s t ↔ s j ≤ t ∧ t < s j + W.hours j := by
  simp [atWork]

lemma end_le (s : J → ℕ) (j : J) : s j + W.hours j ≤ length W s :=
  le_sup (f := fun j => s j + W.hours j) (mem_univ j)

lemma chain_le {C : Finset J} (hC : Chain W C) : ∑ j ∈ C, W.hours j ≤ longest W := by
  classical
  exact le_sup (f := fun C => ∑ j ∈ C, W.hours j) (by simpa using hC)

/-! ### Step 1: two lower bounds -/

/-- The jobs of a chain are done one after another. -/
lemma longest_le (h : IsPlan W m s) : longest W ≤ length W s := by
  classical
  refine Finset.sup_le fun C hC => ?_
  have hC : Chain W C := by simpa using hC
  have apart : (C : Set J).PairwiseDisjoint fun j => Ico (s j) (s j + W.hours j) := by
    intro i hi j hj hij
    refine disjoint_left.2 fun t hti htj => ?_
    simp only [mem_Ico] at hti htj
    rcases hC i hi j hj hij with b | b
    · have := h.order _ _ b; omega
    · have := h.order _ _ b; omega
  calc ∑ j ∈ C, W.hours j = (C.biUnion fun j => Ico (s j) (s j + W.hours j)).card := by
        rw [card_biUnion apart]; simp
    _ ≤ (range (length W s)).card := card_le_card fun t ht => by
        simp only [mem_biUnion, mem_Ico] at ht
        obtain ⟨j, -, hj⟩ := ht
        have := end_le (W := W) s j
        exact mem_range.2 (by omega)
    _ = length W s := card_range _

/-- Counting the hours of work hour by hour gives the sum of all hours. -/
lemma sum_atWork (s : J → ℕ) : ∑ t ∈ range (length W s), (atWork W s t).card = total W := by
  classical
  simp only [atWork, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter]
  have : (range (length W s)).filter (fun t => s j ≤ t ∧ t < s j + W.hours j)
      = Ico (s j) (s j + W.hours j) := by
    ext t
    have := end_le (W := W) s j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [this]; simp

/-- In each hour at most `m` hours of work are done. -/
lemma total_le (h : IsPlan W m s) : total W ≤ m * length W s := by
  rw [← sum_atWork s]
  refine (sum_le_card_nsmul _ _ m fun t _ => h.workers t).trans ?_
  simp [mul_comm]

/-! ### Step 2: a chain for the idle hours -/

/-- The chain that is found by going back from the job `j`: it consists of `j` and jobs before `j`, and
in every idle hour before the end of `j` some job of it is worked at. -/
lemma chain_back (busy : Busy W m s) (n : ℕ) : ∀ j, s j = n →
    ∃ C : Finset J, Chain W C ∧ j ∈ C ∧ (∀ i ∈ C, i = j ∨ W.before i j) ∧
      ∀ t < s j + W.hours j, (atWork W s t).card < m → ∃ i ∈ C, i ∈ atWork W s t := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hj
  by_cases none : ∀ t < s j, ¬ (atWork W s t).card < m
  · -- there is no idle hour before the start of `j`: stop
    refine ⟨{j}, ?_, by simp, by simp, fun t ht idle => ⟨j, by simp, mem_atWork.2 ⟨?_, ht⟩⟩⟩
    · intro a ha b hb hab
      simp only [mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · by_contra hlt
      exact none t (by omega) idle
  · -- the last idle hour before the start of `j`
    have ne : ((range (s j)).filter fun t => (atWork W s t).card < m).Nonempty := by
      push Not at none
      obtain ⟨t, ht, idle⟩ := none
      exact ⟨t, by simp [ht, idle]⟩
    obtain ⟨t, ht, last⟩ := exists_max_image _ id ne
    simp only [mem_filter, mem_range, id] at ht last
    obtain ⟨htj, idle⟩ := ht
    -- some job before `j` is not finished at `t`
    have unfinished : {i | W.before i j ∧ t < s i + W.hours i}.Nonempty := by
      by_contra hno
      have all : ∀ i, W.before i j → s i + W.hours i ≤ t := by
        intro i hi
        by_contra hlt
        exact hno ⟨i, hi, by omega⟩
      rcases busy t j htj.le all with e | e <;> omega
    -- a minimal one of these jobs
    have : IsTrans J W.before := ⟨W.trans⟩
    have : Std.Irrefl W.before := ⟨W.irrefl⟩
    obtain ⟨k, ⟨hkj, hk⟩, minimal⟩ :=
      (Finite.wellFounded_of_trans_of_irrefl W.before).has_min _ unfinished
    -- all jobs before it are finished at `t`, so it is worked at in this hour
    have finished : ∀ i, W.before i k → s i + W.hours i ≤ t := by
      intro i hi
      by_contra hlt
      exact minimal i ⟨W.trans _ _ _ hi hkj, by omega⟩ hi
    have hkt : s k ≤ t := by
      by_contra hlt
      rcases busy t k (by omega) finished with e | e <;> omega
    -- go on with `k` in place of `j`: the starting time is smaller
    obtain ⟨C, hC, -, below, covers⟩ := ih (s k) (by omega) k rfl
    have belowj : ∀ i ∈ C, W.before i j := by
      intro i hi
      rcases below i hi with rfl | b
      · exact hkj
      · exact W.trans _ _ _ b hkj
    refine ⟨insert j C, ?_, mem_insert_self _ _, ?_, ?_⟩
    · intro a ha b hb hab
      rcases mem_insert.1 ha with ea | ma <;> rcases mem_insert.1 hb with eb | mb
      · exact absurd (ea.trans eb.symm) hab
      · exact .inr (ea ▸ belowj b mb)
      · exact .inl (eb ▸ belowj a ma)
      · exact hC a ma b mb hab
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact .inl rfl
      · exact .inr (belowj i hi)
    · intro u hu hidle
      by_cases huj : s j ≤ u
      · exact ⟨j, mem_insert_self _ _, mem_atWork.2 ⟨huj, hu⟩⟩
      · -- between the hour `t` and the start of `j` no hour is idle
        have hut : u ≤ t := last u ⟨by omega, hidle⟩
        obtain ⟨i, hi, hw⟩ := covers u (by omega) hidle
        exact ⟨i, mem_insert_of_mem hi, hw⟩

/-- Some job ends at the time `T`. -/
lemma exists_last [Nonempty J] (s : J → ℕ) : ∃ j, s j + W.hours j = length W s := by
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup univ univ_nonempty fun j => s j + W.hours j
  exact ⟨j, hj.symm⟩

/-- Step 2, for the whole plan. -/
lemma idle_chain [Nonempty J] (busy : Busy W m s) :
    ∃ C : Finset J, Chain W C ∧
      ∀ t < length W s, (atWork W s t).card < m → ∃ i ∈ C, i ∈ atWork W s t := by
  obtain ⟨j, hj⟩ := exists_last (W := W) s
  obtain ⟨C, hC, -, -, covers⟩ := chain_back busy (s j) j rfl
  exact ⟨C, hC, by rwa [hj] at covers⟩

/-- Hours in each of which some job of a chain is worked at: there are at most `L` of them. -/
lemma card_le_longest {C : Finset J} (hC : Chain W C) (H : Finset ℕ)
    (covers : ∀ t ∈ H, ∃ i ∈ C, i ∈ atWork W s t) : H.card ≤ longest W := by
  classical
  calc H.card ≤ (C.biUnion fun j => Ico (s j) (s j + W.hours j)).card := by
        refine card_le_card fun t ht => ?_
        obtain ⟨i, hi, hw⟩ := covers t ht
        exact mem_biUnion.2 ⟨i, hi, mem_Ico.2 (mem_atWork.1 hw)⟩
    _ ≤ ∑ j ∈ C, (Ico (s j) (s j + W.hours j)).card := card_biUnion_le
    _ = ∑ j ∈ C, W.hours j := by simp
    _ ≤ longest W := chain_le hC

/-! ### Step 3: counting the hours of all workers -/

/-- `m T ≤ S + (m - 1) L`. -/
lemma count [Nonempty J] (hm : 1 ≤ m) (busy : Busy W m s) :
    m * length W s ≤ total W + (m - 1) * longest W := by
  classical
  obtain ⟨C, hC, covers⟩ := idle_chain busy
  set idle := (range (length W s)).filter fun t => (atWork W s t).card < m with hidle
  have q : idle.card ≤ longest W := card_le_longest (s := s) hC idle fun t ht => by
    simp only [hidle, mem_filter, mem_range] at ht
    exact covers t ht.1 ht.2
  have hour : ∀ t ∈ range (length W s),
      m ≤ (atWork W s t).card + if (atWork W s t).card < m then m - 1 else 0 := by
    intro t ht
    split_ifs with hlt
    · obtain ⟨i, -, hw⟩ := covers t (mem_range.1 ht) hlt
      have : 0 < (atWork W s t).card := card_pos.2 ⟨i, hw⟩
      omega
    · omega
  calc m * length W s = ∑ _t ∈ range (length W s), m := by simp [mul_comm]
    _ ≤ _ := sum_le_sum hour
    _ = total W + (m - 1) * idle.card := by
        rw [sum_add_distrib, sum_atWork, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by gcongr

/-! ### The theorem -/

/-- `set.order.busy-plan.proof`. (a) Every plan has a length of at least `L` and at least `S / m`, and
every busy plan has a length of at most `S / m + (m - 1) / m * L`. (b) A busy plan is at most
`2 - 1 / m` times as long as any other plan. (c) If there are at least as many workers as jobs, every
busy plan has the length `L`. -/
theorem busy_plan {J : Type*} [Fintype J] [Nonempty J] (W : Work J) (m : ℕ) (hm : 1 ≤ m) :
    ((∀ s, IsPlan W m s → longest W ≤ length W s ∧ (total W : ℚ) / m ≤ length W s) ∧
      ∀ s, IsPlan W m s → Busy W m s →
        (length W s : ℚ) ≤ total W / m + (m - 1) / m * longest W) ∧
    (∀ s s', IsPlan W m s → Busy W m s → IsPlan W m s' →
      (length W s : ℚ) ≤ (2 - 1 / m) * length W s') ∧
    (Fintype.card J ≤ m → ∀ s, IsPlan W m s → Busy W m s → length W s = longest W) := by
  have m0 : (0 : ℚ) < m := by exact_mod_cast hm
  have m1 : (0 : ℚ) ≤ m - 1 := by
    have : (1 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  -- Step 1
  have lower : ∀ s, IsPlan W m s → longest W ≤ length W s ∧ (total W : ℚ) / m ≤ length W s := by
    refine fun s h => ⟨longest_le h, ?_⟩
    rw [div_le_iff₀ m0, mul_comm]
    exact_mod_cast total_le h
  -- Step 3, the bound in (a)
  have upper : ∀ s, IsPlan W m s → Busy W m s →
      (length W s : ℚ) ≤ total W / m + (m - 1) / m * longest W := by
    intro s h busy
    have c : (m : ℚ) * length W s ≤ total W + (m - 1) * longest W := by
      have := count hm busy
      have e : ((m - 1 : ℕ) : ℚ) = m - 1 := by push_cast [hm]; ring
      rw [← e]
      exact_mod_cast this
    have : (total W : ℚ) / m + (m - 1) / m * longest W
        = (total W + (m - 1) * longest W) / m := by ring
    rw [this, le_div_iff₀ m0, mul_comm]
    exact c
  refine ⟨⟨lower, upper⟩, ?_, ?_⟩
  · -- Step 3, part (b)
    intro s s' h busy h'
    obtain ⟨hL, hS⟩ := lower s' h'
    have hL : (longest W : ℚ) ≤ length W s' := by exact_mod_cast hL
    calc (length W s : ℚ) ≤ total W / m + (m - 1) / m * longest W := upper s h busy
      _ ≤ length W s' + (m - 1) / m * length W s' := by gcongr
      _ = (2 - 1 / m) * length W s' := by field_simp; ring
  · -- Step 4, part (c)
    intro few s h busy
    refine le_antisymm ?_ (longest_le h)
    obtain ⟨j, hj⟩ := exists_last (W := W) s
    obtain ⟨C, hC, mj, -, covers⟩ := chain_back busy (s j) j rfl
    -- as long as `j` has not begun, fewer than `m` jobs are worked at
    have idle : ∀ t < s j, (atWork W s t).card < m := by
      intro t ht
      refine lt_of_lt_of_le (card_lt_univ_of_notMem (x := j) fun hw => ?_) few
      have := (mem_atWork.1 hw).1
      omega
    -- so every hour falls into the time of a job of the chain
    have jC : ∀ t ∈ range (length W s), ∃ i ∈ C, i ∈ atWork W s t := by
      intro t ht
      have ht := mem_range.1 ht
      by_cases htj : s j ≤ t
      · exact ⟨j, mj, mem_atWork.2 ⟨htj, by omega⟩⟩
      · exact covers t (by omega) (idle t (by omega))
    simpa using card_le_longest (s := s) hC _ jC

/-! ### Following a list, for the examples

"Whoever is free takes the first job in the list that may begin." The state of the work is the list of the
jobs that have begun, each with its starting time. -/

section Follow

variable {J : Type*} [DecidableEq J] (W : Work J) [DecidableRel W.before]

/-- At the time `t` the job `j` may begin: it has not begun, and each job of the list `l` that is before
it has begun and is finished. -/
def mayBegin (l : List J) (begun : List (J × ℕ)) (t : ℕ) (j : J) : Bool :=
  !(begun.any fun x => decide (x.1 = j)) &&
    l.all fun i => !decide (W.before i j) ||
      begun.any fun x => decide (x.1 = i) && decide (x.2 + W.hours i ≤ t)

/-- The number of the jobs that have begun and are not finished at the time `t`. -/
def running (begun : List (J × ℕ)) (t : ℕ) : ℕ :=
  begun.countP fun x => decide (t < x.2 + W.hours x.1)

/-- One free worker at the time `t` takes the first job in the list `l` that may begin, if there is a free
worker and such a job. -/
def take (l : List J) (m t : ℕ) (begun : List (J × ℕ)) : List (J × ℕ) :=
  if running W begun t < m then
    match l.find? (mayBegin W l begun t) with
    | some j => (j, t) :: begun
    | none => begun
  else begun

/-- What has begun before the time `T`, if `m` workers follow the list `l`: at each of the times
`0, 1, …, T - 1` the workers, one after another, take a job if they are free. -/
def follow (l : List J) (m : ℕ) : ℕ → List (J × ℕ)
  | 0 => []
  | t + 1 => (take W l m t)^[m] (follow l m t)

/-- The list `l`, followed blindly by `m` workers for `T` hours, gives the starting times `s`: every job
has begun, and `j` at the time `s j`. -/
def Follows (l : List J) (m T : ℕ) (s : J → ℕ) : Prop :=
  ∀ j, (follow W l m T).lookup j = some (s j)

end Follow

/-- To check a plan it is enough to look at the hours before its end. -/
lemma isPlan_of_check (workers : ∀ t < length W s, (atWork W s t).card ≤ m)
    (order : ∀ i j, W.before i j → s i + W.hours i ≤ s j) : IsPlan W m s := by
  refine ⟨fun t => ?_, order⟩
  by_cases ht : t < length W s
  · exact workers t ht
  · have : atWork W s t = ∅ := by
      refine eq_empty_of_forall_notMem fun j hj => ?_
      have := (mem_atWork.1 hj).2
      have := end_le (W := W) s j
      omega
    simp [this]

/-- To check that a plan is busy it is enough to look at the times up to the start of each job. -/
lemma busy_of_check (h : ∀ j, ∀ t < s j, (∀ i, W.before i j → s i + W.hours i ≤ t) →
    (atWork W s t).card = m) : Busy W m s := by
  intro t j ht all
  rcases ht.lt_or_eq with lt | e
  · exact .inl (h j t lt all)
  · exact .inr e.symm

end Arche.Lessons.Next.N8Order.BusyPlan
