import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Arche.Lessons.First.W1Types.Heyting

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/proof-objects.yaml` assert. -/

namespace Arche.Drills.Claims.ProofObjects

/-! ### What can be handed over? -/

section Machines

/-- A machine that asks for members of a sequence with values in `V`, one after the other, where the next
question may depend on the answers so far, and that ends on every sequence with an answer in `A`. -/
inductive Machine (V A : Type) : Type where
  | answer (a : A) : Machine V A
  | ask (n : ℕ) (next : V → Machine V A) : Machine V A

variable {V A : Type}

/-- What the machine hands over for the sequence `s`. -/
def Machine.run : Machine V A → (ℕ → V) → A
  | .answer a, _ => a
  | .ask n next, s => (next (s n)).run s

/-- How many questions the machine asks about the sequence `s`. -/
def Machine.questions : Machine V A → (ℕ → V) → ℕ
  | .answer _, _ => 0
  | .ask n next, s => (next (s n)).questions s + 1

/-- For each sequence the answer is determined by finitely many members. The places may depend on the
sequence. -/
def FinitelyRead (ans : (ℕ → V) → A) : Prop :=
  ∀ s, ∃ F : Finset ℕ, ∀ t : ℕ → V, (∀ i ∈ F, t i = s i) → ans t = ans s

/-- What a machine hands over is determined by the members that it has asked for. So whatever is refuted
below for `FinitelyRead` is refuted for every machine. -/
theorem Machine.finitelyRead (M : Machine V A) : FinitelyRead M.run := by
  intro s
  induction M with
  | answer a => exact ⟨∅, fun _ _ => rfl⟩
  | ask n next ih =>
    obtain ⟨F, hF⟩ := ih (s n)
    refine ⟨insert n F, fun t ht => ?_⟩
    change (next (t n)).run t = (next (s n)).run s
    rw [ht n (Finset.mem_insert_self _ _)]
    exact hF t fun i hi => ht i (Finset.mem_insert_of_mem hi)

/-- Assignment `hand-it-over`, the three sentences, as they stand. In the first one the place `m` of a
least value goes together with every `n > m`. -/
theorem three_sentences :
    (∀ f : ℕ → ℕ, (∃ m, ∀ n, f m ≤ f n) ∧ ∃ m n, m < n ∧ f m ≤ f n) ∧
    (∀ s : ℕ → Bool, ∃ b, {n | s n = b}.Infinite) ∧
    ∀ (k : ℕ) (s : ℕ → Bool), ∃ S : Finset ℕ, S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, s i = s j := by
  have two : ∀ s : ℕ → Bool, ∃ b, {n | s n = b}.Infinite := by
    intro s
    by_contra h
    have fin : ∀ b, {n | s n = b}.Finite := fun b => Set.not_infinite.1 fun hb => h ⟨b, hb⟩
    exact Set.infinite_univ (((fin true).union (fin false)).subset fun n _ => by
      cases hn : s n
      · exact Or.inr hn
      · exact Or.inl hn)
  have least : ∀ f : ℕ → ℕ, ∃ m, ∀ n, f m ≤ f n := fun f =>
    ⟨Function.argmin f, fun n => Function.argmin_le f n⟩
  refine ⟨fun f => ⟨least f, ?_⟩, two, fun k s => ?_⟩
  · obtain ⟨m, hm⟩ := least f
    exact ⟨m, m + 1, m.lt_succ_self, hm _⟩
  · obtain ⟨b, hb⟩ := two s
    obtain ⟨S, hS, hc⟩ := hb.exists_subset_card_eq k
    exact ⟨S, hc, fun i hi j hj => (hS hi : s i = b).trans (hS hj : s j = b).symm⟩

/-- Assignment `hand-it-over`, the note on the first sentence: among the places up to `f 0` there is one
at which the function does not fall. -/
theorem does_not_fall (f : ℕ → ℕ) : ∃ m, m ≤ f 0 ∧ f m ≤ f (m + 1) := by
  by_contra h
  push Not at h
  have : ∀ m, m ≤ f 0 + 1 → f m + m ≤ f 0 := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := h m (by omega)
      omega
  have := this (f 0 + 1) le_rfl
  omega

/-- Ask for the members at the places `n, …, 2, 1`, put them into the sequence `s`, and answer with
`g`. -/
def scan (g : (ℕ → V) → A) : ℕ → (ℕ → V) → Machine V A
  | 0, s => .answer (g s)
  | n + 1, s => .ask (n + 1) fun v => scan g n (Function.update s (n + 1) v)

theorem scan_run (g : (ℕ → V) → A) (f : ℕ → V) (n : ℕ) (s : ℕ → V) :
    (scan g n s).run f = g fun i => if 1 ≤ i ∧ i ≤ n then f i else s i := by
  induction n generalizing s with
  | zero =>
    refine congrArg g (funext fun i => ?_)
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    change (scan g n (Function.update s (n + 1) (f (n + 1)))).run f = _
    rw [ih]
    refine congrArg g (funext fun i => ?_)
    by_cases h : i = n + 1
    · subst h
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Function.update_self]
    · rw [Function.update_of_ne h]
      exact if_congr (by omega) rfl rfl

theorem scan_questions (g : (ℕ → V) → A) (f : ℕ → V) (n : ℕ) (s : ℕ → V) :
    (scan g n s).questions f = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) (ih _)

/-- The first place at which the function does not fall. -/
def firstStep (f : ℕ → ℕ) : ℕ := Nat.find (does_not_fall f)

/-- The machine for the first sentence: ask for `f 0`, then for `f 1, …, f (f 0 + 1)`, and hand over the
first place at which the function does not fall, and the next place. -/
def stepMachine : Machine ℕ (ℕ × ℕ) :=
  .ask 0 fun v => scan (fun f => (firstStep f, firstStep f + 1)) (v + 1) fun _ => v

/-- Assignment `hand-it-over`, the first sentence. There is a machine that hands over `m < n` with
`f m ≤ f n`, even with `n = m + 1` and `m ≤ f 0`, after `f 0 + 2` questions, namely for
`f 0, …, f (f 0 + 1)`. But the quoted proof cannot be run: no machine finds a place at which the value is
least, and none finds the least value. -/
theorem first_sentence :
    (∀ f : ℕ → ℕ, stepMachine.questions f = f 0 + 2 ∧ (stepMachine.run f).1 ≤ f 0 ∧
      (stepMachine.run f).2 = (stepMachine.run f).1 + 1 ∧
      f (stepMachine.run f).1 ≤ f (stepMachine.run f).2) ∧
    (∀ f g : ℕ → ℕ, (∀ i ≤ f 0 + 1, g i = f i) → stepMachine.run g = stepMachine.run f) ∧
    (¬ ∃ ans : (ℕ → ℕ) → ℕ, FinitelyRead ans ∧ ∀ (f : ℕ → ℕ) (n : ℕ), f (ans f) ≤ f n) ∧
    ¬ ∃ ans : (ℕ → ℕ) → ℕ, FinitelyRead ans ∧ ∀ f : ℕ → ℕ, IsLeast (Set.range f) (ans f) := by
  have run : ∀ f, stepMachine.run f =
      (fun f => (firstStep f, firstStep f + 1)) fun i => if i ≤ f 0 + 1 then f i else f 0 := by
    intro f
    change (scan _ (f 0 + 1) fun _ => f 0).run f = _
    rw [scan_run]
    refine congrArg (fun f => (firstStep f, firstStep f + 1)) (funext fun i => ?_)
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp
    · exact if_congr (by omega) rfl rfl
  refine ⟨fun f => ⟨?_, ?_⟩, fun f g h => ?_, ?_, ?_⟩
  · change (scan _ (f 0 + 1) _).questions f + 1 = _
    rw [scan_questions]
  · rw [run]
    let f' : ℕ → ℕ := fun i => if i ≤ f 0 + 1 then f i else f 0
    obtain ⟨h1, h2⟩ : firstStep f' ≤ f' 0 ∧ f' (firstStep f') ≤ f' (firstStep f' + 1) :=
      Nat.find_spec (does_not_fall f')
    have h0 : f' 0 = f 0 := ite_eq_left (by omega)
    rw [h0] at h1
    refine ⟨h1, rfl, ?_⟩
    have e1 : f' (firstStep f') = f (firstStep f') := ite_eq_left (by omega)
    have e2 : f' (firstStep f' + 1) = f (firstStep f' + 1) := ite_eq_left (by omega)
    rw [e1, e2] at h2
    exact h2
  · rw [run, run, h 0 (by omega)]
    refine congrArg (fun f => (firstStep f, firstStep f + 1)) (funext fun i => ?_)
    by_cases hi : i ≤ f 0 + 1
    · rw [ite_eq_left hi, ite_eq_left hi, h i hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
  · rintro ⟨ans, hf, h⟩
    obtain ⟨F, hF⟩ := hf fun _ => 1
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (insert (ans fun _ => 1) F)
    rw [Finset.mem_insert, not_or] at hn
    have e := hF (Function.update (fun _ => 1) n 0) fun i hi =>
      Function.update_of_ne (fun h : i = n => hn.2 (h ▸ hi)) _ _
    have := h (Function.update (fun _ => 1) n 0) n
    rw [e, Function.update_self, Function.update_of_ne (Ne.symm hn.1)] at this
    exact absurd this (Nat.not_succ_le_zero 0)
  · rintro ⟨ans, hf, h⟩
    obtain ⟨F, hF⟩ := hf fun _ => 1
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset F
    have e := hF (Function.update (fun _ => 1) n 0) fun i hi =>
      Function.update_of_ne (fun h : i = n => hn (h ▸ hi)) _ _
    have h0 := (h (Function.update (fun _ => 1) n 0)).2 ⟨n, Function.update_self ..⟩
    obtain ⟨_, h1⟩ := (h fun _ => 1).1
    rw [e, ← h1] at h0
    exact absurd (show (1 : ℕ) ≤ 0 from h0) (by decide)

/-- Assignment `hand-it-over`, the second sentence. No machine tells for every sequence a value that
occurs infinitely often. Whatever finitely many members have been read and whatever the answer `b` is,
there is a sequence with the same members at these places in which `b` occurs only finitely often. -/
theorem second_sentence :
    (∀ (s : ℕ → Bool) (F : Finset ℕ) (b : Bool), ∃ t : ℕ → Bool, (∀ i ∈ F, t i = s i) ∧
      {n | t n = b}.Finite) ∧
    ¬ ∃ ans : (ℕ → Bool) → Bool, FinitelyRead ans ∧ ∀ s : ℕ → Bool, {n | s n = ans s}.Infinite := by
  have key : ∀ (s : ℕ → Bool) (F : Finset ℕ) (b : Bool), ∃ t : ℕ → Bool, (∀ i ∈ F, t i = s i) ∧
      {n | t n = b}.Finite := by
    intro s F b
    refine ⟨fun i => if i ∈ F then s i else !b, fun i hi => ite_eq_left hi,
      F.finite_toSet.subset fun i (hi : (if i ∈ F then s i else !b) = b) => ?_⟩
    by_contra h
    rw [ite_eq_right (show i ∉ F from h)] at hi
    exact Bool.not_ne_self b hi
  refine ⟨key, ?_⟩
  rintro ⟨ans, hf, h⟩
  obtain ⟨F, hF⟩ := hf fun _ => false
  obtain ⟨t, ht, hb⟩ := key (fun _ => false) F (ans fun _ => false)
  exact h t (by rw [hF t ht]; exact hb)

/-- `S` consists of `k` places at which the same stands. -/
def Alike (k : ℕ) (s : ℕ → Bool) (S : Finset ℕ) : Prop :=
  S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, s i = s j

/-- The places from `1` to `2k - 1` at which `b` stands. -/
def placesOf (k : ℕ) (s : ℕ → Bool) (b : Bool) : Finset ℕ :=
  (Finset.Icc 1 (2 * k - 1)).filter fun i => s i = b

/-- The first `k` places of the value that stands at least `k` times among the places `1, …, 2k - 1`. -/
def firstPlaces (k : ℕ) (s : ℕ → Bool) : Finset ℕ :=
  (((placesOf k s (decide (k ≤ (placesOf k s true).card))).sort (· ≤ ·)).take k).toFinset

/-- The machine for the third sentence. -/
def placesMachine (k : ℕ) : Machine Bool (Finset ℕ) := scan (firstPlaces k) (2 * k - 1) fun _ => false

theorem placesOf_card (k : ℕ) (s : ℕ → Bool) :
    (placesOf k s true).card + (placesOf k s false).card = 2 * k - 1 := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (2 * k - 1)) fun i => s i = true
  simp only [Bool.not_eq_true, Nat.card_Icc] at this
  exact this

/-- An opponent of the machine: he has already put noughts at the places in `Z` and ones at those in `O`,
at most `K` of each, and goes on so that neither of the two occurs more than `K` times. -/
theorem opponent {K : ℕ} (hK : 1 ≤ K) (M : Machine Bool (Finset ℕ)) (Z O : Finset ℕ)
    (hd : Disjoint Z O) (hZ : Z.card ≤ K) (hO : O.card ≤ K)
    (hq : ∀ s : ℕ → Bool, (∀ i ∈ Z, s i = false) → (∀ i ∈ O, s i = true) →
      Z.card + O.card + M.questions s ≤ 2 * K) :
    ∃ s : ℕ → Bool, (∀ i ∈ Z, s i = false) ∧ (∀ i ∈ O, s i = true) ∧
      ¬ Alike (K + 1) s (M.run s) := by
  induction M generalizing Z O with
  | answer S =>
    have base : ∀ i, i ∈ Z → i ∉ O := fun i h h' => Finset.disjoint_left.1 hd h h'
    by_cases hc : S.card = K + 1
    swap
    · exact ⟨fun i => decide (i ∈ O), fun i hi => decide_eq_false (base i hi),
        fun i hi => decide_eq_true hi, fun h => hc h.1⟩
    by_cases hS : S ⊆ Z ∪ O
    · have h1 : ¬ S ⊆ Z := fun h => by have := Finset.card_le_card h; omega
      have h2 : ¬ S ⊆ O := fun h => by have := Finset.card_le_card h; omega
      obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 h1
      obtain ⟨j, hj, hj'⟩ := Finset.not_subset.1 h2
      refine ⟨fun i => decide (i ∈ O), fun i hi => decide_eq_false (base i hi),
        fun i hi => decide_eq_true hi, fun h => ?_⟩
      have e := h.2 i hi j hj
      have hiO : i ∈ O := (Finset.mem_union.1 (hS hi)).resolve_left hi'
      simp only [hiO, hj', decide_true, decide_false] at e
      exact Bool.noConfusion e
    · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 hS
      rw [Finset.mem_union, not_or] at hi'
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
      refine ⟨Function.update (fun i => decide (i ∈ O)) i (!decide (j ∈ O)), fun l hl => ?_,
        fun l hl => ?_, fun h => ?_⟩
      · rw [Function.update_of_ne fun h : l = i => hi'.1 (h ▸ hl)]
        exact decide_eq_false (base l hl)
      · rw [Function.update_of_ne fun h : l = i => hi'.2 (h ▸ hl)]
        exact decide_eq_true hl
      · have e := h.2 i hi j hj
        rw [Function.update_self, Function.update_of_ne hji] at e
        exact Bool.not_ne_self _ e
  | ask n next ih =>
    by_cases h1 : n ∈ Z
    · obtain ⟨s, a, b, c⟩ := ih false Z O hd hZ hO fun s a b => by
        have := hq s a b
        rw [Machine.questions, a n h1] at this
        omega
      exact ⟨s, a, b, by rw [Machine.run, a n h1]; exact c⟩
    by_cases h2 : n ∈ O
    · obtain ⟨s, a, b, c⟩ := ih true Z O hd hZ hO fun s a b => by
        have := hq s a b
        rw [Machine.questions, b n h2] at this
        omega
      exact ⟨s, a, b, by rw [Machine.run, b n h2]; exact c⟩
    have room : Z.card + O.card + 1 ≤ 2 * K := by
      have := hq (fun i => decide (i ∈ O))
        (fun i hi => decide_eq_false (Finset.disjoint_left.1 hd hi)) fun i hi => decide_eq_true hi
      rw [Machine.questions] at this
      omega
    by_cases h3 : Z.card < K
    · have hc := Finset.card_insert_of_notMem h1
      obtain ⟨s, a, b, c⟩ := ih false (insert n Z) O (Finset.disjoint_insert_left.2 ⟨h2, hd⟩)
        (by omega) hO fun s a b => by
          have := hq s (fun i hi => a i (Finset.mem_insert_of_mem hi)) b
          rw [Machine.questions, a n (Finset.mem_insert_self _ _)] at this
          omega
      exact ⟨s, fun i hi => a i (Finset.mem_insert_of_mem hi), b, by
        rw [Machine.run, a n (Finset.mem_insert_self _ _)]; exact c⟩
    · have hc := Finset.card_insert_of_notMem h2
      obtain ⟨s, a, b, c⟩ := ih true Z (insert n O) (Finset.disjoint_insert_right.2 ⟨h1, hd⟩)
        hZ (by omega) fun s a b => by
          have := hq s a fun i hi => b i (Finset.mem_insert_of_mem hi)
          rw [Machine.questions, b n (Finset.mem_insert_self _ _)] at this
          omega
      exact ⟨s, a, fun i hi => b i (Finset.mem_insert_of_mem hi), by
        rw [Machine.run, b n (Finset.mem_insert_self _ _)]; exact c⟩

/-- The same machine, that keeps the value to itself and hands over only the places. -/
def forget : Machine Bool (Bool × Finset ℕ) → Machine Bool (Finset ℕ)
  | .answer a => .answer a.2
  | .ask n next => .ask n fun v => forget (next v)

/-- Assignment `hand-it-over`, the third sentence. For `k ≥ 1` there is a machine that hands over `k`
places at which the same stands, after `2k - 1` questions. Among any `2k - 1` members a value occurs `k`
times, and for each smaller number of members this can fail. For `k ≥ 2` no machine that always asks fewer
than `2k - 1` questions hands over such places. For `k = 1` a machine need not ask anything: at one place
the same always stands. If the machine has to say also which value stands at the places, then `2k - 1`
questions are needed for `k = 1` as well. -/
theorem third_sentence (k : ℕ) (hk : 1 ≤ k) :
    (∀ s, (placesMachine k).questions s = 2 * k - 1 ∧ Alike k s ((placesMachine k).run s)) ∧
    (∀ s : Fin (2 * k - 1) → Bool, ∃ b, k ≤ (Finset.univ.filter fun i => s i = b).card) ∧
    (∀ n < 2 * k - 1, ∃ s : Fin n → Bool, ∀ b, (Finset.univ.filter fun i => s i = b).card < k) ∧
    (2 ≤ k → ¬ ∃ M : Machine Bool (Finset ℕ), ∀ s, M.questions s < 2 * k - 1 ∧ Alike k s (M.run s)) ∧
    (k = 1 → ∃ M : Machine Bool (Finset ℕ), ∀ s, M.questions s = 0 ∧ Alike k s (M.run s)) ∧
    ¬ ∃ M : Machine Bool (Bool × Finset ℕ), ∀ s, M.questions s < 2 * k - 1 ∧
      (M.run s).2.card = k ∧ ∀ i ∈ (M.run s).2, s i = (M.run s).1 := by
  have low : 2 ≤ k → ¬ ∃ M : Machine Bool (Finset ℕ), ∀ s, M.questions s < 2 * k - 1 ∧
      Alike k s (M.run s) := by
    rintro h2 ⟨M, hM⟩
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    obtain ⟨s, -, -, h⟩ := opponent (K := K) (by omega) M ∅ ∅ (Finset.disjoint_empty_left _)
      (by simp) (by simp) fun s _ _ => by
        have := (hM s).1
        simp only [Finset.card_empty]
        omega
    exact h (hM s).2
  refine ⟨fun s => ⟨scan_questions .., ?_⟩, fun s => ?_, fun n hn => ?_, low, ?_, ?_⟩
  · have e : (placesMachine k).run s = firstPlaces k s := by
      have ag : ∀ b, placesOf k (fun i => if 1 ≤ i ∧ i ≤ 2 * k - 1 then s i else false) b =
          placesOf k s b := fun b => Finset.filter_congr fun i hi => by
        change (if 1 ≤ i ∧ i ≤ 2 * k - 1 then s i else false) = b ↔ _
        rw [ite_eq_left (Finset.mem_Icc.1 hi)]
      rw [placesMachine, scan_run, firstPlaces, firstPlaces, ag, ag]
    rw [e]
    have hc : k ≤ (placesOf k s (decide (k ≤ (placesOf k s true).card))).card := by
      by_cases h : k ≤ (placesOf k s true).card
      · rw [decide_eq_true h]; exact h
      · rw [decide_eq_false h]
        have := placesOf_card k s
        omega
    generalize hb : decide (k ≤ (placesOf k s true).card) = b at hc
    rw [firstPlaces, hb]
    constructor
    · rw [List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup (Finset.sort_nodup _ _)),
        List.length_take, Finset.length_sort]
      exact min_eq_left hc
    · have mem : ∀ i ∈ (((placesOf k s b).sort (· ≤ ·)).take k).toFinset, s i = b := fun i hi =>
        (Finset.mem_filter.1 ((Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hi)))).2
      exact fun i hi j hj => (mem i hi).trans (mem j hj).symm
  · by_contra h
    push Not at h
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k - 1))))
      fun i => s i = true
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this
    have h1 := h true
    have h2 := h false
    omega
  · refine ⟨fun i => decide ((i : ℕ) < k - 1), fun b => ?_⟩
    have inj : ∀ S : Finset (Fin n), (S.image Fin.val).card = S.card := fun S =>
      Finset.card_image_of_injective S Fin.val_injective
    rw [← inj]
    cases b with
    | true =>
      refine (Finset.card_le_card (t := Finset.range (k - 1)) fun i hi => ?_).trans_lt
        (by rw [Finset.card_range]; omega)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2 (of_decide_eq_true (Finset.mem_filter.1 hj).2)
    | false =>
      refine (Finset.card_le_card (t := Finset.Ico (k - 1) n) fun i hi => ?_).trans_lt
        (by rw [Nat.card_Ico]; omega)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_Ico.2 ⟨not_lt.1 (of_decide_eq_false (Finset.mem_filter.1 hj).2), j.2⟩
  · rintro rfl
    refine ⟨.answer {1}, fun s => ⟨rfl, rfl, fun i hi j hj => ?_⟩⟩
    rw [Finset.mem_singleton.1 hi, Finset.mem_singleton.1 hj]
  · rintro ⟨M, hM⟩
    rcases Nat.lt_or_ge 1 k with h2 | h1
    · have hf : ∀ (M : Machine Bool (Bool × Finset ℕ)) s,
          (forget M).run s = (M.run s).2 ∧ (forget M).questions s = M.questions s := by
        intro M s
        induction M with
        | answer a => exact ⟨rfl, rfl⟩
        | ask n next ih => exact ⟨(ih _).1, congrArg (· + 1) (ih _).2⟩
      refine low h2 ⟨forget M, fun s => ?_⟩
      rw [(hf M s).1, (hf M s).2]
      obtain ⟨a, b, c⟩ := hM s
      exact ⟨a, b, fun i hi j hj => (c i hi).trans (c j hj).symm⟩
    · obtain rfl : k = 1 := by omega
      cases M with
      | ask n next =>
        have := (hM fun _ => false).1
        rw [Machine.questions] at this
        omega
      | answer a =>
        obtain ⟨-, hc, h⟩ := hM fun _ => !a.1
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [hc]; exact Nat.one_pos)
        exact Bool.not_ne_self _ (h i hi)

end Machines

/-! ### How many things can one say about one statement? -/

section OneLetter

open Arche.Lessons.Lambda.Kripke (F D neg Val forces)
open Arche.Lessons.First.W1Types.Heyting

/-- The formulas made from the letter `p` and `⊥` with "if". -/
inductive OnlyIf : F → Prop
  | p : OnlyIf (.p 0)
  | bot : OnlyIf .bot
  | imp {a b : F} : OnlyIf a → OnlyIf b → OnlyIf (.imp a b)

/-- The formulas made from the letter `p` and `⊥` with "if" and "and". -/
inductive IfAnd : F → Prop
  | p : IfAnd (.p 0)
  | bot : IfAnd .bot
  | imp {a b : F} : IfAnd a → IfAnd b → IfAnd (.imp a b)
  | conj {a b : F} : IfAnd a → IfAnd b → IfAnd (.conj a b)

/-- The formulas made from the letter `p` and `⊥` with "if" and "or". -/
inductive IfOr : F → Prop
  | p : IfOr (.p 0)
  | bot : IfOr .bot
  | imp {a b : F} : IfOr a → IfOr b → IfOr (.imp a b)
  | disj {a b : F} : IfOr a → IfOr b → IfOr (.disj a b)

/-- All formulas made from the letter `p` and `⊥` with "if", "and", "or". -/
inductive One : F → Prop
  | p : One (.p 0)
  | bot : One .bot
  | imp {a b : F} : One a → One b → One (.imp a b)
  | conj {a b : F} : One a → One b → One (.conj a b)
  | disj {a b : F} : One a → One b → One (.disj a b)

theorem OnlyIf.ifAnd {a : F} (h : OnlyIf a) : IfAnd a := by
  induction h with
  | p => exact .p
  | bot => exact .bot
  | imp _ _ i j => exact .imp i j

theorem IfAnd.one {a : F} (h : IfAnd a) : One a := by
  induction h with
  | p => exact .p
  | bot => exact .bot
  | imp _ _ i j => exact .imp i j
  | conj _ _ i j => exact .conj i j

theorem IfOr.one {a : F} (h : IfOr a) : One a := by
  induction h with
  | p => exact .p
  | bot => exact .bot
  | imp _ _ i j => exact .imp i j
  | disj _ _ i j => exact .disj i j

/-- Two formulas count as the same if each can be deduced from the other, by the rules under which
"`p` or not `p`" cannot be deduced. -/
def Same (a b : F) : Prop := D {a} b ∧ D {b} a

/-- All formulas "`x` or not `x`". -/
def Middle : Set F := {a | ∃ x, a = .disj x (neg x)}

/-- The same with the additional assumptions "`x` or not `x`" for all formulas `x`. -/
def SameClassically (a b : F) : Prop := D (insert a Middle) b ∧ D (insert b Middle) a

/-- The table of a formula: its value for `p` true and for `p` false. -/
noncomputable def table (a : F) : Bool → Bool := fun b => val (fun _ => b) a

/-- The six formulas of the note. -/
def six : Fin 6 → F :=
  ![.bot, .p 0, neg (.p 0), neg (neg (.p 0)), .imp (neg (neg (.p 0))) (.p 0), .imp (.p 0) (.p 0)]

theorem six_onlyIf (i : Fin 6) : OnlyIf (six i) := by
  have n : OnlyIf (neg (.p 0)) := .imp .p .bot
  have nn : OnlyIf (neg (neg (.p 0))) := .imp n .bot
  fin_cases i
  exacts [.bot, .p, n, nn, .imp nn .p, .imp .p .p]

section Algebra

variable {H : Type*} [HeytingAlgebra H]

/-- In every Heyting algebra the value of a formula in one letter `x` is known on the part `x` and on the
part `¬x` from the table: there it is everything or nothing. -/
theorem value_on_parts (v : ℕ → H) {a : F} (h : One a) :
    (v 0 ⊓ val v a = if table a true then v 0 else ⊥) ∧
      (v 0)ᶜ ⊓ val v a = if table a false then (v 0)ᶜ else ⊥ := by
  have step : ∀ (x s t : H) (b c : Bool), x ⊓ s = (if b then x else ⊥) → x ⊓ t = (if c then x else ⊥) →
      x ⊓ (s ⇨ t) = (if b ⇨ c then x else ⊥) ∧ x ⊓ (s ⊓ t) = (if b ⊓ c then x else ⊥) ∧
      x ⊓ (s ⊔ t) = (if b ⊔ c then x else ⊥) := by
    intro x s t b c hs ht
    refine ⟨?_, ?_, ?_⟩
    · cases b with
      | false =>
        have : x ≤ s ⇨ t := le_himp_iff.2 (hs.le.trans bot_le)
        cases c <;> exact inf_eq_left.2 this
      | true =>
        have hx : x ≤ s := inf_eq_left.1 hs
        cases c with
        | true => exact inf_eq_left.2 (le_himp_iff.2 (inf_le_left.trans (inf_eq_left.1 ht)))
        | false =>
          refine le_bot_iff.1 ((le_inf inf_le_left ?_).trans ht.le)
          exact (le_inf inf_le_right (inf_le_left.trans hx)).trans himp_inf_le
    · rw [← inf_assoc, hs]
      cases b
      · exact bot_inf_eq _
      · exact ht.trans (by cases c <;> rfl)
    · rw [inf_sup_left, hs, ht]
      cases b <;> cases c <;> simp
  induction h with
  | p => exact ⟨inf_idem _, compl_inf_self _⟩
  | bot => exact ⟨inf_bot_eq _, inf_bot_eq _⟩
  | imp _ _ i j => exact ⟨(step _ _ _ _ _ i.1 j.1).1, (step _ _ _ _ _ i.2 j.2).1⟩
  | conj _ _ i j => exact ⟨(step _ _ _ _ _ i.1 j.1).2.1, (step _ _ _ _ _ i.2 j.2).2.1⟩
  | disj _ _ i j => exact ⟨(step _ _ _ _ _ i.1 j.1).2.2, (step _ _ _ _ _ i.2 j.2).2.2⟩

/-- The six values `0, x, ¬x, ¬¬x, ¬¬x → x, 1`. -/
def sixValues (x : H) : Fin 6 → H := ![⊥, x, xᶜ, xᶜᶜ, xᶜᶜ ⇨ x, ⊤]

/-- The table for "if" between the six formulas: the row is the condition. -/
def ifTable : Fin 6 → Fin 6 → Fin 6 :=
  ![![5, 5, 5, 5, 5, 5], ![2, 5, 2, 5, 5, 5], ![3, 3, 5, 3, 5, 5], ![2, 4, 2, 5, 4, 5],
    ![0, 3, 2, 3, 5, 5], ![0, 1, 2, 3, 4, 5]]

/-- The table for "and" between the six formulas. -/
def andTable : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 1, 1], ![0, 0, 2, 0, 2, 2], ![0, 1, 0, 3, 1, 3],
    ![0, 1, 2, 1, 4, 4], ![0, 1, 2, 3, 4, 5]]

/-- The two tables are right in every Heyting algebra. -/
theorem tables (x : H) (i j : Fin 6) :
    sixValues x i ⇨ sixValues x j = sixValues x (ifTable i j) ∧
      sixValues x i ⊓ sixValues x j = sixValues x (andTable i j) := by
  have h1 : x ≤ xᶜᶜ := le_compl_compl
  have h2 : x ≤ xᶜᶜ ⇨ x := le_himp
  have h3 : xᶜ ≤ xᶜᶜ ⇨ x := le_himp_iff.2 ((inf_compl_self xᶜ).le.trans bot_le)
  have h4 : xᶜᶜ ⊓ (xᶜᶜ ⇨ x) = x := le_antisymm inf_himp_le (le_inf h1 h2)
  have n1 : x ⊓ xᶜ = ⊥ := inf_compl_self x
  have n2 : xᶜ ⊓ xᶜᶜ = ⊥ := inf_compl_self xᶜ
  have t1 : x ⇨ xᶜ = xᶜ := by rw [← himp_bot, himp_himp, inf_idem]
  have t2 : xᶜ ⇨ x = xᶜᶜ := le_antisymm
    (le_compl_iff_disjoint_right.2 (disjoint_iff.2 (le_bot_iff.1
      ((le_inf himp_inf_le inf_le_right).trans n1.le))))
    (le_himp_iff.2 ((inf_comm _ _).le.trans (n2.le.trans bot_le)))
  have t3 : xᶜ ⇨ xᶜᶜ = xᶜᶜ := by rw [← himp_bot xᶜ, himp_himp, inf_idem]
  have t4 : xᶜᶜ ⇨ xᶜ = xᶜ := le_antisymm
    (le_compl_iff_disjoint_right.2 (disjoint_iff.2 (le_bot_iff.1
      ((le_inf inf_le_right ((inf_le_inf_left _ h1).trans himp_inf_le)).trans n1.le)))) le_himp
  have t5 : xᶜᶜ ⇨ (xᶜᶜ ⇨ x) = xᶜᶜ ⇨ x := by rw [himp_himp, inf_idem]
  have t6 : (xᶜᶜ ⇨ x)ᶜ = ⊥ := le_bot_iff.1
    ((le_inf (compl_anti h2) (compl_anti h3)).trans n2.le)
  have t7 : (xᶜᶜ ⇨ x) ⇨ x = xᶜᶜ := le_antisymm
    ((himp_le_himp_right h3).trans t2.le) (le_himp_iff.2 h4.le)
  have t8 : (xᶜᶜ ⇨ x) ⇨ xᶜ = xᶜ := le_antisymm ((himp_le_himp_right h2).trans t1.le) le_himp
  have t9 : (xᶜᶜ ⇨ x) ⇨ xᶜᶜ = xᶜᶜ := le_antisymm ((himp_le_himp_right h3).trans t3.le) le_himp
  have c1 : x ⇨ xᶜᶜ = ⊤ := himp_eq_top_iff.2 h1
  have c2 : x ⇨ (xᶜᶜ ⇨ x) = ⊤ := himp_eq_top_iff.2 h2
  have c3 : xᶜ ⇨ (xᶜᶜ ⇨ x) = ⊤ := himp_eq_top_iff.2 h3
  have m1 : x ⊓ xᶜᶜ = x := inf_eq_left.2 h1
  constructor
  · fin_cases i <;> fin_cases j <;>
      simp [sixValues, ifTable, t1, t2, t3, t4, t5, t6, t7, t8, t9, c1, c2, c3]
  · fin_cases i <;> fin_cases j <;>
      simp [sixValues, andTable, h4, n1, n2, m1, inf_comm xᶜ x, inf_comm xᶜᶜ,
        inf_comm (xᶜᶜ ⇨ x)]

end Algebra

theorem same_iff {a b : F} : Same a b ↔ cls a = cls b := cls_eq.symm

theorem Same.val_eq {H : Type*} [HeytingAlgebra H] {a b : F} (h : Same a b) (v : ℕ → H) :
    val v a = val v b :=
  le_antisymm (sound v h.1 _ (by rintro _ rfl; exact le_rfl)) (sound v h.2 _ (by rintro _ rfl; exact le_rfl))

/-- The values of the six formulas are the six values. -/
theorem val_six {H : Type*} [HeytingAlgebra H] (v : ℕ → H) (i : Fin 6) :
    val v (six i) = sixValues (v 0) i := by
  fin_cases i <;> simp [six, sixValues, neg, val]

theorem cls_six (i : Fin 6) : cls (six i) = sixValues (cls (.p 0)) i := by
  rw [← val_cls, val_six]

/-- Deduction with the additional assumptions agrees with calculating with true and false, for the
formulas in one letter. -/
theorem classical_iff {a b : F} (ha : One a) (hb : One b) :
    SameClassically a b ↔ table a = table b := by
  have dir : ∀ {a b : F}, One a → One b → (D (insert a Middle) b ↔ table a ≤ table b) := by
    intro a b ha hb
    constructor
    · intro d c
      refine sound (fun _ => c) d _ ?_
      rintro y (rfl | ⟨x, rfl⟩)
      · exact le_rfl
      · have : val (fun _ => c) (.disj x (neg x)) = ⊤ := by
          rw [val, val_neg]
          exact sup_compl_eq_top
        rw [this]
        exact le_top
    · intro h
      let v : ℕ → L := fun i => cls (.p i)
      have hle : val v a ⊓ (v 0 ⊔ (v 0)ᶜ) ≤ val v b := by
        rw [inf_sup_left]
        refine sup_le ?_ ?_
        · have h1 := h true
          have e := (value_on_parts v ha).1
          have e' := (value_on_parts v hb).1
          rw [inf_comm, e]
          cases ht : table a true
          · simp
          · rw [ht] at h1
            rw [show table b true = true from top_le_iff.1 h1] at e'
            simpa using inf_eq_left.1 e'
        · have h1 := h false
          have e := (value_on_parts v ha).2
          have e' := (value_on_parts v hb).2
          rw [inf_comm, e]
          cases ht : table a false
          · simp
          · rw [ht] at h1
            rw [show table b false = true from top_le_iff.1 h1] at e'
            simpa using inf_eq_left.1 e'
      have hc : cls (.conj a (.disj (.p 0) (neg (.p 0)))) ≤ cls b := by
        rw [← val_cls, ← val_cls b, val, val, val_neg]
        exact hle
      exact cut (.pair (.hyp (Set.mem_insert _ _)) (.hyp (Set.mem_insert_of_mem _ ⟨_, rfl⟩)))
        (cls_le.1 hc)
  rw [SameClassically, dir ha hb, dir hb ha, le_antisymm_iff]

/-- Assignment `how-many-sentences`, part 1: with true and false there are four formulas in one letter.
Every table occurs, for `⊥`, `p`, `¬p` and `p → p`, and two formulas have the same table exactly if each
can be deduced from the other with the help of "`x` or not `x`". -/
theorem four_classically :
    (∀ a b, One a → One b → (SameClassically a b ↔ table a = table b)) ∧
    (table '' {a | One a}).ncard = 4 ∧
    (∀ a, One a → ∃! i : Fin 4, SameClassically a (![.bot, .p 0, neg (.p 0), .imp (.p 0) (.p 0)] i)) := by
  let four : Fin 4 → F := ![.bot, .p 0, neg (.p 0), .imp (.p 0) (.p 0)]
  have h4 : ∀ i, One (four i) := by
    intro i
    fin_cases i
    exacts [.bot, .p, .imp .p .bot, .imp .p .p]
  have tab : ∀ i, table (four i) = ![fun _ => false, fun b => b, fun b => !b, fun _ => true] i := by
    intro i
    fin_cases i <;> funext b <;> cases b <;> rfl
  have all : ∀ t : Bool → Bool, ∃ i : Fin 4,
      t = ![fun _ => false, fun b => b, fun b => !b, fun _ => true] i ∧
        ∀ j, t = ![fun _ => false, fun b => b, fun b => !b, fun _ => true] j → j = i := by decide
  refine ⟨fun a b => classical_iff, ?_, fun a ha => ?_⟩
  · have : table '' {a | One a} = Set.univ := Set.eq_univ_of_forall fun t => by
      obtain ⟨i, hi, -⟩ := all t
      exact ⟨four i, h4 i, (tab i).trans hi.symm⟩
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]
    rfl
  · obtain ⟨i, hi, hu⟩ := all (table a)
    refine ⟨i, (classical_iff ha (h4 i)).2 (hi.trans (tab i).symm), fun j hj => hu j ?_⟩
    exact ((classical_iff ha (h4 j)).1 hj).trans (tab j)

/-- Three values in a row tell the six formulas apart. -/
theorem six_apart {i j : Fin 6} (h : ∀ x : Fin 3, sixValues x i = sixValues x j) : i = j := by
  revert i j
  decide

/-- Assignment `how-many-sentences`, part 2: under the rules by which "`p` or not `p`" cannot be deduced,
there are exactly six formulas with "if" and `⊥` alone. No two of the six are the same, three values in a
row show it. The list is closed: each "if" between two of the list is again in the list, by the table
`ifTable`, and so every formula of this kind is the same as one of the six. With true and false some of
them were the same, for example `p` and `¬¬p`. If "and" is allowed too, nothing new comes. -/
theorem six_with_if :
    (¬ D ∅ (.disj (.p 0) (neg (.p 0)))) ∧
    (∀ i, OnlyIf (six i)) ∧
    (∀ i j, Same (six i) (six j) → i = j) ∧
    (∀ i j, i ≠ j → ∃ x : Fin 3, val (fun _ => x) (six i) ≠ val (fun _ => x) (six j)) ∧
    (∀ i j, Same (.imp (six i) (six j)) (six (ifTable i j)) ∧
      Same (.conj (six i) (six j)) (six (andTable i j))) ∧
    (∀ a, OnlyIf a → ∃! i, Same a (six i)) ∧
    (∀ a, IfAnd a → ∃! i, Same a (six i)) ∧
    (cls '' {a | OnlyIf a}).ncard = 6 ∧ (cls '' {a | IfAnd a}).ncard = 6 ∧
    (SameClassically (six 1) (six 3) ∧ SameClassically (six 4) (six 5)) ∧
    ¬ Same (six 1) (six 3) ∧ ¬ Same (six 4) (six 5) := by
  have apart : ∀ i j, Same (six i) (six j) → i = j := fun i j h => six_apart fun x => by
    have := h.val_eq fun _ => x
    rwa [val_six, val_six] at this
  have tab : ∀ i j, Same (.imp (six i) (six j)) (six (ifTable i j)) ∧
      Same (.conj (six i) (six j)) (six (andTable i j)) := by
    intro i j
    rw [same_iff, same_iff, cls_six, cls_six, ← (tables _ i j).1, ← (tables _ i j).2, ← cls_six,
      ← cls_six]
    exact ⟨rfl, rfl⟩
  have reach : ∀ a, IfAnd a → ∃ i, Same a (six i) := by
    intro a h
    induction h with
    | p => exact ⟨1, .hyp rfl, .hyp rfl⟩
    | bot => exact ⟨0, .hyp rfl, .hyp rfl⟩
    | @imp a b _ _ ha hb =>
      obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨ifTable i j, same_iff.2 (Eq.trans ?_ (same_iff.1 (tab i j).1))⟩
      change cls a ⇨ cls b = cls (six i) ⇨ cls (six j)
      rw [same_iff.1 hi, same_iff.1 hj]
    | @conj a b _ _ ha hb =>
      obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨andTable i j, same_iff.2 (Eq.trans ?_ (same_iff.1 (tab i j).2))⟩
      change cls a ⊓ cls b = cls (six i) ⊓ cls (six j)
      rw [same_iff.1 hi, same_iff.1 hj]
  have reach' : ∀ a, IfAnd a → ∃! i, Same a (six i) := by
    intro a h
    obtain ⟨i, hi⟩ := reach a h
    exact ⟨i, hi, fun j hj => apart j i (same_iff.2 ((same_iff.1 hj).symm.trans (same_iff.1 hi)))⟩
  have inj : Function.Injective fun i => cls (six i) := fun i j h => apart i j (same_iff.2 h)
  have count : ∀ P : F → Prop, (∀ i, P (six i)) → (∀ a, P a → IfAnd a) →
      (cls '' {a | P a}).ncard = 6 := by
    intro P h1 h2
    have : cls '' {a | P a} = Set.range fun i => cls (six i) := by
      ext c
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨i, hi⟩ := reach a (h2 a ha)
        exact ⟨i, (same_iff.1 hi).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨six i, h1 i, rfl⟩
    rw [this, ← Nat.card_coe_set_eq, Nat.card_range_of_injective inj, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  refine ⟨(heyting_complete.{0}.2.2.1 0).1, six_onlyIf, apart, fun i j hij => ?_, tab,
    fun a h => reach' a h.ifAnd, reach', count _ six_onlyIf fun _ => OnlyIf.ifAnd,
    count _ (fun i => (six_onlyIf i).ifAnd) fun _ => id, ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · by_contra h
    push Not at h
    exact hij (six_apart fun x => by have := h x; rwa [val_six, val_six] at this)
  · exact (classical_iff (six_onlyIf 1).ifAnd.one (six_onlyIf 3).ifAnd.one).2
      (funext fun b => by cases b <;> rfl)
  · exact (classical_iff (six_onlyIf 4).ifAnd.one (six_onlyIf 5).ifAnd.one).2
      (funext fun b => by cases b <;> rfl)
  · exact absurd (apart _ _ h) (by decide)
  · exact absurd (apart _ _ h) (by decide)

/-- One side of the ladder: `p`, `¬p`, `¬¬p`, and then each formula is "if the one before, then one of
the two before that". -/
def ladder : ℕ → F
  | 0 => .p 0
  | 1 => neg (.p 0)
  | 2 => neg (neg (.p 0))
  | n + 3 => .imp (ladder (n + 2)) (.disj (ladder (n + 1)) (ladder n))

theorem ladder_ifOr (n : ℕ) : IfOr (ladder n) := by
  induction n using ladder.induct with
  | case1 => exact .p
  | case2 => exact .imp .p .bot
  | case3 => exact .imp (.imp .p .bot) .bot
  | case4 n h2 h1 h0 => exact .imp h2 (.disj h1 h0)

/-- An invented order of values: the points are `0, 1, 2, …`, and from `w` one sees `w` itself and all
points up to `w - 2`. -/
structure Point where
  /-- The number of the point. -/
  num : ℕ

instance : PartialOrder Point where
  le w u := u.num = w.num ∨ u.num + 2 ≤ w.num
  le_refl _ := Or.inl rfl
  le_trans a b c h k := by omega
  le_antisymm := by
    rintro ⟨a⟩ ⟨b⟩ h k
    simp only at h k
    exact congrArg Point.mk (by omega)

/-- The letter `p` holds only at the point `0`. -/
def atZero : Val Point where
  v _ w := w.num = 0
  mono := by
    intro _ w u (h : u.num = w.num ∨ u.num + 2 ≤ w.num) (k : w.num = 0)
    exact (by omega : u.num = 0)

/-- The formula with number `n` holds exactly at the points that one sees from `n`. -/
theorem forces_ladder (n : ℕ) (w : Point) :
    forces atZero (ladder n) w ↔ w.num = n ∨ w.num + 2 ≤ n := by
  induction n using ladder.induct generalizing w with
  | case1 =>
    change w.num = 0 ↔ _
    omega
  | case2 =>
    change (∀ u : Point, (u.num = w.num ∨ u.num + 2 ≤ w.num) → u.num = 0 → False) ↔ _
    constructor
    · intro h
      have h0 : ¬ (0 = w.num ∨ 0 + 2 ≤ w.num) := fun e => h ⟨0⟩ e rfl
      omega
    · intro h u hu h0
      omega
  | case3 =>
    change (∀ u : Point, (u.num = w.num ∨ u.num + 2 ≤ w.num) → forces atZero (ladder 1) u → False) ↔ _
    have one : ∀ u : Point, forces atZero (ladder 1) u ↔ u.num = 1 := by
      intro w
      change (∀ u : Point, (u.num = w.num ∨ u.num + 2 ≤ w.num) → u.num = 0 → False) ↔ _
      constructor
      · intro h
        have h0 : ¬ (0 = w.num ∨ 0 + 2 ≤ w.num) := fun e => h ⟨0⟩ e rfl
        omega
      · intro h u hu h0
        omega
    constructor
    · intro h
      have h0 : ¬ (1 = w.num ∨ 1 + 2 ≤ w.num) := fun e => h ⟨1⟩ e ((one _).2 rfl)
      omega
    · intro h u hu h0
      have := (one u).1 h0
      omega
  | case4 n h2 h1 h0 =>
    change (∀ u : Point, (u.num = w.num ∨ u.num + 2 ≤ w.num) → forces atZero (ladder (n + 2)) u →
      forces atZero (ladder (n + 1)) u ∨ forces atZero (ladder n) u) ↔ _
    constructor
    · intro h
      have h3 : n + 2 = w.num ∨ n + 2 + 2 ≤ w.num →
          (n + 2 = n + 1 ∨ n + 2 + 2 ≤ n + 1) ∨ n + 2 = n ∨ n + 2 + 2 ≤ n := fun e =>
        (h ⟨n + 2⟩ e ((h2 _).2 (Or.inl rfl))).imp (h1 _).1 (h0 _).1
      omega
    · intro h u hu h3
      rw [h2] at h3
      rw [h1, h0]
      omega

theorem ladder_le {m n : ℕ} (h : m + 2 ≤ n) : ladder m ≤ ladder n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pos : ∀ n, ladder (n + 1) ≤ ladder (n + 3) ∧ ladder n ≤ ladder (n + 3) := fun n =>
      ⟨.intro (.left (.hyp (by simp))), .intro (.right (.hyp (by simp)))⟩
    match n, h with
    | 2, h =>
      obtain rfl : m = 0 := by omega
      exact .intro (.mp (.hyp (Set.mem_insert _ _)) (.hyp (Set.mem_insert_of_mem _ rfl)))
    | n + 3, h =>
      rcases Nat.lt_or_ge n m with h1 | h1
      · obtain rfl : m = n + 1 := by omega
        exact (pos n).1
      · rcases h1.eq_or_lt with rfl | h2
        · exact (pos m).2
        · rcases Nat.lt_or_ge (m + 1) n with h3 | h3
          · exact (ih n (by omega) (by omega)).trans (pos n).2
          · exact (ih (n + 1) (by omega) (by omega)).trans (pos n).1

/-- Assignment `how-many-sentences`, parts 3 and 4: with "or" in addition there are infinitely many
formulas, even without "and". An endless list is `ladder`; in it the formula `m` implies the formula `n`
exactly if `m = n` or `m + 2 ≤ n`, so that neighbours in the list are not comparable. -/
theorem infinitely_many :
    (∀ n, IfOr (ladder n)) ∧
    (∀ m n, D {ladder m} (ladder n) ↔ m = n ∨ m + 2 ≤ n) ∧
    (∀ m n, Same (ladder m) (ladder n) → m = n) ∧
    (cls '' {a | IfOr a}).Infinite ∧ (cls '' {a | One a}).Infinite := by
  have order : ∀ m n, D {ladder m} (ladder n) ↔ m = n ∨ m + 2 ≤ n := by
    intro m n
    constructor
    · intro d
      exact (forces_ladder n ⟨m⟩).1 (Arche.Lessons.Lambda.Kripke.sound atZero d ⟨m⟩ (by
        rintro _ rfl
        exact (forces_ladder m ⟨m⟩).2 (Or.inl rfl)))
    · rintro (rfl | h)
      · exact .hyp rfl
      · exact ladder_le h
  have apart : ∀ m n, Same (ladder m) (ladder n) → m = n := by
    rintro m n ⟨h, k⟩
    rw [order] at h k
    omega
  have inf : (cls '' {a | IfOr a}).Infinite :=
    (Set.infinite_range_of_injective (f := fun n => cls (ladder n)) fun m n h =>
      apart m n (same_iff.2 h)).mono (by rintro _ ⟨n, rfl⟩; exact ⟨_, ladder_ifOr n, rfl⟩)
  exact ⟨ladder_ifOr, order, apart, inf, inf.mono (Set.image_mono fun _ => IfOr.one)⟩

end OneLetter

/-! ### When are two structures equal? -/

section Operations

open MulAction Equiv

universe u v w

variable {A : Type u} {B : Type v} {C : Type w}

/-- The operations on a type. -/
def Op (A : Type u) : Type u := A → A → A

/-- The equivalence `e` carries the operation `f` to the operation `g`. -/
def Carries (e : A ≃ B) (f : Op A) (g : Op B) : Prop := ∀ a b, e (f a b) = g (e a) (e b)

theorem Carries.symm {e : A ≃ B} {f : Op A} {g : Op B} (h : Carries e f g) : Carries e.symm g f := by
  intro a b
  rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem Carries.trans {e : A ≃ B} {e' : B ≃ C} {f : Op A} {g : Op B} {k : Op C} (h : Carries e f g)
    (h' : Carries e' g k) : Carries (e.trans e') f k := by
  intro a b
  rw [Equiv.trans_apply, h, h']
  rfl

/-- Types with an operation that count as equal: some equivalence carries the one operation to the
other. -/
def alike (A : Type u) : Setoid (Op A) where
  r f g := ∃ e : A ≃ A, Carries e f g
  iseqv := ⟨fun _ => ⟨Equiv.refl A, fun _ _ => rfl⟩,
    fun ⟨e, h⟩ => ⟨e.symm, h.symm⟩, fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e', h.trans h'⟩⟩

/-- The operations, counted up to equality of the types with an operation. -/
abbrev Classes (A : Type u) := Quotient (alike A)

/-- The ways in which a type with an operation is equal to itself. -/
abbrev Selves (f : Op A) := {e : A ≃ A // Carries e f f}

/-- The brackets do not matter. -/
def Assoc (f : Op A) : Prop := ∀ a b c, f a (f b c) = f (f a b) c

/-- That the brackets do not matter is a property that is carried over by every equivalence. -/
theorem assoc_carried {e : A ≃ B} {f : Op A} {g : Op B} (h : Carries e f g) : Assoc f ↔ Assoc g := by
  constructor
  · intro hf a b c
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨c, rfl⟩ := e.surjective c
    rw [← h, ← h, ← h, ← h, hf]
  · intro hg a b c
    apply e.injective
    rw [h, h, h, h, hg]

/-- The equivalences of `A` act on the operations. -/
instance : MulAction (Perm A) (Op A) where
  smul e f := fun a b => e (f (e⁻¹ a) (e⁻¹ b))
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_eq_iff {e : Perm A} {f g : Op A} : e • f = g ↔ Carries e f g := by
  have h : Carries e f (e • f) := fun a b => by
    change _ = e (f (e.symm (e a)) (e.symm (e b)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  constructor
  · rintro rfl
    exact h
  · intro h'
    funext a b
    have h1 := h (e.symm a) (e.symm b)
    rw [h', Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    exact h1.symm

theorem alike_eq : alike A = orbitRel (Perm A) (Op A) := by
  ext f g
  constructor
  · rintro ⟨e, h⟩
    exact (orbitRel (Perm A) (Op A)).symm ⟨e, smul_eq_iff.2 h⟩
  · intro h
    obtain ⟨e, he⟩ := (orbitRel (Perm A) (Op A)).symm h
    exact ⟨e, smul_eq_iff.1 he⟩

/-- An equivalence of types gives an equivalence of their operations, and it respects the classes. -/
def transport (k : A ≃ B) : Op A ≃ Op B where
  toFun f a b := k (f (k.symm a) (k.symm b))
  invFun g a b := k.symm (g (k a) (k b))
  left_inv f := by funext a b; simp only [Equiv.symm_apply_apply]
  right_inv g := by funext a b; simp only [Equiv.apply_symm_apply]

theorem transport_carries (k : A ≃ B) (f : Op A) : Carries k f (transport k f) := by
  intro a b
  change _ = k (f (k.symm (k a)) (k.symm (k b)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Along an equivalence `k` of types, what carries an operation to itself still does so. -/
theorem fixed_congr (k : A ≃ B) (e : A ≃ A) :
    Nat.card {f : Op A // Carries e f f} =
      Nat.card {g : Op B // Carries ((k.symm.trans e).trans k) g g} := by
  refine Nat.card_congr ((transport k).subtypeEquiv fun f => ?_)
  have h := transport_carries k f
  constructor
  · exact fun h' => (h.symm.trans h').trans h
  · intro h'
    have h2 := (h.trans h').trans h.symm
    have e1 : (k.trans ((k.symm.trans e).trans k)).trans k.symm = e := by
      ext a
      simp
    rwa [e1] at h2

/-- Equivalent types have equally many operations up to equality, and equally many for which the brackets
do not matter. -/
theorem classes_congr (k : A ≃ B) :
    Nat.card (Classes A) = Nat.card (Classes B) ∧
      Nat.card {c : Classes A // ∃ f, Assoc f ∧ Quotient.mk _ f = c} =
        Nat.card {c : Classes B // ∃ f, Assoc f ∧ Quotient.mk _ f = c} := by
  have rel : ∀ f g : Op A, (alike A).r f g ↔ (alike B).r (transport k f) (transport k g) := by
    intro f g
    have hf := transport_carries k f
    have hg := transport_carries k g
    exact ⟨fun ⟨e, h⟩ => ⟨_, (hf.symm.trans h).trans hg⟩, fun ⟨e, h⟩ => ⟨_, (hf.trans h).trans hg.symm⟩⟩
  let q : Classes A ≃ Classes B := Quotient.congr (transport k) rel
  refine ⟨Nat.card_congr q, Nat.card_congr (q.subtypeEquiv fun c => ?_)⟩
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨transport k f, (assoc_carried (transport_carries k f)).1 hf, rfl⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨(transport k).symm g, ?_, q.injective ?_⟩
    · rw [assoc_carried (transport_carries k _), Equiv.apply_symm_apply]
      exact hg
    · rw [← h]
      exact congrArg _ ((transport k).apply_symm_apply g)

/-- Assignment `equal-structures`, the rule of part 2, for every finite type `A`. The operations that
count as equal to `f`, times the ways in which `f` is equal to itself, give the number of all equivalences
of `A`. So the number of equivalences divided by the number of ways of being equal to itself, added up
over the classes, gives the number of all operations. And the numbers of ways of being equal to itself,
added up over all operations, give the number of classes times the number of equivalences. -/
theorem counting_rule (A : Type u) [Finite A] :
    (∀ f : Op A, Nat.card {g : Op A // ∃ e : A ≃ A, Carries e f g} * Nat.card (Selves f) =
      Nat.card (A ≃ A)) ∧
    (∀ f g : Op A, (∃ e : A ≃ A, Carries e f g) → Nat.card (Selves f) = Nat.card (Selves g)) ∧
    (∑ᶠ c : Classes A, Nat.card (A ≃ A) / Nat.card (Selves c.out) = Nat.card (Op A)) ∧
    (∑ᶠ f : Op A, Nat.card (Selves f) = Nat.card (Classes A) * Nat.card (A ≃ A)) ∧
    ∑ᶠ e : A ≃ A, Nat.card {f : Op A // Carries e f f} = Nat.card (Classes A) * Nat.card (A ≃ A) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Finite (Op A) := inferInstanceAs (Finite (A → A → A))
  have : Fintype (Op A) := Fintype.ofFinite _
  have : Fintype (Classes A) := Fintype.ofFinite _
  have orb : ∀ f : Op A, Nat.card {g : Op A // ∃ e : A ≃ A, Carries e f g} * Nat.card (Selves f) =
      Nat.card (A ≃ A) := by
    intro f
    have h := card_orbit_mul_card_stabilizer_eq_card_group (Perm A) f
    simp only [← Nat.card_eq_fintype_card] at h
    rw [← h]
    refine congrArg₂ (· * ·) (Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_))
      (Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_))
    · exact exists_congr fun e => smul_eq_iff.symm
    · exact smul_eq_iff.symm
  have pos : ∀ f : Op A, 0 < Nat.card (Selves f) := fun f =>
    have : Nonempty (Selves f) := ⟨⟨Equiv.refl A, fun _ _ => rfl⟩⟩
    Nat.card_pos
  have quo : ∀ f : Op A, Nat.card (A ≃ A) / Nat.card (Selves f) =
      Nat.card {g : Op A // ∃ e : A ≃ A, Carries e f g} := fun f => by
    rw [← orb f, Nat.mul_div_cancel _ (pos f)]
  have burn : ∑ᶠ e : A ≃ A, Nat.card {f : Op A // Carries e f f} =
      Nat.card (Classes A) * Nat.card (A ≃ A) := by
    have : Fintype (Quotient (orbitRel (Perm A) (Op A))) := Fintype.ofFinite _
    have h := sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm A) (Op A)
    simp only [← Nat.card_eq_fintype_card] at h
    rw [finsum_eq_sum_of_fintype, Classes, alike_eq]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f => smul_eq_iff.symm)
  refine ⟨orb, ?_, ?_, ?_, burn⟩
  · intro f g h
    have e : Nat.card {k : Op A // ∃ e : A ≃ A, Carries e f k} =
        Nat.card {k : Op A // ∃ e : A ≃ A, Carries e g k} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun k =>
        ⟨fun h' => (alike A).trans ((alike A).symm h) h', fun h' => (alike A).trans h h'⟩)
    have h1 := orb f
    rw [← orb g, e] at h1
    have : Nonempty {k : Op A // ∃ e : A ≃ A, Carries e g k} := ⟨⟨g, (alike A).refl g⟩⟩
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  · rw [finsum_eq_sum_of_fintype, Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (alike A))).symm,
      Nat.card_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [quo]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
    constructor
    · intro h
      exact (Quotient.sound ((alike A).symm h)).trans c.out_eq
    · intro h
      exact Quotient.exact (c.out_eq.trans h.symm)
  · rw [← burn, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    rw [← Nat.card_sigma, ← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
        invFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- Ten operations on the two truth values: always false; "and"; "`a` and not `b`"; "not `a`, but `b`";
"neither"; "exactly one of the two"; the first; the second; not the first; not the second. -/
def ten : Fin 10 → Op Bool :=
  ![fun _ _ => false, fun a b => a && b, fun a b => a && !b, fun a b => !a && b, fun a b => !a && !b,
    fun a b => xor a b, fun a _ => a, fun _ b => b, fun a _ => !a, fun _ b => !b]

theorem carries_bool (f g : Op Bool) :
    (∃ e : Bool ≃ Bool, Carries e f g) ↔ f = g ∨ ∀ a b, (!f a b) = g (!a) (!b) := by
  constructor
  · rintro ⟨e, h⟩
    have : ∀ e : Bool ≃ Bool, e = Equiv.refl Bool ∨ e = Equiv.boolNot := by decide
    rcases this e with rfl | rfl
    · exact Or.inl (funext fun a => funext fun b => h a b)
    · exact Or.inr h
  · rintro (rfl | h)
    · exact ⟨Equiv.refl Bool, fun _ _ => rfl⟩
    · exact ⟨Equiv.boolNot, h⟩

instance : Fintype (Op Bool) := inferInstanceAs (Fintype (Bool → Bool → Bool))
instance : DecidableEq (Op Bool) := inferInstanceAs (DecidableEq (Bool → Bool → Bool))

theorem ten_apart (i j : Fin 10) (h : ∃ e : Bool ≃ Bool, Carries e (ten i) (ten j)) : i = j := by
  rw [carries_bool] at h
  revert i j
  decide

theorem ten_all (f : Op Bool) : ∃ i, ∃ e : Bool ≃ Bool, Carries e (ten i) f := by
  simp only [carries_bool]
  revert f
  decide

/-- Assignment `equal-structures`, parts 1 to 3, on the truth values. Each operation is equal, as a
structure, to exactly one of the list `ten`; "or" to "and", by the exchange of true and false. The first
six are equal to themselves in one way, the last four in two ways. The brackets do not matter exactly for
the places 0, 1, 5, 6 and 7: always false, "and", "exactly one", the first, the second. The sum of the
numbers `2 / 1` and `2 / 2` is 16. -/
theorem ten_operations :
    (∀ f : Op Bool, ∃! i, ∃ e : Bool ≃ Bool, Carries e (ten i) f) ∧
    Carries Equiv.boolNot (ten 1) (fun a b => a || b) ∧
    (∀ i, Nat.card (Selves (ten i)) = if i.val < 6 then 1 else 2) ∧
    (∑ i, 2 / Nat.card (Selves (ten i)) = 16) ∧
    ∀ i, Assoc (ten i) ↔ i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  have selves : ∀ i, Nat.card (Selves (ten i)) = if i.val < 6 then 1 else 2 := by
    intro i
    have two : ∀ e : Bool ≃ Bool, e = Equiv.refl Bool ∨ e = Equiv.boolNot := by decide
    have key : ∀ i, (∀ a b, (!ten i a b) = ten i (!a) (!b)) ↔ ¬ i.val < 6 := by decide
    by_cases hi : i.val < 6
    · rw [ite_eq_left hi, Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun e e' => ?_⟩, ⟨⟨Equiv.refl Bool, fun _ _ => rfl⟩⟩⟩
      have : ∀ e : Selves (ten i), e.1 = Equiv.refl Bool := fun e =>
        (two e.1).resolve_right fun h => (key i).1 (fun a b => by
          have h' := e.2 a b
          rw [h] at h'
          exact h') hi
      exact Subtype.ext ((this e).trans (this e').symm)
    · rw [ite_eq_right hi]
      have all : ∀ e : Bool ≃ Bool, Carries e (ten i) (ten i) := fun e => by
        rcases two e with rfl | rfl
        · exact fun _ _ => rfl
        · exact (key i).2 hi
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv all), Nat.card_eq_fintype_card]
      decide
  refine ⟨fun f => ?_, by unfold Carries; decide, selves, ?_, by unfold Assoc; decide⟩
  · obtain ⟨i, hi⟩ := ten_all f
    exact ⟨i, hi, fun j hj => ten_apart j i ((alike Bool).trans hj ((alike Bool).symm hi))⟩
  · simp only [selves]
    decide

/-- Assignment `equal-structures`, parts 1 and 3, on every type with two elements: there are 16
operations, 10 if equal ones are counted once, and 5 of these for which the brackets do not matter. -/
theorem two_elements (A : Type u) (h : Nat.card A = 2) :
    Nat.card (Op A) = 16 ∧ Nat.card (Classes A) = 10 ∧
      Nat.card {c : Classes A // ∃ f, Assoc f ∧ Quotient.mk _ f = c} = 5 := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have k : A ≃ Bool := (Finite.equivFinOfCardEq h).trans finTwoEquiv
  let q : Fin 10 → Classes Bool := fun i => Quotient.mk _ (ten i)
  have inj : Function.Injective q := fun i j h => ten_apart i j (Quotient.exact h)
  have sur : Function.Surjective q := by
    rintro ⟨f⟩
    obtain ⟨i, hi⟩ := ten_all f
    exact ⟨i, Quotient.sound hi⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_congr (transport k), Nat.card_eq_fintype_card]
    rfl
  · rw [(classes_congr k).1, ← Nat.card_congr (Equiv.ofBijective q ⟨inj, sur⟩), Nat.card_eq_fintype_card]
    rfl
  · rw [(classes_congr k).2, ← Nat.card_congr ((Equiv.ofBijective q ⟨inj, sur⟩).subtypeEquiv
      (p := fun i => i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 7) fun i => ?_), Nat.card_eq_fintype_card]
    · rfl
    · rw [← ten_operations.2.2.2.2 i]
      constructor
      · exact fun h => ⟨_, h, rfl⟩
      · rintro ⟨f, hf, h⟩
        obtain ⟨e, he⟩ := Quotient.exact h
        exact (assoc_carried he).1 hf

/-- The exchange of the first two elements carries 81 operations to themselves: one may choose four
values. -/
theorem fixed_swap : Nat.card {f : Op (Fin 3) // Carries (swap 0 1) f f} = 81 := by
  let s : Fin 3 ≃ Fin 3 := swap 0 1
  have ss : ∀ a, s (s a) = a := by decide
  let mk : (Fin 4 → Fin 3) → Op (Fin 3) := fun t =>
    ![![t 0, t 1, t 2], ![s (t 1), s (t 0), s (t 2)], ![t 3, s (t 3), 2]]
  have hm : ∀ t, Carries s (mk t) (mk t) := by
    intro t a b
    fin_cases a <;> fin_cases b <;> first | rfl | exact ss _
  have bij : Function.Bijective fun t => (⟨mk t, hm t⟩ : {f : Op (Fin 3) // Carries s f f}) := by
    refine ⟨fun t t' h => ?_, fun ⟨f, hf⟩ => ⟨![f 0 0, f 0 1, f 0 2, f 2 0], Subtype.ext ?_⟩⟩
    · have h' : mk t = mk t' := congrArg Subtype.val h
      funext i
      fin_cases i
      exacts [congrFun (congrFun h' 0) 0, congrFun (congrFun h' 0) 1, congrFun (congrFun h' 0) 2,
        congrFun (congrFun h' 2) 0]
    · have two : ∀ a, a = s a → 2 = a := by decide
      funext a b
      fin_cases a <;> fin_cases b
      exacts [rfl, rfl, rfl, hf 0 1, hf 0 0, hf 0 2, rfl, hf 2 0, two _ (hf 2 2).symm]
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_eq_fintype_card]
  simp

/-- The turn of the three elements carries 27 operations to themselves: one may choose three values. -/
theorem fixed_turn : Nat.card {f : Op (Fin 3) // Carries (finRotate 3) f f} = 27 := by
  let c : Fin 3 ≃ Fin 3 := finRotate 3
  have ccc : ∀ a, c (c (c a)) = a := by decide
  let mk : (Fin 3 → Fin 3) → Op (Fin 3) := fun t =>
    ![![t 0, t 1, t 2], ![c (t 2), c (t 0), c (t 1)], ![c (c (t 1)), c (c (t 2)), c (c (t 0))]]
  have hm : ∀ t, Carries c (mk t) (mk t) := by
    intro t a b
    fin_cases a <;> fin_cases b <;> first | rfl | exact ccc _
  have bij : Function.Bijective fun t => (⟨mk t, hm t⟩ : {f : Op (Fin 3) // Carries c f f}) := by
    refine ⟨fun t t' h => ?_, fun ⟨f, hf⟩ => ⟨f 0, Subtype.ext ?_⟩⟩
    · have h' : mk t = mk t' := congrArg Subtype.val h
      funext i
      fin_cases i
      exacts [congrFun (congrFun h' 0) 0, congrFun (congrFun h' 0) 1, congrFun (congrFun h' 0) 2]
    · have next : ∀ a b, c (c (f a b)) = f (c (c a)) (c (c b)) := fun a b => by rw [hf, hf]
      funext a b
      fin_cases a <;> fin_cases b
      exacts [rfl, rfl, rfl, hf 0 2, hf 0 0, hf 0 1, next 0 1, next 0 2, next 0 0]
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_eq_fintype_card]
  simp

/-- Assignment `equal-structures`, part 4. Of the six equivalences of three elements with themselves, the
one that moves nothing carries all 19683 operations to themselves, each of the three that exchange two
elements carries 81, and each of the two others 27. -/
theorem fixed_three (e : Fin 3 ≃ Fin 3) :
    Nat.card {f : Op (Fin 3) // Carries e f f} =
      if e = Equiv.refl _ then 19683 else if e.trans e = Equiv.refl _ then 81 else 27 := by
  have cases : ∀ e : Fin 3 ≃ Fin 3, e = Equiv.refl _ ∨
      (e ≠ Equiv.refl _ ∧ e.trans e = Equiv.refl _ ∧
        ∃ k : Fin 3 ≃ Fin 3, e = (k.symm.trans (swap 0 1)).trans k) ∨
      (e ≠ Equiv.refl _ ∧ e.trans e ≠ Equiv.refl _ ∧
        ∃ k : Fin 3 ≃ Fin 3, e = (k.symm.trans (finRotate 3)).trans k) := by decide
  rcases cases e with rfl | ⟨h1, h2, k, hk⟩ | ⟨h1, h2, k, hk⟩
  · rw [ite_eq_left rfl, Nat.card_congr (Equiv.subtypeUnivEquiv
      (p := fun f : Op (Fin 3) => Carries (Equiv.refl _) f f) fun f _ _ => rfl)]
    change Nat.card (Fin 3 → Fin 3 → Fin 3) = _
    simp
  · rw [ite_eq_right h1, ite_eq_left h2, hk, ← fixed_congr, fixed_swap]
  · rw [ite_eq_right h1, ite_eq_right h2, hk, ← fixed_congr, fixed_turn]

/-- Assignment `equal-structures`, part 4, on every type with three elements: there are 3330 operations if
equal ones are counted once, since `19683 + 3 · 81 + 2 · 27 = 6 · 3330`. -/
theorem three_elements (A : Type u) (h : Nat.card A = 3) : Nat.card (Classes A) = 3330 := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have k : A ≃ Fin 3 := Finite.equivFinOfCardEq h
  rw [(classes_congr k).1]
  have b := (counting_rule (Fin 3)).2.2.2.2
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun e _ => fixed_three e,
    Nat.card_eq_fintype_card (α := Fin 3 ≃ Fin 3)] at b
  have s : (∑ e : Fin 3 ≃ Fin 3, if e = Equiv.refl _ then 19683 else
      if e.trans e = Equiv.refl _ then 81 else 27) = 3330 * 6 := by decide +kernel
  have six : Fintype.card (Fin 3 ≃ Fin 3) = 6 := by decide
  rw [s, six] at b
  omega

/-- Assignment `equal-structures`, part 5: an example in which it matters along which equality one carries
something. The operation "the first of the two" is equal to itself in two ways, and along the one `true`
goes to `true`, along the other to `false`. And equal structures need not have the same operation: "and"
and "or" are different functions, though an equivalence carries the one to the other. -/
theorem which_way :
    (Carries (Equiv.refl Bool) (ten 6) (ten 6) ∧ Carries Equiv.boolNot (ten 6) (ten 6) ∧
      Equiv.refl Bool true = true ∧ Equiv.boolNot true = false) ∧
    (∃ e : Bool ≃ Bool, Carries e (ten 1) fun a b => a || b) ∧ ten 1 ≠ fun a b => a || b :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩, ⟨_, ten_operations.2.1⟩,
    fun h => Bool.noConfusion (congrFun (congrFun h true) false)⟩

end Operations

end Arche.Drills.Claims.ProofObjects
