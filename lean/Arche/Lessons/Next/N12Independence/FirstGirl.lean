import Arche.Lessons.Next.N12Independence.StoppedSum

/-!
# Equal rounds until a first success, and children until the first girl

First come `n` independent rounds with equally likely results, and the number of rounds up to the
first success. They are used for the children here and for the die in `BeforeTheSix`.
-/

set_option autoImplicit false

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N12Independence.FirstGirl
open Arche.Lessons.FiniteChance.Space StoppedSum

/-! ## Rounds with equally likely results -/

section Rounds
variable {α : Type} [Fintype α] [Nonempty α] {n : ℕ}

/-- All sequences of `n` results are equally likely. -/
abbrev rounds (α : Type) [Fintype α] [Nonempty α] (n : ℕ) : Law (Fin n → α) := uniform (Fin n → α)

/-- The average over one round. -/
def avg (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

/-- What happens in round `i` is independent of everything that does not look at round `i`. -/
lemma apart (i : Fin n) (f : α → ℝ) (g : (Fin n → α) → ℝ)
    (hg : ∀ ω ω', (∀ j, j ≠ i → ω j = ω' j) → g ω = g ω') :
    E (rounds α n) (fun ω => f (ω i) * g ω) = avg f * E (rounds α n) g := by
  let e := Equiv.funSplitAt i α
  let g' (r : {j // j ≠ i} → α) : ℝ := g (e.symm (Classical.arbitrary α, r))
  have eg (x : α × ({j // j ≠ i} → α)) : g (e.symm x) = g' x.2 := by
    refine hg _ _ fun j hj => ?_
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have ef (x : α × ({j // j ≠ i} → α)) : e.symm x i = x.1 := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have card : (Fintype.card (Fin n → α) : ℝ) =
      Fintype.card α * Fintype.card ({j // j ≠ i} → α) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have pos : (Fintype.card α : ℝ) ≠ 0 := by simp [Fintype.card_ne_zero]
  have pos' : (Fintype.card ({j // j ≠ i} → α) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [uniformE, uniformE, ← e.symm.sum_comp, ← e.symm.sum_comp, card, avg]
  simp only [eg, ef, Fintype.sum_prod_type, ← mul_sum, sum_const, ← sum_mul, card_univ,
    nsmul_eq_mul]
  field_simp

lemma mean_round (i : Fin n) (f : α → ℝ) : E (rounds α n) (fun ω => f (ω i)) = avg f := by
  have := apart (α := α) i f (fun _ => 1) fun _ _ _ => rfl
  simpa [const] using this

/-- Numbers read from the rounds are independent of the earlier ones together. -/
lemma rounds_indep (f : α → ℝ) (i : Fin n) :
    Indep (rounds α n) (fun ω => f (ω i)) (past (fun j ω => f (ω j)) i) := by
  intro s v
  have := apart i (fun a => if f a = s then 1 else 0)
    (fun ω => if past (fun j ω => f (ω j)) i ω = v then 1 else 0) fun ω ω' h => by
      have : past (fun j ω => f (ω j)) i ω = past (fun j ω => f (ω j)) i ω' := by
        funext j
        exact congrArg f (h j j.2.ne)
      rw [this]
  rw [← mean_round i] at this
  simp only [indicator]
  convert this using 2
  · funext ω
    split_ifs <;> simp_all

/-! ## The first success -/

variable (S : α → Prop)

/-- The number of rounds before the first success, and `n` if there is no success. -/
def before (ω : Fin n → α) : ℕ :=
  Nat.find (p := fun k => k = n ∨ ∃ h : k < n, S (ω ⟨k, h⟩)) ⟨n, Or.inl rfl⟩

/-- The number of rounds, if one stops with the first success, or after round `n`. -/
def until_ (ω : Fin n → α) : ℕ := min (before S ω + 1) n

/-- `1` if there is no success in the first `k` rounds, and `0` otherwise. -/
def none (k : ℕ) (ω : Fin n → α) : ℝ := if ∀ j : Fin n, (j : ℕ) < k → ¬ S (ω j) then 1 else 0

omit [Fintype α] [Nonempty α] in
lemma before_le (ω : Fin n → α) : before S ω ≤ n := Nat.find_min' _ (Or.inl rfl)

omit [Fintype α] [Nonempty α] in
lemma lt_before (ω : Fin n → α) {k : ℕ} (hk : k < n) :
    k < before S ω ↔ ∀ j : Fin n, (j : ℕ) < k + 1 → ¬ S (ω j) := by
  rw [before, Nat.lt_find_iff]
  constructor
  · exact fun h j hj s => h j (by omega) (Or.inr ⟨j.2, s⟩)
  · rintro h m hm (e | ⟨hm', s⟩)
    · omega
    · exact h ⟨m, hm'⟩ (by simp; omega) s

omit [Fintype α] [Nonempty α] in
lemma lt_until (ω : Fin n → α) {k : ℕ} (hk : k < n) :
    k < until_ S ω ↔ ∀ j : Fin n, (j : ℕ) < k → ¬ S (ω j) := by
  rcases k with _ | k
  · simp [until_]; omega
  · rw [← lt_before S ω (by omega), until_]; omega

/-- `q` is the chance that a round is no success. -/
def miss : ℝ := avg fun a : α => if S a then 0 else 1

/-- A success in round `k + 1` or later is apart from the first `k` rounds. -/
lemma none_apart (i : Fin n) (f : α → ℝ) :
    E (rounds α n) (fun ω => f (ω i) * none S i ω) = avg f * E (rounds α n) (none S i) := by
  refine apart i f _ fun ω ω' h => ?_
  refine if_congr (forall₂_congr fun j hj => ?_) rfl rfl
  rw [h j (by rintro rfl; omega)]

omit [Fintype α] [Nonempty α] in
lemma none_succ (i : Fin n) (ω : Fin n → α) :
    none S (i + 1) ω = (if S (ω i) then 0 else 1) * none S i ω := by
  have : (∀ j : Fin n, (j : ℕ) < i + 1 → ¬ S (ω j)) ↔
      ¬ S (ω i) ∧ ∀ j : Fin n, (j : ℕ) < i → ¬ S (ω j) := by
    constructor
    · exact fun h => ⟨h i (by omega), fun j hj => h j (by omega)⟩
    · rintro ⟨a, b⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact b j h
      · rwa [Fin.ext h]
  rw [none, if_congr this rfl rfl, none]
  by_cases a : S (ω i) <;> simp [a]

/-- There is no success in the first `k` rounds with the chance `q ^ k`. -/
lemma none_chance (k : ℕ) (hk : k ≤ n) : E (rounds α n) (none S k) = miss S ^ k := by
  induction k with
  | zero => 
    rw [show (none S 0 : (Fin n → α) → ℝ) = fun _ => 1 by funext ω; simp [none], const, pow_zero]
  | succ k ih =>
    have e : none S (k + 1) = fun ω : Fin n → α =>
        (if S (ω ⟨k, hk⟩) then 0 else 1) * none S k ω := funext fun ω => none_succ S ⟨k, hk⟩ ω
    rw [e, none_apart S ⟨k, hk⟩ fun a => if S a then 0 else 1]
    simp only
    rw [ih (by omega), pow_succ, mul_comm, miss]

lemma P_until (i : Fin n) : P (rounds α n) (fun ω => (i : ℕ) < until_ S ω) = miss S ^ (i : ℕ) := by
  rw [← none_chance S i i.2.le]
  simp only [P, lt_until S _ i.2]
  rfl

lemma P_before (i : Fin n) :
    P (rounds α n) (fun ω => (i : ℕ) < before S ω) = miss S ^ ((i : ℕ) + 1) := by
  rw [← none_chance S (i + 1) i.2]
  simp only [P, lt_before S _ i.2]
  rfl

/-- The mean number of rounds, by the tail sum. -/
lemma mean_until : E (rounds α n) (fun ω => (until_ S ω : ℝ)) = ∑ i ∈ range n, miss S ^ i := by
  rw [tail (n := n) _ (until_ S) fun ω => min_le_right _ _]
  simp_rw [P_until]
  exact Fin.sum_univ_eq_sum_range (fun i => miss S ^ i) n

omit [Fintype α] [Nonempty α] in
/-- Stopping with the first success is a stopping time, if the numbers show the successes. -/
lemma until_stopping (f : α → ℝ) (hf : ∀ a b, f a = f b → (S a ↔ S b)) :
    Stopping (fun (i : Fin n) (ω : Fin n → α) => f (ω i)) (until_ S) := by
  refine ⟨fun ω => min_le_right _ _, fun t ht ω ω' h => ?_⟩
  rcases ht.lt_or_eq with ht | rfl
  · rw [← not_iff_not, not_le, not_le, lt_until S ω ht, lt_until S ω' ht]
    exact forall₂_congr fun j hj => not_congr (hf _ _ (h j hj))
  · simp [until_]

end Rounds

/-! ## Children until the first girl, at most ten -/

/-- The sequences of ten children which might be born; `true` is a girl. -/
abbrev children : Law (Fin 10 → Bool) := rounds Bool 10

/-- The number of children of the couple. -/
def size (ω : Fin 10 → Bool) : ℕ := until_ (· = true) ω

/-- The number of boys. -/
def boys (ω : Fin 10 → Bool) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin 10 => (i : ℕ) < size ω), if ω i then 0 else 1

/-- The number of girls. -/
def girls (ω : Fin 10 → Bool) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin 10 => (i : ℕ) < size ω), if ω i then 1 else 0

lemma miss_half : miss (fun b : Bool => b = true) = 1 / 2 := by simp [miss, avg]

lemma mean_size : E children (fun ω => (size ω : ℝ)) = 2 * (1 - 1 / 2 ^ 10) := by
  rw [show (fun ω => (size ω : ℝ)) = fun ω => (until_ (· = true) ω : ℝ) from rfl, mean_until,
    miss_half]
  norm_num [sum_range_succ]

/-- The theorem on stopped sums, with one point for a boy or one point for a girl. -/
lemma points (f : Bool → ℝ) (h1 : avg f = 1 / 2) (h2 : f true ≠ f false) :
    E children (fun ω => ∑ i ∈ univ.filter (fun i : Fin 10 => (i : ℕ) < size ω), f (ω i)) =
      1 / 2 * E children (fun ω => (size ω : ℝ)) := by
  refine stopped_sum children (1 / 2) (fun i => ?_) (fun i _ => rounds_indep f i)
    (until_stopping (· = true) f ?_)
  · rw [mean_round i f, h1]
  · intro a b h
    cases a <;> cases b <;> simp_all

lemma mean_boys : E children boys = 1 / 2 * E children (fun ω => (size ω : ℝ)) :=
  points (fun b => if b then 0 else 1) (by simp [avg]) (by simp)

lemma mean_girls : E children girls = 1 / 2 * E children (fun ω => (size ω : ℝ)) :=
  points (fun b => if b then 1 else 0) (by simp [avg]) (by simp)

/-- The family in which child `i + 1` is the first girl. -/
def firstAt (i : Fin 10) (ω : Fin 10 → Bool) : Prop :=
  ω i = true ∧ ∀ j : Fin 10, (j : ℕ) < i → ω j = false

lemma count (k : ℕ) (hk : k ≤ 10) : #(univ.filter fun i : Fin 10 => (i : ℕ) < k) = k := by
  revert k; decide

lemma girls_add_boys (ω : Fin 10 → Bool) : girls ω + boys ω = size ω := by
  have (j : Fin 10) : ((if ω j then 1 else 0) + if ω j then 0 else 1 : ℝ) = 1 := by
    cases ω j <;> simp
  rw [girls, boys, ← sum_add_distrib]
  simp only [this, sum_const, nsmul_eq_mul, mul_one]
  rw [count (size ω) (min_le_right _ _)]

lemma firstAt_value (i : Fin 10) (ω : Fin 10 → Bool) (h : firstAt i ω) :
    size ω = i + 1 ∧ girls ω = 1 ∧ boys ω = i := by
  have hs : size ω = i + 1 := by
    have a : (i : ℕ) < size ω := (lt_until _ ω i.2).mpr fun j hj => by simp [h.2 j hj]
    have b : ¬ (i : ℕ) + 1 < size ω := fun lt => by
      have le : size ω ≤ 10 := min_le_right _ _
      exact (lt_until _ ω (by omega)).mp lt i (by omega) h.1
    omega
  have g : girls ω = 1 := by
    rw [girls, hs, sum_eq_single i]
    · simp [h.1]
    · intro j hj e
      have : (j : ℕ) < i + 1 := (mem_filter.mp hj).2
      simp [h.2 j (lt_of_le_of_ne (by omega) fun e' => e (Fin.ext e'))]
    · simp
  refine ⟨hs, g, ?_⟩
  have sum := girls_add_boys ω
  rw [g, hs] at sum
  push_cast at sum
  linarith

/-- Ten boys. -/
lemma no_girl (ω : Fin 10 → Bool) (h : ∀ i, ω i = false) :
    size ω = 10 ∧ girls ω = 0 ∧ boys ω = 10 := by
  have hs : size ω = 10 := by
    have a : 9 < size ω := (lt_until _ ω (by norm_num)).mpr fun j _ => by simp [h j]
    have b : size ω ≤ 10 := min_le_right _ _
    omega
  have g : girls ω = 0 := by simp [girls, h]
  refine ⟨hs, g, ?_⟩
  have sum := girls_add_boys ω
  rw [g, hs] at sum
  push_cast at sum
  linarith

lemma cases_first (ω : Fin 10 → Bool) : (∀ i, ω i = false) ∨ ∃ i, firstAt i ω := by
  by_cases h : ∃ k, ∃ hk : k < 10, ω ⟨k, hk⟩ = true
  · obtain ⟨hk, a⟩ := Nat.find_spec h
    refine Or.inr ⟨⟨Nat.find h, hk⟩, a, fun j hj => ?_⟩
    have := Nat.find_min h hj
    simpa [j.2] using this
  · push Not at h
    exact Or.inl fun i => by simpa using h i i.2

/-- `1` if child `i + 1` is the first girl, and `0` otherwise. -/
def first (i : Fin 10) (ω : Fin 10 → Bool) : ℝ := if firstAt i ω then 1 else 0

lemma mean_first (i : Fin 10) : E children (first i) = 1 / 2 ^ ((i : ℕ) + 1) := by
  have : first i = fun ω => (if ω i then 1 else 0) * none (· = true) i ω := by
    funext ω
    by_cases a : ω i = true <;> simp [first, firstAt, none, a]
  rw [this, none_apart _ i fun b : Bool => if b then 1 else 0, none_chance _ _ i.2.le, miss_half]
  simp [avg, pow_succ, mul_comm]

lemma mean_none : E children (none (· = true) 10) = 1 / 2 ^ 10 := by
  rw [none_chance _ 10 le_rfl, miss_half]; norm_num

/-- Something that has the value `a i` if child `i + 1` is the first girl, and `b` for ten boys. -/
lemma mean_cases (Y : (Fin 10 → Bool) → ℝ) (a : Fin 10 → ℝ) (b : ℝ)
    (ha : ∀ i ω, firstAt i ω → Y ω = a i) (hb : ∀ ω, (∀ i, ω i = false) → Y ω = b) :
    E children Y = ∑ i, a i / 2 ^ ((i : ℕ) + 1) + b / 2 ^ 10 := by
  have : Y = fun ω => 1 * (∑ i, a i * first i ω) + b * none (· = true) 10 ω := by
    funext ω
    rcases cases_first ω with h | ⟨i, h⟩
    · simp [hb ω h, first, firstAt, none, h]
    · have no : none (· = true) 10 ω = 0 := ite_eq_right fun a => a i i.2 h.1
      rw [ha i ω h, no, sum_eq_single i]
      · simp [first, h]
      · intro j _ e
        have : ¬ firstAt j ω := fun h' => by
          rcases lt_trichotomy (j : ℕ) i with l | l | l
          · simpa [h'.1] using h.2 j l
          · exact e (Fin.ext l)
          · simpa [h.1] using h'.2 i l
        simp [first, this]
      · simp
  rw [this, linear, sums, mean_none]
  have (i : Fin 10) : E children (fun ω => a i * first i ω) = a i / 2 ^ ((i : ℕ) + 1) := by
    have := linear children (a i) 0 (first i) (first i)
    simp only [zero_mul, add_zero] at this
    rw [this, mean_first]; ring
  simp only [this]
  ring

/-- The part of the children of a couple who are boys. -/
def share (ω : Fin 10 → Bool) : ℝ := boys ω / size ω

/-- `prob.independence.eg-first-girl`. The numbers of boys and girls are equal on average, by the
theorem on stopped sums; the direct count of the girls and of all children; the values and the
average of the share of boys; and the average of the share in which each family counts as often as
it has children. -/
theorem first_girl :
    E children boys = 1 / 2 * E children (fun ω => (size ω : ℝ)) ∧
    E children girls = 1 / 2 * E children (fun ω => (size ω : ℝ)) ∧
    P children (fun ω => ∃ i, ω i = true) = 1 - 1 / 2 ^ 10 ∧
    E children girls = 1 - 1 / 2 ^ 10 ∧
    E children (fun ω => (size ω : ℝ)) = ∑ k ∈ range 10, (1 / 2) ^ k ∧
    E children (fun ω => (size ω : ℝ)) = 2 * (1 - 1 / 2 ^ 10) ∧
    (∀ (j : ℕ) (hj : j < 10) ω, firstAt ⟨j, hj⟩ ω → share ω = ((j + 1 : ℕ) - 1) / (j + 1 : ℕ)) ∧
    (∀ ω, (∀ i, ω i = false) → share ω = 1) ∧
    E children share = ∑ j ∈ Icc (1 : ℕ) 10, ((j : ℝ) - 1) / j / 2 ^ j + 1 / 2 ^ 10 ∧
    E children share = 1 - ∑ j ∈ Icc (1 : ℕ) 10, 1 / ((j : ℝ) * 2 ^ j) ∧
    |E children share - 0.307| < 0.0005 ∧
    E children (fun ω => size ω * share ω) / E children (fun ω => (size ω : ℝ)) = 1 / 2 := by
  have value (i : Fin 10) (ω : Fin 10 → Bool) (h : firstAt i ω) :
      share ω = (i : ℝ) / ((i : ℝ) + 1) := by
    obtain ⟨a, -, c⟩ := firstAt_value i ω h
    rw [share, a, c]; push_cast; rfl
  have ten (ω : Fin 10 → Bool) (h : ∀ i, ω i = false) : share ω = 1 := by
    obtain ⟨a, -, c⟩ := no_girl ω h
    rw [share, a, c]; norm_num
  have girl := mean_cases girls (fun _ => 1) 0 (fun i ω h => (firstAt_value i ω h).2.1)
    fun ω h => (no_girl ω h).2.1
  have some := mean_cases (fun ω => if ∃ i, ω i = true then 1 else 0) (fun _ => 1) 0
    (fun i ω h => ite_eq_left ⟨i, h.1⟩) (fun ω h => by simp [h])
  have mean := mean_cases share _ 1 value ten
  refine ⟨mean_boys, mean_girls, ?_, ?_, ?_, mean_size, ?_, ten, ?_, ?_, ?_, ?_⟩
  · rw [indicator, some]; norm_num [Fin.sum_univ_succ]
  · rw [girl]; norm_num [Fin.sum_univ_succ]
  · rw [mean_size]; norm_num [sum_range_succ]
  · intro j hj ω h
    rw [value _ ω h]; push_cast; simp
  · rw [mean]; norm_num [Fin.sum_univ_succ, sum_Icc_succ_top]
  · rw [mean]; norm_num [Fin.sum_univ_succ, sum_Icc_succ_top]
  · rw [mean]; norm_num [Fin.sum_univ_succ, abs_lt]
  · have : (fun ω => size ω * share ω) = boys := by
      funext ω
      have : (size ω : ℝ) ≠ 0 := by
        rcases cases_first ω with h | ⟨i, h⟩
        · rw [(no_girl ω h).1]; norm_num
        · rw [(firstAt_value i ω h).1]; positivity
      rw [share]; field_simp
    rw [this, mean_boys, mean_size]; norm_num

end Arche.Lessons.Next.N12Independence.FirstGirl
