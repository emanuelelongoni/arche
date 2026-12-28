import Mathlib
import Arche.Lessons.FiniteChance.Birthday
import Arche.Lessons.FiniteChance.Deviations
import Arche.Lessons.Next.N12Chance.Symmetry
import Arche.Lessons.Next.N12Chance.Laws

/-!
# Counting pairs with the same birthday

`k` birthdays that are independent and uniform among `n` days, on any finite probability space.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Independence.SharedBirthdays
open Finset Arche.Lessons.FiniteChance.Space
open Arche.Lessons.Next.N12Chance.Laws (law law_event)
open Arche.Lessons.Next.N12Chance.Symmetry (law_ext)
open scoped Classical

variable {Ω : Type} [Fintype Ω] (p : Law Ω)

/-- The variable that is `1` on the event `A` and `0` elsewhere. -/
def ind (A : Ω → Prop) (ω : Ω) : ℝ := if A ω then 1 else 0

/-- Finitely many events are independent if their indicator variables are. -/
def IndepEvents {m : ℕ} (A : Fin m → Ω → Prop) : Prop :=
  ∀ x : Fin m → ℝ, P p (fun ω => ∀ i, ind (A i) ω = x i) = ∏ i, P p (fun ω => ind (A i) ω = x i)

lemma cut {A B : Ω → Prop} : P p A = P p (fun ω => A ω ∧ B ω) + P p (fun ω => A ω ∧ ¬ B ω) := by
  simp only [Arche.Lessons.Next.N12Chance.Laws.prob, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases a : A ω <;> by_cases b : B ω <;> simp [a, b]

lemma all : P p (fun _ => True) = 1 := by simpa [P] using const p 1

omit [Fintype Ω] in
lemma ind_one (A : Ω → Prop) (ω : Ω) : ind A ω = 1 ↔ A ω := by simp [ind]
omit [Fintype Ω] in
lemma ind_zero (A : Ω → Prop) (ω : Ω) : ind A ω = 0 ↔ ¬ A ω := by simp [ind]

/-- For two events one equation is enough. -/
lemma two_events {A B : Ω → Prop} (h : P p (fun ω => A ω ∧ B ω) = P p A * P p B) :
    indep p (ind A) (ind B) := by
  have none (x : ℝ) (C : Ω → Prop) (h1 : x ≠ 1) (h0 : x ≠ 0) (ω : Ω) : ¬ ind C ω = x := by
    unfold ind; split
    exacts [h1.symm, h0.symm]
  have nA := cut p (A := fun _ => True) (B := A)
  have nB := cut p (A := fun _ => True) (B := B)
  have AB := cut p (A := A) (B := B)
  have BA := cut p (A := B) (B := A)
  have nAB := cut p (A := fun ω => ¬ A ω) (B := B)
  simp only [true_and, all] at nA nB
  have s1 : P p (fun ω => B ω ∧ A ω) = P p (fun ω => A ω ∧ B ω) := by simp only [and_comm]
  have s2 : P p (fun ω => B ω ∧ ¬ A ω) = P p (fun ω => ¬ A ω ∧ B ω) := by simp only [and_comm]
  have zero : P p (fun _ => False) = 0 := by simp [P, E]
  intro x y
  by_cases x1 : x = 1
  · subst x1
    by_cases y1 : y = 1
    · subst y1; simpa only [ind_one] using h
    by_cases y0 : y = 0
    · subst y0; simp only [ind_one, ind_zero]; linear_combination nB * P p A - AB - h
    · simp only [none y B y1 y0, and_false, zero, mul_zero]
  by_cases x0 : x = 0
  · subst x0
    by_cases y1 : y = 1
    · subst y1; simp only [ind_one, ind_zero]; linear_combination nA * P p B - BA - h - s1 - s2
    by_cases y0 : y = 0
    · subst y0; simp only [ind_zero]
      linear_combination BA + s1 + s2 - nAB + h - nA * P p B + P p (fun ω => ¬ A ω) * nB
    · simp only [none y B y1 y0, and_false, zero, mul_zero]
  · simp only [none x A x1 x0, false_and, zero, zero_mul]

/-- The chance of `A` is added over the values of `Y`. -/
lemma add_days {n : ℕ} (A : Ω → Prop) (Y : Ω → Fin n) :
    P p A = ∑ d, P p (fun ω => A ω ∧ Y ω = d) := by
  simp only [Arche.Lessons.Next.N12Chance.Laws.prob]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases a : A ω <;> simp [a]

/-- The birthdays `B_1, …, B_k` are independent and uniform among `n` days. -/
structure Birthdays {k n : ℕ} (B : Fin k → Ω → Fin n) : Prop where
  uniform : ∀ i d, P p (fun ω => B i ω = d) = 1 / n
  independent : ∀ b : Fin k → Fin n, P p (fun ω => ∀ i, B i ω = b i) =
    ∏ i, P p (fun ω => B i ω = b i)

variable {k n : ℕ} [NeZero n] {B : Fin k → Ω → Fin n}

/-- The list of birthdays is uniform among all lists. -/
lemma lists (h : Birthdays p B) : law p (fun ω i => B i ω) = uniform (Fin k → Fin n) := by
  refine law_ext fun b => ?_
  change P p (fun ω => (fun i => B i ω) = b) = ((Fintype.card (Fin k → Fin n) : ℕ) : ℝ)⁻¹
  simp only [funext_iff]
  rw [h.independent]
  simp [h.uniform]

lemma from_lists (h : Birthdays p B) (T : (Fin k → Fin n) → Prop) :
    P p (fun ω => T fun i => B i ω) = P (uniform (Fin k → Fin n)) T := by
  have e := law_event p (fun ω i => B i ω) {f | T f}
  rw [lists p h] at e
  exact e.symm

/-- The persons in `s` have prescribed birthdays with the probability `1 / n ^ |s|`. -/
lemma prescribed (h : Birthdays p B) (s : Finset (Fin k)) (b : Fin k → Fin n) :
    P p (fun ω => ∀ i ∈ s, B i ω = b i) = (1 / (n : ℝ)) ^ #s := by
  rw [from_lists p h fun f => ∀ i ∈ s, f i = b i]
  simpa using FiniteChance.Birthday.prescribed s b

omit [NeZero n] in
/-- The event `C_ij` that `i` and `j` have the same birthday. -/
def C (B : Fin k → Ω → Fin n) (i j : Fin k) (ω : Ω) : Prop := B i ω = B j ω

lemma nz : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n

/-- Step 1. For each of the `n` days both persons have it with the probability `1 / n ^ 2`. -/
lemma pair (h : Birthdays p B) {i j : Fin k} (ij : i ≠ j) : P p (C B i j) = 1 / n := by
  have day (d : Fin n) : P p (fun ω => C B i j ω ∧ B j ω = d) = (1 / (n : ℝ)) ^ 2 := by
    rw [← card_pair ij, ← prescribed p h {i, j} fun _ => d]
    congr 1; ext ω
    simp only [C, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun ⟨a, b⟩ => ⟨a.trans b, b⟩, fun ⟨a, b⟩ => ⟨a.trans b.symm, b⟩⟩
  rw [add_days p _ (B j), sum_congr rfl fun d _ => day d]
  have := nz (n := n)
  simp; field_simp

/-- Three persons have the same birthday with the probability `n / n ^ 3`. -/
lemma three (h : Birthdays p B) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    P p (fun ω => B i ω = B l ω ∧ B j ω = B l ω) = 1 / (n : ℝ) ^ 2 := by
  have card : #({i, j, l} : Finset (Fin k)) = 3 := card_eq_three.mpr ⟨i, j, l, ij, il, jl, rfl⟩
  have day (d : Fin n) : P p (fun ω => (B i ω = B l ω ∧ B j ω = B l ω) ∧ B l ω = d) =
      (1 / (n : ℝ)) ^ 3 := by
    rw [← card, ← prescribed p h {i, j, l} fun _ => d]
    congr 1; ext ω
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a.trans c, b.trans c, c⟩,
      fun ⟨a, b, c⟩ => ⟨⟨a.trans c.symm, b.trans c.symm⟩, c⟩⟩
  rw [add_days p _ (B l), sum_congr rfl fun d _ => day d]
  have := nz (n := n)
  simp; field_simp

/-- Two pairs without a common person: the equations are added over the two days. -/
lemma apart (h : Birthdays p B) {i j l m : Fin k} (ij : i ≠ j) (lm : l ≠ m)
    (il : i ≠ l) (im : i ≠ m) (jl : j ≠ l) (jm : j ≠ m) :
    P p (fun ω => C B i j ω ∧ C B l m ω) = 1 / (n : ℝ) ^ 2 := by
  have card : #({i, j, l, m} : Finset (Fin k)) = 4 := by
    simp [ij, il, im, jl, jm, lm]
  have day (d e : Fin n) : P p (fun ω => ((C B i j ω ∧ C B l m ω) ∧ B j ω = d) ∧ B m ω = e) =
      (1 / (n : ℝ)) ^ 4 := by
    rw [← card, ← prescribed p h {i, j, l, m} fun a => if a = i ∨ a = j then d else e]
    congr 1; ext ω
    simp only [C, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_or, or_true,
      il.symm, im.symm, jl.symm, jm.symm, or_self, ite_true, ite_false]
    exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, f⟩ => ⟨a.trans c, c, b.trans f, f⟩,
      fun ⟨a, b, c, f⟩ => ⟨⟨⟨a.trans b.symm, c.trans f.symm⟩, b⟩, f⟩⟩
  rw [add_days p _ (B j), sum_congr rfl fun d _ => add_days p _ (B m)]
  simp_rw [day]
  have := nz (n := n)
  simp; field_simp

/-- The pairs of persons `i < j`. -/
abbrev Pairs (k : ℕ) := {q : Fin k × Fin k // q.1 < q.2}

/-- Step 1. The chance of two different coincidences together. -/
lemma both (h : Birthdays p B) {q r : Pairs k} (ne : q ≠ r) :
    P p (fun ω => C B q.1.1 q.1.2 ω ∧ C B r.1.1 r.1.2 ω) = 1 / (n : ℝ) ^ 2 := by
  obtain ⟨⟨i, j⟩, ij⟩ := q
  obtain ⟨⟨l, m⟩, lm⟩ := r
  simp only at ij lm ⊢
  have via {a b c : Fin k} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (e : ∀ ω, (C B i j ω ∧ C B l m ω) ↔ (B a ω = B c ω ∧ B b ω = B c ω)) :
      P p (fun ω => C B i j ω ∧ C B l m ω) = 1 / (n : ℝ) ^ 2 := by
    simp only [e]; exact three p h ab ac bc
  by_cases il : i = l
  · subst il
    have jm : j ≠ m := fun e => ne (by subst e; rfl)
    exact via jm ij.ne' lm.ne' fun ω => and_congr eq_comm eq_comm
  by_cases jm : j = m
  · subst jm
    exact via il ij.ne lm.ne fun ω => Iff.rfl
  by_cases im : i = m
  · subst im
    exact via (lm.trans ij).ne' ij.ne' lm.ne fun ω => and_congr eq_comm Iff.rfl
  by_cases jl : j = l
  · subst jl
    exact via (ij.trans lm).ne ij.ne lm.ne' fun ω => and_congr Iff.rfl eq_comm
  exact apart p h ij.ne lm.ne il im jl jm

/-- Part (a). -/
theorem part_a (h : Birthdays p B) :
    (∀ i j : Fin k, i < j → P p (C B i j) = 1 / n) ∧
    ∀ q r : Pairs k, q ≠ r → indep p (ind (C B q.1.1 q.1.2)) (ind (C B r.1.1 r.1.2)) := by
  refine ⟨fun i j ij => pair p h ij.ne, fun q r ne => two_events p ?_⟩
  rw [both p h ne, pair p h q.2.ne, pair p h r.2.ne]
  ring

/-- Step 2, part (b), for any three different persons. -/
theorem part_b (h : Birthdays p B) (hn : 2 ≤ n) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l)
    (jl : j ≠ l) :
    P p (fun ω => C B i j ω ∧ C B i l ω ∧ C B j l ω) = 1 / (n : ℝ) ^ 2 ∧
    P p (C B i j) * P p (C B i l) * P p (C B j l) = 1 / (n : ℝ) ^ 3 ∧
    ¬ IndepEvents p ![C B i j, C B i l, C B j l] := by
  have a : P p (fun ω => C B i j ω ∧ C B i l ω ∧ C B j l ω) = 1 / (n : ℝ) ^ 2 := by
    rw [← three p h ij il jl]
    congr 1; ext ω
    exact ⟨fun h => h.2, fun h => ⟨h.1.trans h.2.symm, h⟩⟩
  have b : P p (C B i j) * P p (C B i l) * P p (C B j l) = 1 / (n : ℝ) ^ 3 := by
    rw [pair p h ij, pair p h il, pair p h jl]; ring
  refine ⟨a, b, fun k => ?_⟩
  have e := k fun _ => 1
  simp only [ind_one, Fin.forall_fin_succ, Fin.prod_univ_three] at e
  simp at e
  have e' : 1 / (n : ℝ) ^ 2 = 1 / (n : ℝ) ^ 3 := by rw [← a, ← b]; exact e
  have := nz (n := n)
  have two : (2 : ℝ) ≤ n := by exact_mod_cast hn
  field_simp at e'
  linarith

/-- The number of pairs with the same birthday. -/
def Z (B : Fin k → Ω → Fin n) (ω : Ω) : ℕ := #{q : Fin k × Fin k | q.1 < q.2 ∧ B q.1 ω = B q.2 ω}

omit [Fintype Ω] [NeZero n] in
lemma Z_sum (ω : Ω) : (Z B ω : ℝ) = ∑ q : Pairs k, ind (C B q.1.1 q.1.2) ω := by
  have k := sum_subtype_eq_sum_filter (s := univ) (p := fun q : Fin k × Fin k => q.1 < q.2)
    fun q => ind (C B q.1 q.2) ω
  rw [subtype_univ] at k
  rw [k, Z, ← filter_filter, card_filter]
  push_cast
  refine sum_congr rfl fun q _ => ?_
  by_cases h : B q.1 ω = B q.2 ω <;> simp [ind, C, h]

/-- There are `k (k - 1) / 2` pairs. -/
lemma count (k : ℕ) : (Fintype.card (Pairs k) : ℝ) = k * ((k : ℝ) - 1) / 2 := by
  rw [← FiniteChance.Birthday.triangle, Fintype.card_subtype, card_filter, Fintype.sum_prod_type_right]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range fun i => (i : ℝ)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_boole]
  have : ({i | i < j} : Finset (Fin k)) = Iio j := by ext; simp
  rw [this, Fin.card_Iio]

/-- Step 3, part (c): the means can be added, and the variances too. -/
theorem part_c (h : Birthdays p B) :
    E p (fun ω => Z B ω) = k * ((k : ℝ) - 1) / (2 * n) ∧
    variance p (fun ω => Z B ω) = k * ((k : ℝ) - 1) / (2 * n) * (1 - 1 / n) := by
  have mean (q : Pairs k) : E p (ind (C B q.1.1 q.1.2)) = 1 / n := pair p h q.2.ne
  have var (q : Pairs k) : variance p (ind (C B q.1.1 q.1.2)) = 1 / n - 1 / (n : ℝ) ^ 2 := by
    have sq (ω : Ω) : ind (C B q.1.1 q.1.2) ω ^ 2 = ind (C B q.1.1 q.1.2) ω := by
      unfold ind; split <;> norm_num
    rw [varIdentity]
    simp only [sq]
    rw [mean]; ring
  simp only [Z_sum]
  constructor
  · rw [sums p univ fun (q : Pairs k) => ind (C B q.1.1 q.1.2), sum_congr rfl fun q _ => mean q,
      sum_const, card_univ, nsmul_eq_mul, count]
    ring
  · rw [FiniteChance.Expectation.addVariance p (fun (q : Pairs k) => ind (C B q.1.1 q.1.2))
      fun q r ne => (part_a p h).2 q r ne, sum_congr rfl fun q _ => var q,
      sum_const, card_univ, nsmul_eq_mul, count]
    ring

omit [Fintype Ω] [NeZero n] in
lemma Z_pos (ω : Ω) : 1 ≤ Z B ω ↔ ¬ Function.Injective fun i => B i ω := by
  unfold Z
  rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ne_empty_iff_nonempty]
  constructor
  · rintro ⟨q, hq⟩ inj
    obtain ⟨lt, e⟩ := (mem_filter.mp hq).2
    exact lt.ne (inj e)
  · intro k
    simp only [Function.Injective, not_forall] at k
    obtain ⟨i, j, e, ne⟩ := k
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact ⟨(i, j), by simp [lt, e]⟩
    · exact ⟨(j, i), by simp [lt, e]⟩

/-- Step 4. A count can have the mean `253/365` and be `0` nearly always. -/
theorem nearly_always_zero (ε : ℝ) (hε : 0 < ε) : ∃ (q : Law Bool) (N : Bool → ℕ),
    E q (fun ω => N ω) = 253 / 365 ∧ P q (fun ω => 1 ≤ N ω) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have pos : (0 : ℝ) < m + 1 := by positivity
  have small : (253 / 365 : ℝ) / (m + 1) ≤ 1 / (m + 1) := by gcongr; norm_num
  have le : (1 : ℝ) / (m + 1) ≤ 1 := by
    rw [div_le_one pos]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine ⟨⟨fun b => if b then 253 / 365 / (m + 1) else 1 - 253 / 365 / (m + 1), ?_, ?_⟩,
    fun b => if b then m + 1 else 0, ?_, ?_⟩
  · intro b
    cases b
    · simpa using small.trans le
    · simp; positivity
  · simp
  · simp [E]; field_simp
  · simp only [P, E, Fintype.sum_bool]
    simpa using small.trans_lt hm

/-- The chance of at least one pair, from the chance that all birthdays are different. -/
lemma at_least_one (h : Birthdays p B) :
    P p (fun ω => 1 ≤ Z B ω) = 1 - FiniteChance.Birthday.distinct k n := by
  have inj := from_lists p h Function.Injective
  have c := cut p (A := fun _ => True) (B := fun ω => Function.Injective fun i => B i ω)
  simp only [true_and, all, ← Z_pos] at c
  rw [inj] at c
  unfold FiniteChance.Birthday.distinct
  linarith

omit [NeZero n] in
/-- The chance of at least one pair is at most the mean of their number. -/
lemma upper : P p (fun ω => 1 ≤ Z B ω) ≤ E p (fun ω => Z B ω) := by
  have k := FiniteChance.Deviations.markov p (fun ω => (Z B ω : ℝ))
    (fun ω => Nat.cast_nonneg _) one_pos
  rw [div_one] at k
  simpa only [Nat.one_le_cast] using k

attribute [local irreducible] FiniteChance.Birthday.distinct in
/-- Step 4, part (d). The mean bounds the chance of a pair from above. A mean of this size does not
give a lower bound for a count. For birthdays the chance is more than `1/2`. -/
theorem part_d {B : Fin 23 → Ω → Fin 365} (h : Birthdays p B) :
    E p (fun ω => Z B ω) = 253 / 365 ∧ P p (fun ω => 1 ≤ Z B ω) ≤ 253 / 365 ∧
    (¬ ∀ (Ω' : Type) [Fintype Ω'] (q : Law Ω') (N : Ω' → ℕ),
      E q (fun ω => N ω) = 253 / 365 → 1 / 2 ≤ P q fun ω => 1 ≤ N ω) ∧
    1 / 2 < P p (fun ω => 1 ≤ Z B ω) := by
  have mean : E p (fun ω => Z B ω) = 253 / 365 := by rw [(part_c p h).1]; norm_num
  refine ⟨mean, ?_, ?_, ?_⟩
  · exact (upper p).trans_eq mean
  · intro k
    obtain ⟨q, N, e, lt⟩ := nearly_always_zero (1 / 2) (by norm_num)
    exact absurd (k Bool q N e) (not_le.mpr lt)
  · rw [at_least_one p h]
    have more (x : ℝ) (hx : x < 1 / 2) : 1 / 2 < 1 - x := by linarith
    exact more _ (FiniteChance.Birthday.birthday 1 1).2.2.2

/-- `x.prob.independence.shared-birthdays.solution`. All four parts. -/
theorem shared_birthdays :
    (∀ (Ω : Type) [Fintype Ω] (p : Law Ω) (k n : ℕ) (hk : 3 ≤ k), 2 ≤ n →
      ∀ B : Fin k → Ω → Fin n, Birthdays p B →
      ((∀ i j : Fin k, i < j → P p (C B i j) = 1 / n) ∧
        ∀ q r : Pairs k, q ≠ r → indep p (ind (C B q.1.1 q.1.2)) (ind (C B r.1.1 r.1.2))) ∧
      (¬ IndepEvents p ![C B ⟨0, by omega⟩ ⟨1, by omega⟩, C B ⟨0, by omega⟩ ⟨2, by omega⟩,
        C B ⟨1, by omega⟩ ⟨2, by omega⟩]) ∧
      E p (fun ω => Z B ω) = k * ((k : ℝ) - 1) / (2 * n) ∧
      variance p (fun ω => Z B ω) = k * ((k : ℝ) - 1) / (2 * n) * (1 - 1 / n)) ∧
    (∀ (Ω : Type) [Fintype Ω] (p : Law Ω) (B : Fin 23 → Ω → Fin 365), Birthdays p B →
      E p (fun ω => Z B ω) = 253 / 365 ∧ P p (fun ω => 1 ≤ Z B ω) ≤ 253 / 365 ∧
      1 / 2 < P p (fun ω => 1 ≤ Z B ω)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ (q : Law Bool) (N : Bool → ℕ),
      E q (fun ω => N ω) = 253 / 365 ∧ P q (fun ω => 1 ≤ N ω) < ε := by
  refine ⟨fun Ω _ p k n hk hn B h => ?_, fun Ω _ p B h => ?_, nearly_always_zero⟩
  · have : NeZero n := ⟨by omega⟩
    exact ⟨part_a p h, (part_b p h hn (by simp) (by simp) (by simp)).2.2, part_c p h⟩
  · obtain ⟨a, b, _, d⟩ := part_d p h
    exact ⟨a, b, d⟩

end Arche.Lessons.Next.N12Independence.SharedBirthdays
