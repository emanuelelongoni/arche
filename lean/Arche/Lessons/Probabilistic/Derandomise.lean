import Arche.Lessons.Probabilistic.Shared

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.Derandomise
open Shared

variable {n : ℕ}

/-- The points of the cube that agree with `a` in the first `i` places. -/
def completions (a : Fin n → Bool) (i : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun x => ∀ j, j.val < i → x j = a j

/-- `M(a₁, …, aᵢ)`: the mean of `f` over all completions of the first `i` values. -/
def M (f : (Fin n → Bool) → ℝ) (a : Fin n → Bool) (i : ℕ) : ℝ :=
  (∑ x ∈ completions a i, f x) / (completions a i).card

/-- The mean of `f` over the cube. -/
def average (f : (Fin n → Bool) → ℝ) : ℝ := (∑ x, f x) / 2 ^ n

/-- The number of completions with prescribed values at `K` open places. -/
lemma countOpen (a b : Fin n → Bool) (i : ℕ) (K : Finset (Fin n)) (hK : ∀ j ∈ K, i ≤ j.val) :
    (((completions a i).filter fun x => ∀ j ∈ K, x j = b j).card : ℝ) =
      (completions a i).card * (1 / 2) ^ K.card := by
  let L : Finset (Fin n) := univ.filter fun j => j.val < i
  have disj : Disjoint L K := by
    rw [disjoint_left]; intro j hj hk
    have := hK j hk
    simp [L] at hj; omega
  have h1 : completions a i = univ.filter fun x => ∀ j ∈ L, x j = a j := by
    simp [completions, L]
  have h2 : ((completions a i).filter fun x => ∀ j ∈ K, x j = b j) =
      univ.filter fun x => ∀ j ∈ L ∪ K, x j = if j ∈ L then a j else b j := by
    ext x
    simp only [h1, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨p, q⟩ j hj
      by_cases h : j ∈ L
      · simp [h, p j h]
      · simp [h, q j (hj.resolve_left h)]
    · intro h
      exact ⟨fun j hj => by simpa [hj] using h j (Or.inl hj),
        fun j hj => by simpa [disjoint_right.mp disj hj] using h j (Or.inr hj)⟩
  rw [h2, h1, prescribed, prescribed, card_union_of_disjoint disj, pow_add, mul_assoc]

lemma completions_pos (a : Fin n → Bool) (i : ℕ) : (0 : ℝ) < (completions a i).card :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨a, by simp [completions]⟩)

lemma decide_next (a : Fin n → Bool) (i : Fin n) (b : Bool) :
    completions (Function.update a i b) (i + 1) =
      (completions a i).filter fun x => x i = b := by
  ext x
  simp only [completions, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, by simpa using h i (Nat.lt_succ_self _)⟩
    rw [h j (by omega), Function.update_of_ne (by rintro rfl; omega)]
  · rintro ⟨h, hi⟩ j hj
    by_cases e : j = i
    · subst e; simpa using hi
    · rw [Function.update_of_ne e]
      exact h j (by have := Fin.val_ne_of_ne e; omega)

/-- The mean before a decision is the mean of the two means after it. -/
lemma halves (f : (Fin n → Bool) → ℝ) (a : Fin n → Bool) (i : Fin n) :
    M f a i = 1 / 2 * (M f (Function.update a i false) (i + 1) +
      M f (Function.update a i true) (i + 1)) := by
  have c (b : Bool) : ((completions (Function.update a i b) (i + 1)).card : ℝ) =
      (completions a i).card * (1 / 2) := by
    rw [decide_next]
    simpa using countOpen a (fun _ => b) i {i} (by simp)
  have s : ∑ x ∈ completions a i, f x =
      ∑ x ∈ completions (Function.update a i false) (i + 1), f x +
      ∑ x ∈ completions (Function.update a i true) (i + 1), f x := by
    rw [decide_next, decide_next, ← sum_filter_not_add_sum_filter _ fun x : Fin n → Bool => x i = true]
    simp
  have p := completions_pos a i
  unfold M
  rw [c, c, s]
  field_simp

/-- Step 1. The choice is possible, the values chosen by the rule exist, and the final value is at
least the mean. -/
lemma step1 (f : (Fin n → Bool) → ℝ) :
    (∀ a (i : Fin n), ∃ b, M f a i ≤ M f (Function.update a i b) (i + 1)) ∧
    (∃ a, ∀ i : Fin n, M f a i ≤ M f a (i + 1)) ∧
    (∀ a, (∀ i : Fin n, M f a i ≤ M f a (i + 1)) → average f ≤ f a) := by
  have choice a (i : Fin n) : ∃ b, M f a i ≤ M f (Function.update a i b) (i + 1) := by
    by_contra h
    push Not at h
    have := halves f a i
    linarith [h false, h true]
  have local_ (a a' : Fin n → Bool) (i : ℕ) (h : ∀ j : Fin n, j.val < i → a j = a' j) :
      M f a i = M f a' i := by
    have : completions a i = completions a' i := by
      ext x
      simp only [completions, mem_filter, mem_univ, true_and]
      exact forall₂_congr fun j hj => by rw [h j hj]
    simp only [M, this]
  refine ⟨choice, ?_, fun a h => ?_⟩
  · have run (k : ℕ) (hk : k ≤ n) : ∃ a, ∀ i : Fin n, i.val < k → M f a i ≤ M f a (i + 1) := by
      induction k with
      | zero => exact ⟨fun _ => false, by simp⟩
      | succ k ih =>
        obtain ⟨a, ha⟩ := ih (by omega)
        obtain ⟨b, hb⟩ := choice a ⟨k, hk⟩
        refine ⟨Function.update a ⟨k, hk⟩ b, fun i hi => ?_⟩
        have same (m : ℕ) (hm : m ≤ k) : M f (Function.update a ⟨k, hk⟩ b) m = M f a m :=
          local_ _ _ _ fun j hj => Function.update_of_ne (by rintro rfl; simp at hj; omega) _ _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · rw [same _ h.le, same _ h]; exact ha i h
        · have : i = ⟨k, hk⟩ := Fin.ext h
          subst this
          rw [same _ le_rfl]; exact hb
    obtain ⟨a, ha⟩ := run n le_rfl
    exact ⟨a, fun i => ha i i.2⟩
  · have climb (k : ℕ) (hk : k ≤ n) : M f a 0 ≤ M f a k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (ih (by omega)).trans (h ⟨k, hk⟩)
    have start : M f a 0 = average f := by simp [M, average, completions]
    have finish : M f a n = f a := by
      have : completions a n = {a} := by
        ext x; simp [completions, funext_iff]
      simp [M, this]
    rw [← start, ← finish]
    exact climb n le_rfl

/-- A clause: a set of variables with the value that is asked of each of them. -/
structure Clause (n : ℕ) where
  vars : Finset (Fin n)
  value : Fin n → Bool

/-- At least one of the conditions of the clause holds. -/
def Clause.Sat (C : Clause n) (x : Fin n → Bool) : Prop := ∃ j ∈ C.vars, x j = C.value j

/-- The number of satisfied clauses. -/
def satisfied {m : ℕ} (C : Fin m → Clause n) (x : Fin n → Bool) : ℝ :=
  ((univ.filter fun c => (C c).Sat x).card : ℝ)

/-- What a clause contributes after `i` decisions: `1` if it is satisfied, and otherwise
`1 - 2⁻ʲ` with the number `j` of its open variables. -/
def contribution (C : Clause n) (a : Fin n → Bool) (i : ℕ) : ℝ :=
  if ∃ j ∈ C.vars, j.val < i ∧ a j = C.value j then 1
  else 1 - (1 / 2) ^ (C.vars.filter fun j => i ≤ j.val).card

lemma contribution_eq (C : Clause n) (a : Fin n → Bool) (i : ℕ) :
    M (fun x => if C.Sat x then 1 else 0) a i = contribution C a i := by
  have p := completions_pos a i
  unfold M contribution
  split_ifs with h
  · obtain ⟨j, hj, hi, e⟩ := h
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx =>
      ite_eq_left ⟨j, hj, by rw [← e]; exact (mem_filter.mp hx).2 j hi⟩]
    simp [p.ne']
  · push Not at h
    have bad : (completions a i).filter (fun x => ¬ C.Sat x) =
        (completions a i).filter fun x =>
          ∀ j ∈ C.vars.filter (fun j => i ≤ j.val), x j = !C.value j := by
      refine filter_congr fun x hx => ?_
      have hx := (mem_filter.mp hx).2
      simp only [Clause.Sat, not_exists, not_and, mem_filter, Bool.eq_not]
      refine ⟨fun q j hj => q j hj.1, fun q j hj => ?_⟩
      by_cases hi : j.val < i
      · rw [hx j hi]; exact h j hj hi
      · exact q j ⟨hj, not_lt.mp hi⟩
    have count := countOpen a (fun j => !C.value j) i (C.vars.filter fun j => i ≤ j.val)
      (by simp)
    rw [← bad] at count
    have all : (((completions a i).filter fun x => C.Sat x).card : ℝ) +
        ((completions a i).filter fun x => ¬ C.Sat x).card = (completions a i).card := by
      exact_mod_cast card_filter_add_card_filter_not (s := completions a i) fun x => C.Sat x
    rw [sum_boole, div_eq_iff p.ne']
    rw [count] at all
    linarith

lemma satisfied_mean {m : ℕ} (C : Fin m → Clause n) (a : Fin n → Bool) (i : ℕ) :
    M (satisfied C) a i = ∑ c, contribution (C c) a i := by
  simp_rw [← contribution_eq, M, ← sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun x _ => by simp [satisfied]

/-- comb.probabilistic.derandomise.proof. The method for a function on the cube, and for the
number of satisfied clauses with `k` variables each. -/
theorem derandomise (f : (Fin n → Bool) → ℝ) {m : ℕ} (k : ℕ) (C : Fin m → Clause n)
    (hC : ∀ c, (C c).vars.card = k) :
    ((∀ a (i : Fin n), ∃ b, M f a i ≤ M f (Function.update a i b) (i + 1)) ∧
      (∃ a, ∀ i : Fin n, M f a i ≤ M f a (i + 1)) ∧
      (∀ a, (∀ i : Fin n, M f a i ≤ M f a (i + 1)) → average f ≤ f a)) ∧
    (average (satisfied C) = (1 - (1 / 2) ^ k) * m ∧
      (∀ a, (∀ i : Fin n, M (satisfied C) a i ≤ M (satisfied C) a (i + 1)) →
        (1 - (1 / 2) ^ k) * m ≤ satisfied C a) ∧
      ∀ a i, M (satisfied C) a i = ∑ c, contribution (C c) a i) := by
  have av : average (satisfied C) = (1 - (1 / 2) ^ k) * m := by
    have start : M (satisfied C) (fun _ => false) 0 = average (satisfied C) := by
      simp [M, average, completions]
    rw [← start, satisfied_mean]
    simp [contribution, hC]
    ring
  exact ⟨step1 f, av, fun a h => av ▸ (step1 (satisfied C)).2.2 a h, satisfied_mean C⟩

end Arche.Lessons.Probabilistic.Derandomise
