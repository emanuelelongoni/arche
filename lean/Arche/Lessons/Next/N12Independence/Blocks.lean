import Mathlib.Tactic
import Arche.Lessons.Next.N12Independence.Shared

/-!
# Independence one step at a time

Random variables with values in any sets, on a countable probability space (`Shared`:
weights in `[0, ∞]` with the sum one).
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Independence.Blocks
open Finset Arche.Lessons.Next.N12Independence.Shared
open scoped ENNReal

variable {Ω : Type} (p : Space Ω)

variable {n : ℕ} {S : Fin n → Type} (X : ∀ i, Ω → S i)

/-- Step 1. Every shorter list of independent variables is independent. The variables outside the
shorter list are left out one after the other. -/
theorem shorter (h : IndepAll p X) (s : Finset (Fin n)) (x : ∀ i, S i) :
    P p {ω | ∀ i ∈ s, X i ω = x i} = ∏ i ∈ s, P p {ω | X i ω = x i} := by
  classical
  -- `t` is the set of the variables that are left out
  suffices k : ∀ (t : Finset (Fin n)) (x : ∀ i, S i),
      P p {ω | ∀ i ∈ tᶜ, X i ω = x i} = ∏ i ∈ tᶜ, P p {ω | X i ω = x i} by
    simpa using k sᶜ x
  intro t
  induction t using Finset.induction_on with
  | empty => intro x; simpa using h x
  | insert a t ha ih =>
    intro x
    have split : tᶜ = insert a (insert a t)ᶜ := by
      ext i; by_cases e : i = a <;> simp [e, ha]
    have out : a ∉ (insert a t)ᶜ := by simp
    have other (s : S a) : ∀ i ∈ (insert a t)ᶜ, Function.update x a s i = x i := fun i hi =>
      Function.update_of_ne (by rintro rfl; exact out hi) _ _
    -- the equation with the variable `a`, for each of its values `s`
    have eq (s : S a) : P p {ω | X a ω = s ∧ ω ∈ {ω | ∀ i ∈ (insert a t)ᶜ, X i ω = x i}} =
        P p {ω | X a ω = s} * ∏ i ∈ (insert a t)ᶜ, P p {ω | X i ω = x i} := by
      have k := ih (Function.update x a s)
      rw [split, prod_insert out, Function.update_self,
        prod_congr rfl fun i hi => by rw [other s i hi]] at k
      rw [← k]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, forall_mem_insert, Function.update_self]
      exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [other s i hi]
    rw [← P_pieces p (X a), tsum_congr eq, ENNReal.tsum_mul_right, P_values, one_mul]

/-- The list `(X_1, …, X_k)` as one variable. -/
def first (k : ℕ) (ω : Ω) : ∀ i : {i : Fin n // i.1 < k}, S i := fun i => X i ω

/-- The list `(X_{k+1}, …, X_n)` as one variable. -/
def rest (k : ℕ) (ω : Ω) : ∀ i : {i : Fin n // ¬ i.1 < k}, S i := fun i => X i ω

/-- Two lists of values form one. -/
def join (k : ℕ) (u : ∀ i : {i : Fin n // i.1 < k}, S i) (v : ∀ i : {i : Fin n // ¬ i.1 < k}, S i)
    (i : Fin n) : S i := if h : i.1 < k then u ⟨i, h⟩ else v ⟨i, h⟩

lemma first_eq (k : ℕ) (u : ∀ i : {i : Fin n // i.1 < k}, S i)
    (v : ∀ i : {i : Fin n // ¬ i.1 < k}, S i) (ω : Ω) :
    first X k ω = u ↔ ∀ i ∈ ({i | i.1 < k} : Finset (Fin n)), X i ω = join k u v i := by
  simp only [mem_filter, mem_univ, true_and, funext_iff, Subtype.forall, first]
  exact forall₂_congr fun i h => by simp [join, h]

lemma rest_eq (k : ℕ) (u : ∀ i : {i : Fin n // i.1 < k}, S i)
    (v : ∀ i : {i : Fin n // ¬ i.1 < k}, S i) (ω : Ω) :
    rest X k ω = v ↔ ∀ i ∈ ({i | ¬ i.1 < k} : Finset (Fin n)), X i ω = join k u v i := by
  simp only [mem_filter, mem_univ, true_and, funext_iff, Subtype.forall, rest]
  exact forall₂_congr fun i h => by simp [join, h]

include p in
lemma outcome : Nonempty Ω := by
  by_contra k
  rw [not_nonempty_iff] at k
  simpa using p.total

/-- The first `k + 1` places are the first `k` places and the place `k`. -/
lemma places {k : ℕ} (hk : k < n) : ({i | i.1 < k + 1} : Finset (Fin n)) =
    insert ⟨k, hk⟩ ({i | i.1 < k} : Finset (Fin n)) := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

/-- Step 2, part (a). The variable `X_{k+1}` has the index `k`, because the indices start at `0`. -/
theorem part_a : IndepAll p X ↔
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k → Indep p (first X k) (X ⟨k, hk⟩) := by
  classical
  constructor
  · intro h k hk _ u y
    obtain ⟨ω₀⟩ := outcome p
    let x := Function.update (join k u (rest X k ω₀)) ⟨k, hk⟩ y
    have out : (⟨k, hk⟩ : Fin n) ∉ ({i | i.1 < k} : Finset (Fin n)) := by simp
    have hx : ∀ i ∈ ({i | i.1 < k} : Finset (Fin n)), x i = join k u (rest X k ω₀) i :=
      fun i hi => Function.update_of_ne (by rintro rfl; exact out hi) _ _
    have old (ω : Ω) : first X k ω = u ↔
        ∀ i ∈ ({i | i.1 < k} : Finset (Fin n)), X i ω = x i := by
      rw [first_eq X k u (rest X k ω₀)]
      exact forall₂_congr fun i hi => by rw [hx i hi]
    have new : x ⟨k, hk⟩ = y := Function.update_self ..
    have one := shorter p X h ({i | i.1 < k + 1} : Finset (Fin n)) x
    have two := shorter p X h ({i | i.1 < k} : Finset (Fin n)) x
    rw [places hk, prod_insert out, ← two, new, mul_comm] at one
    simp only [old]
    rw [← one]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, forall_mem_insert, new]
    exact and_comm
  · intro h x
    -- each variable gets its own factor
    have all : ∀ k ≤ n, P p {ω | ∀ i ∈ ({i | i.1 < k} : Finset (Fin n)), X i ω = x i} =
        ∏ i ∈ ({i | i.1 < k} : Finset (Fin n)), P p {ω | X i ω = x i} := by
      intro k
      induction k with
      | zero => intro _; simp [P_univ]
      | succ k ih =>
        intro hk
        have out : (⟨k, hk⟩ : Fin n) ∉ ({i | i.1 < k} : Finset (Fin n)) := by simp
        rw [places hk, prod_insert out]
        rcases Nat.eq_zero_or_pos k with rfl | pos
        · simp
        · have e := h k hk pos (fun i => x i.1) (x ⟨k, hk⟩)
          have old (ω : Ω) : (first X k ω = fun i : {i : Fin n // i.1 < k} => x i.1) ↔
              ∀ i ∈ ({i | i.1 < k} : Finset (Fin n)), X i ω = x i := by
            simp [funext_iff, first]
          simp only [old] at e
          rw [ih (by omega), mul_comm] at e
          rw [← e]
          congr 1
          ext ω
          simp only [Set.mem_ofPred_eq, forall_mem_insert]
          exact and_comm
    simpa using all n le_rfl

/-- The lists `U` and `V` are independent. -/
lemma two_lists (h : IndepAll p X) (k : ℕ) : Indep p (first X k) (rest X k) := by
  classical
  intro u v
  have a := shorter p X h ({i | i.1 < k} : Finset (Fin n)) (join k u v)
  have b := shorter p X h ({i | ¬ i.1 < k} : Finset (Fin n)) (join k u v)
  have c := h (join k u v)
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin n => i.1 < k), ← a, ← b] at c
  simp only [first_eq X k u v, rest_eq X k u v]
  rw [← c]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨s, t⟩ i
    by_cases hi : i.1 < k
    exacts [s i hi, t i hi]
  · exact fun s => ⟨fun i _ => s i, fun i _ => s i⟩

open Classical in
/-- The chance of `f(U) = a` is the sum of the chances of `U = u` over all `u` with `f(u) = a`. -/
lemma collect {S A : Type} (U : Ω → S) (f : S → A) (a : A) (B : Set Ω) :
    P p {ω | f (U ω) = a ∧ ω ∈ B} =
      ∑' u, if f u = a then P p {ω | U ω = u ∧ ω ∈ B} else 0 := by
  rw [← P_pieces p U]
  refine tsum_congr fun u => ?_
  split_ifs with h
  · congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨c, _, b⟩ => ⟨c, b⟩, fun ⟨c, b⟩ => ⟨c, c ▸ h, b⟩⟩
  · rw [← P_empty p]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨c, b, _⟩ => h (c ▸ b)

/-- Functions of two independent variables are independent. The equations are added over all `u`
with `f(u) = a` and all `v` with `g(v) = b`. -/
lemma functions {S T A B : Type} {U : Ω → S} {V : Ω → T} (h : Indep p U V)
    (f : S → A) (g : T → B) : Indep p (fun ω => f (U ω)) (fun ω => g (V ω)) := by
  classical
  intro a b
  have hu : P p {ω | f (U ω) = a} = ∑' u, if f u = a then P p {ω | U ω = u} else 0 := by
    simpa using collect p U f a Set.univ
  have hv : P p {ω | g (V ω) = b} = ∑' v, if g v = b then P p {ω | V ω = v} else 0 := by
    simpa using collect p V g b Set.univ
  have inner (u : S) : P p {ω | U ω = u ∧ g (V ω) = b} =
      P p {ω | U ω = u} * P p {ω | g (V ω) = b} := by
    have k := collect p V g b {ω | U ω = u}
    simp only [Set.mem_ofPred_eq] at k
    simp only [and_comm (a := U _ = u)]
    rw [k, hv, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    split_ifs
    · rw [← h u v]; simp only [and_comm]
    · simp
  have k := collect p U f a {ω | g (V ω) = b}
  simp only [Set.mem_ofPred_eq] at k
  rw [k, hu, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  split_ifs
  · exact inner u
  · simp

/-- Step 3, part (b). -/
theorem part_b (h : IndepAll p X) (k : ℕ) {A B : Type}
    (f : (∀ i : {i : Fin n // i.1 < k}, S i) → A) (g : (∀ i : {i : Fin n // ¬ i.1 < k}, S i) → B) :
    Indep p (fun ω => f (first X k ω)) (fun ω => g (rest X k ω)) :=
  functions p (two_lists p X h k) f g

/-- `prob.independence.blocks.proof`. Both parts, for variables with values in any sets. -/
theorem blocks {Ω : Type} (p : Space Ω) {n : ℕ} {S : Fin n → Type} (X : ∀ i, Ω → S i) :
    (IndepAll p X ↔
      ∀ (k : ℕ) (hk : k < n), 1 ≤ k → Indep p (first X k) (X ⟨k, hk⟩)) ∧
    (IndepAll p X → ∀ k : ℕ, 1 ≤ k → k < n → ∀ (A B : Type)
      (f : (∀ i : {i : Fin n // i.1 < k}, S i) → A)
      (g : (∀ i : {i : Fin n // ¬ i.1 < k}, S i) → B),
      Indep p (fun ω => f (first X k ω)) (fun ω => g (rest X k ω))) :=
  ⟨part_a p X, fun h k _ _ _ _ f g => part_b p X h k f g⟩

end Arche.Lessons.Next.N12Independence.Blocks
