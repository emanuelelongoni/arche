import Arche.Lessons.FiniteChance.Space

/-!
# The sum up to a stopping time

Rounds are numbered from `0`: the variable `X i` with `i : Fin n` belongs to round `i + 1`, so it is
played exactly if `i < τ`.
-/

set_option autoImplicit false

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N12Independence.StoppedSum
open Arche.Lessons.FiniteChance.Space

variable {Ω : Type} [Fintype Ω] (p : Law Ω)

/-- The probability of an event is the expectation of its indicator. -/
lemma indicator (A : Ω → Prop) [DecidablePred A] :
    P p A = E p (fun ω => if A ω then 1 else 0) := by
  unfold P; congr! 3

/-- Two random variables with any values are independent. -/
def Indep {S T : Type} (U : Ω → S) (V : Ω → T) : Prop := ∀ s t,
  P p (fun ω => U ω = s ∧ V ω = t) = P p (fun ω => U ω = s) * P p (fun ω => V ω = t)

/-- The variables of the rounds before round `i + 1`, taken together. -/
def past {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) : {j : Fin n // j < i} → ℝ :=
  fun j => X j ω

/-- `τ` is a stopping time: its values are at most `n`, and for each `t ≤ n` the event `τ ≤ t` is
determined by the variables of the first `t` rounds. -/
def Stopping {n : ℕ} (X : Fin n → Ω → ℝ) (τ : Ω → ℕ) : Prop :=
  (∀ ω, τ ω ≤ n) ∧ ∀ t ≤ n, ∀ ω ω', (∀ j : Fin n, j < t → X j ω = X j ω') →
    (τ ω ≤ t ↔ τ ω' ≤ t)

/-- The expectation of a function of one variable, collected by the values. -/
lemma collect {S : Type} (U : Ω → S) (f : S → ℝ) :
    E p (fun ω => f (U ω)) = ∑ s ∈ univ.image U, f s * P p (fun ω => U ω = s) := by
  have (ω : Ω) : f (U ω) = ∑ s ∈ univ.image U, f s * if U ω = s then 1 else 0 := by
    simp
  simp_rw [this, sums]
  refine sum_congr rfl fun s _ => ?_
  simp [P, E, mul_sum]

/-- The product rule for the expectation (`prob.independence.product`). -/
lemma product {S T : Type} {U : Ω → S} {V : Ω → T} (h : Indep p U V) (f : S → ℝ) (g : T → ℝ) :
    E p (fun ω => f (U ω) * g (V ω)) = E p (fun ω => f (U ω)) * E p (fun ω => g (V ω)) := by
  have (ω : Ω) : f (U ω) * g (V ω) = ∑ s ∈ univ.image U, ∑ t ∈ univ.image V,
      f s * g t * if U ω = s ∧ V ω = t then 1 else 0 := by
    simp [ite_and]
  simp_rw [this, sums]
  rw [collect p U f, collect p V g, sum_mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [mul_mul_mul_comm, ← h s t]
  simp [P, E, mul_sum, mul_assoc]

/-- The tail sum for a variable with values at most `n` (`prob.chance.tail-sum`). -/
lemma tail {n : ℕ} (τ : Ω → ℕ) (hτ : ∀ ω, τ ω ≤ n) :
    E p (fun ω => (τ ω : ℝ)) = ∑ i : Fin n, P p (fun ω => (i : ℕ) < τ ω) := by
  have (ω : Ω) : (τ ω : ℝ) = ∑ i : Fin n, if (i : ℕ) < τ ω then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < τ ω then (1 : ℝ) else 0), ← sum_filter,
      show (range n).filter (fun i => i < τ ω) = range (τ ω) by
        ext i; have := hτ ω; simp only [mem_filter, mem_range]; omega]
    simp
  simp_rw [this, sums, indicator]

variable {n : ℕ} {X : Fin n → Ω → ℝ} {τ : Ω → ℕ}

/-- That round `i + 1` is played is a function of the variables of the earlier rounds. For `i = 0`
there are none, and the function is constant. -/
lemma known (hs : Stopping X τ) (i : Fin n) : ∃ g : ({j : Fin n // j < i} → ℝ) → ℝ,
    ∀ ω, (if (i : ℕ) < τ ω then 1 else 0) = g (past X i ω) := by
  refine ⟨fun v => if ∃ ω, past X i ω = v ∧ (i : ℕ) < τ ω then 1 else 0, fun ω => ?_⟩
  refine if_congr ⟨fun h => ⟨ω, rfl, h⟩, ?_⟩ rfl rfl
  rintro ⟨ω', e, h⟩
  have := hs.2 i i.2.le ω' ω fun j hj => congrFun e ⟨j, hj⟩
  omega

/-- Step 1. One round. -/
lemma one_round {μ : ℝ} (hμ : ∀ i, E p (X i) = μ)
    (ind : ∀ i : Fin n, 0 < (i : ℕ) → Indep p (X i) (past X i)) (hs : Stopping X τ) (i : Fin n) :
    E p (fun ω => X i ω * if (i : ℕ) < τ ω then 1 else 0) =
      μ * P p (fun ω => (i : ℕ) < τ ω) := by
  obtain ⟨g, hg⟩ := known hs i
  have independent : Indep p (X i) (past X i) := by
    rcases Nat.eq_zero_or_pos i with h | h
    · -- there is no earlier round, and the past is constant
      have : IsEmpty {j : Fin n // j < i} := ⟨fun j => by have := j.2; omega⟩
      intro s v
      have one : P p (fun ω => past X i ω = v) = 1 := by
        simp only [P, Subsingleton.elim _ v, ite_true]
        exact const p 1
      rw [one, mul_one]
      simp only [Subsingleton.elim _ v, and_true]
    · exact ind i h
  have := product p independent (fun x => x) g
  simp only [← hg, hμ] at this
  rwa [indicator]

/-- `prob.independence.stopped-sum.proof`. The variables have the same expectation, each is
independent of the earlier ones together, and `τ` is a stopping time. -/
theorem stopped_sum (μ : ℝ) (hμ : ∀ i, E p (X i) = μ)
    (ind : ∀ i : Fin n, 0 < (i : ℕ) → Indep p (X i) (past X i)) (hs : Stopping X τ) :
    E p (fun ω => ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < τ ω), X i ω) = μ * E p (fun ω => (τ ω : ℝ)) := by
  -- Step 2: all rounds
  have (ω : Ω) : ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < τ ω), X i ω =
      ∑ i, X i ω * if (i : ℕ) < τ ω then 1 else 0 := by simp [sum_filter]
  simp_rw [this, sums, one_round p hμ ind hs]
  rw [← mul_sum, tail p τ hs.1]

end Arche.Lessons.Next.N12Independence.StoppedSum
