import Arche.Lessons.FiniteChance.Space

/-! Independent events on a finite probability space, and what they mean for equally likely outcomes. -/

noncomputable section
namespace Arche.Lessons.Next.N12Independence.FiniteShared
open Finset Arche.Lessons.FiniteChance.Space
open scoped Classical

variable {Ω : Type} [Fintype Ω]

/-- The variable that is `1` on `A` and `0` elsewhere. -/
def ind (A : Ω → Prop) (i : Ω) : ℝ := if A i then 1 else 0

/-- Two events are independent if the variables `1_A` and `1_B` are. -/
def IndepEvents (p : Law Ω) (A B : Ω → Prop) : Prop := indep p (ind A) (ind B)

lemma P_split (p : Law Ω) (A B : Ω → Prop) :
    P p (fun i => A i ∧ B i) + P p (fun i => A i ∧ ¬ B i) = P p A := by
  simp only [P, E, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : A i <;> by_cases b : B i <;> simp [a, b]

lemma P_all (p : Law Ω) : P p (fun _ => True) = 1 := by simp [P, E, p.total]

lemma P_none (p : Law Ω) : P p (fun _ => False) = 0 := by simp [P, E]

lemma P_compl (p : Law Ω) (A : Ω → Prop) : P p (fun i => ¬ A i) = 1 - P p A := by
  have h := P_split p (fun _ => True) A
  simp only [true_and, P_all] at h
  linarith

/-- Two events are independent if and only if `P(A ∩ B) = P(A) P(B)`. -/
theorem indepEvents_iff (p : Law Ω) (A B : Ω → Prop) :
    IndepEvents p A B ↔ P p (fun i => A i ∧ B i) = P p A * P p B := by
  have one (C : Ω → Prop) (i) : ind C i = 1 ↔ C i := by by_cases h : C i <;> simp [ind, h]
  have zero (C : Ω → Prop) (i) : ind C i = 0 ↔ ¬ C i := by by_cases h : C i <;> simp [ind, h]
  have none (C : Ω → Prop) (i) (s : ℝ) (h1 : s ≠ 1) (h0 : s ≠ 0) : ind C i = s ↔ False := by
    by_cases h : C i <;> simp [ind, h, h1.symm, h0.symm]
  constructor
  · intro h
    simpa only [one] using h 1 1
  · intro h s t
    have ab := P_split p A B
    have ba := P_split p B A
    have nn := P_split p (fun i => ¬ A i) B
    have ca := P_compl p A
    have cb := P_compl p B
    have flip : P p (fun i => B i ∧ A i) = P p (fun i => A i ∧ B i) := by simp only [and_comm]
    have flip' : P p (fun i => B i ∧ ¬ A i) = P p (fun i => ¬ A i ∧ B i) := by
      simp only [and_comm]
    by_cases s1 : s = 1
    · subst s1
      by_cases t1 : t = 1
      · subst t1; simpa only [one] using h
      by_cases t0 : t = 0
      · subst t0; simp only [one, zero]; rw [cb]; linear_combination ab - h
      · simp only [none B _ t t1 t0, and_false, P_none, mul_zero]
    by_cases s0 : s = 0
    · subst s0
      by_cases t1 : t = 1
      · subst t1; simp only [one, zero]; rw [ca]; linear_combination ba - h - flip - flip'
      by_cases t0 : t = 0
      · subst t0; simp only [zero]; rw [ca, cb]
        linear_combination nn + ca - ba + h + flip + flip'
      · simp only [none B _ t t1 t0, and_false, P_none, mul_zero]
    · simp only [none A _ s s1 s0, false_and, P_none, zero_mul]

/-- For equally likely outcomes a chance is a quotient of two numbers of outcomes. -/
theorem P_uniform [Nonempty Ω] (A : Ω → Prop) [DecidablePred A] :
    P (uniform Ω) A = (#{i | A i} : ℝ) / Fintype.card Ω := by
  rw [P, uniformE, card_filter]
  push_cast
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : A i <;> simp [h]

/-- For equally likely outcomes, independence is the equation `n |A ∩ B| = |A| |B|`. -/
theorem indep_uniform [Nonempty Ω] (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    IndepEvents (uniform Ω) A B ↔ Fintype.card Ω * #{i | A i ∧ B i} = #{i | A i} * #{i | B i} := by
  have n0 : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [indepEvents_iff, P_uniform, P_uniform, P_uniform, ← Nat.cast_inj (R := ℝ)]
  push_cast
  field_simp

end Arche.Lessons.Next.N12Independence.FiniteShared
