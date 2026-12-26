import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket2.Sufficient
noncomputable section

/-- The Fisher–Neyman factorization criterion for discrete likelihoods. -/
def Factors {Θ X Y : Type*} (P : Θ → X → ℝ) (T : X → Y) : Prop :=
  ∃ (g : Θ → Y → ℝ) (h : X → ℝ), (∀ θ t, 0 ≤ g θ t) ∧ (∀ x, 0 ≤ h x) ∧
    ∀ θ x, P θ x = g θ (T x) * h x

private lemma cross {Θ X Y : Type*} {P : Θ → X → ℝ} {T : X → Y}
    (h : Factors P T) (a b : Θ) (x y : X) (same : T x = T y) :
    P a x * P b y = P a y * P b x := by
  obtain ⟨g, k, _, _, e⟩ := h
  rw [e, e, e, e, same]
  ring

abbrev Bias := Set.Ioo (0 : ℝ) 1
abbrev Tosses := Fin 5 → Bool

def heads (x : Tosses) := ∑ i, if x i then 1 else (0 : ℕ)

def coin (θ : Bias) (x : Tosses) : ℝ :=
  θ.val ^ heads x * (1 - θ.val) ^ (5 - heads x)

def firstThree (x : Tosses) := (x 0, x 1, x 2)

abbrev Tickets := Fin 4 → ℕ
def least (x : Tickets) := min (min (x 0) (x 1)) (min (x 2) (x 3))
def largest (x : Tickets) := max (max (x 0) (x 1)) (max (x 2) (x 3))
def extremes (x : Tickets) := (least x, largest x)

open scoped Classical in
/-- Each ordered draw without replacement has probability 1/(10·9·8·7). -/
def box (A : ℕ) (x : Tickets) : ℝ :=
  if Function.Injective x ∧ (∀ i, A < x i ∧ x i ≤ A + 10) then 1/(10*9*8*7) else 0

private lemma inBox (A : ℕ) (x : Tickets) :
    (∀ i, A < x i ∧ x i ≤ A + 10) ↔ A < least x ∧ largest x ≤ A + 10 := by
  simp only [least, largest, lt_min_iff, max_le_iff, Fin.forall_fin_succ]
  tauto

theorem which_is_sufficient :
    Factors coin heads ∧ ¬ Factors box largest ∧ Factors box extremes ∧
      ¬ Factors coin firstThree := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun θ k => θ.val ^ k * (1 - θ.val) ^ (5 - k), fun _ => 1,
      fun θ k => mul_nonneg (pow_nonneg θ.property.1.le _)
        (pow_nonneg (sub_nonneg.mpr θ.property.2.le) _),
      fun _ => zero_le_one, fun θ x => by simp [coin]⟩
  · intro h
    let x : Tickets := ![21,22,23,30]
    let y : Tickets := ![22,23,24,30]
    have hx : Function.Injective x := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    have hy : Function.Injective y := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    have e := cross h 20 21 x y (by decide)
    simp only [box, hx, hy, true_and, inBox] at e
    norm_num [least, largest, x, y] at e
  · classical
    refine ⟨fun A t => if A < t.1 ∧ t.2 ≤ A + 10 then 1/(10*9*8*7) else 0,
      fun x => if Function.Injective x then 1 else 0, ?_, ?_, ?_⟩
    · intro A t; split <;> norm_num
    · intro x; split <;> norm_num
    · intro A x
      simp only [box, inBox, extremes]
      split_ifs <;> simp_all
  · intro h
    have e := cross h ⟨1/2, by norm_num⟩ ⟨1/3, by norm_num⟩
      ![true,true,true,true,true] ![true,true,true,false,false] rfl
    norm_num [coin, heads, Fin.sum_univ_succ] at e

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket2.Sufficient
