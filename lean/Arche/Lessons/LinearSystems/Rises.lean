import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
Four landings joined by five stairs: for which rises `a, b, c, d, e` there are heights. The landings
`1, 2, 3, 4` of the text are the indices `0, 1, 2, 3`.
-/

open Matrix

namespace Arche.Lessons.LinearSystems.Rises

variable {K : Type*} [Field K]

/-- The heights `h` satisfy the first three equations. -/
def FirstThree (a b c : K) (h : Fin 4 → K) : Prop :=
  h 1 - h 0 = a ∧ h 2 - h 1 = b ∧ h 3 - h 2 = c

/-- The heights `h` satisfy all five equations. -/
def Solves (a b c d e : K) (h : Fin 4 → K) : Prop :=
  h 1 - h 0 = a ∧ h 2 - h 1 = b ∧ h 3 - h 2 = c ∧ h 0 - h 3 = d ∧ h 2 - h 0 = e

/-- The matrix of the system, one row for each of the stairs. -/
def stairs (K : Type*) [Field K] : Matrix (Fin 5) (Fin 4) K :=
  !![-1, 1, 0, 0; 0, -1, 1, 0; 0, 0, -1, 1; 1, 0, 0, -1; -1, 0, 1, 0]

/-- The five equations are the system with the matrix `stairs`. -/
lemma solves_iff (a b c d e : K) (h : Fin 4 → K) :
    Solves a b c d e h ↔ stairs K *ᵥ h = ![a, b, c, d, e] := by
  simp only [Solves, stairs, funext_iff, Fin.forall_fin_succ, mulVec, dotProduct,
    Fin.sum_univ_succ]
  simp [sub_eq_add_neg, add_comm (-h _)]

/-- The heights `t, t + a, t + a + b, t + a + b + c`. -/
def heights (a b c t : K) : Fin 4 → K := ![t, t + a, t + a + b, t + a + b + c]

/-- Step 1: two round trips give two necessary conditions. -/
lemma necessary {a b c d e : K} {h : Fin 4 → K} (s : Solves a b c d e h) :
    a + b = e ∧ c + d + e = 0 := by
  obtain ⟨ha, hb, hc, hd, he⟩ := s
  constructor
  · -- From the first landing to the second and on to the third.
    calc a + b = (h 1 - h 0) + (h 2 - h 1) := by rw [ha, hb]
      _ = h 2 - h 0 := by ring
      _ = e := he
  · -- From the third landing to the fourth, to the first and back to the third.
    calc c + d + e = (h 3 - h 2) + (h 0 - h 3) + (h 2 - h 0) := by rw [hc, hd, he]
      _ = 0 := by ring

/-- Step 2: the height of the first landing decides the others. -/
lemma determined {a b c t : K} {h : Fin 4 → K} (s : FirstThree a b c h) (h0 : h 0 = t) :
    h = heights a b c t := by
  obtain ⟨ha, hb, hc⟩ := s
  -- Each equation gives the next height from the one before.
  have h1 : h 1 = t + a := by rw [← h0, ← ha]; ring
  have h2 : h 2 = t + a + b := by rw [← h1, ← hb]; ring
  have h3 : h 3 = t + a + b + c := by rw [← h2, ← hc]; ring
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Step 3: under the two conditions these heights satisfy all five equations, for every `t`. -/
lemma enough {a b c d e : K} (h₁ : a + b = e) (h₂ : c + d + e = 0) (t : K) :
    Solves a b c d e (heights a b c t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change t + a - t = a
    ring
  · change t + a + b - (t + a) = b
    ring
  · change t + a + b + c - (t + a + b) = c
    ring
  · change t - (t + a + b + c) = d
    calc t - (t + a + b + c) = -((a + b) + c) := by ring
      _ = -(e + c) := by rw [h₁]
      _ = d := by rw [← sub_eq_zero, ← neg_eq_zero, ← h₂]; ring
  · change t + a + b - t = e
    rw [← h₁]
    ring

/-- Part (a): there are heights exactly when `a + b = e` and `c + d + e = 0`. -/
theorem partA (a b c d e : K) :
    (∃ h, Solves a b c d e h) ↔ a + b = e ∧ c + d + e = 0 :=
  ⟨fun ⟨_, s⟩ => necessary s, fun ⟨h₁, h₂⟩ => ⟨_, enough h₁ h₂ 0⟩⟩

/-- Part (b), first form: if there are heights, there is one solution for each height `t` of the
first landing. -/
theorem oneForEach {a b c d e : K} (ex : ∃ h, Solves a b c d e h) (t : K) :
    ∃! h, Solves a b c d e h ∧ h 0 = t := by
  obtain ⟨h₁, h₂⟩ := (partA a b c d e).mp ex
  exact ⟨heights a b c t, ⟨enough h₁ h₂ t, rfl⟩,
    fun _ ⟨s, h0⟩ => determined ⟨s.1, s.2.1, s.2.2.1⟩ h0⟩

/-- Part (b): from one solution `h` the others arise exactly by adding the same number to all four
heights. -/
theorem partB {a b c d e : K} {h : Fin 4 → K} (s : Solves a b c d e h) (h' : Fin 4 → K) :
    Solves a b c d e h' ↔ ∃ x : K, ∀ i, h' i = h i + x := by
  obtain ⟨h₁, h₂⟩ := necessary s
  have hh := determined ⟨s.1, s.2.1, s.2.2.1⟩ rfl
  -- Raising the first landing by `x` raises all four heights by `x`.
  have shift (t x : K) (i : Fin 4) : heights a b c (t + x) i = heights a b c t i + x := by
    fin_cases i <;> simp [heights] <;> ring
  constructor
  · intro s'
    have hh' := determined ⟨s'.1, s'.2.1, s'.2.2.1⟩ rfl
    refine ⟨h' 0 - h 0, fun i => ?_⟩
    calc h' i = heights a b c (h 0 + (h' 0 - h 0)) i := by
          rw [add_sub_cancel]; exact congrFun hh' i
      _ = heights a b c (h 0) i + (h' 0 - h 0) := shift _ _ i
      _ = h i + (h' 0 - h 0) := by rw [← congrFun hh i]
  · rintro ⟨x, hx⟩
    have : h' = heights a b c (h 0 + x) := by
      funext i
      rw [shift, hx, ← congrFun hh i]
    rw [this]
    exact enough h₁ h₂ _

/-- The combination that adds the first four equations. -/
def four : Fin 5 → ℚ := ![1, 1, 1, 1, 0]

/-- The right sides of the example. -/
def exampleRises : Fin 5 → ℚ := ![3, 2, -1, -5, 5]

/-- Step 4: the sum of the first four equations reads `0 = -1`. -/
lemma sumOfFour : four ᵥ* stairs ℚ = 0 ∧ four ⬝ᵥ exampleRises = -1 := by
  constructor
  · -- Every height occurs once with each sign.
    funext j
    fin_cases j <;> simp [four, stairs, vecMul, dotProduct, Fin.sum_univ_succ]
  · simp [four, exampleRises, dotProduct, Fin.sum_univ_succ]
    norm_num

/-- Part (c): the sum of the first four equations, multiplied by `-1`, reads `0 = 1`. -/
theorem partC :
    ((-1 : ℚ) • four) ᵥ* stairs ℚ = 0 ∧
    ((-1 : ℚ) • four) ⬝ᵥ exampleRises = 1 := by
  rw [smul_vecMul, smul_dotProduct, sumOfFour.1, sumOfFour.2]
  norm_num

/-- x.lin.systems.rises.solution -/
theorem rises :
    (∀ a b c d e : K, (∃ h, stairs K *ᵥ h = ![a, b, c, d, e]) ↔ a + b = e ∧ c + d + e = 0) ∧
    (∀ (a b c d e : K) (h : Fin 4 → K), stairs K *ᵥ h = ![a, b, c, d, e] →
      (∀ h', stairs K *ᵥ h' = ![a, b, c, d, e] ↔ ∃ x : K, ∀ i, h' i = h i + x) ∧
      ∀ t, ∃! h', stairs K *ᵥ h' = ![a, b, c, d, e] ∧ h' 0 = t) ∧
    (((-1 : ℚ) • (![1, 1, 1, 1, 0] : Fin 5 → ℚ)) ᵥ* stairs ℚ = 0 ∧
      ((-1 : ℚ) • (![1, 1, 1, 1, 0] : Fin 5 → ℚ)) ⬝ᵥ ![3, 2, -1, -5, 5] = 1) := by
  simp only [← solves_iff]
  exact ⟨partA, fun _ _ _ _ _ h s => ⟨partB s, oneForEach ⟨h, s⟩⟩, partC⟩

end Arche.Lessons.LinearSystems.Rises
