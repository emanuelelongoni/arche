import Arche.Lessons.LinearSystems.Reduction

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Check04
open Matrix Arche.Pivots

/-!
Certificate for the check `dev.lin.systems.how-many-solutions.check-04`.

The system `x₁ + 2x₂ + 3x₄ = 5`, `x₃ - x₄ = 2`, `0 = 0` over an arbitrary field. The unknowns
`x₁, x₂, x₃, x₄` are `v 0, v 1, v 2, v 3`. `Leads R i j` says that the entry of `R` in row `i` and
column `j` is a pivot, and `Reduced R` that `R` is reduced, as in the certificate of
`lin.systems.read-off`. A free unknown is one whose column has no pivot.
-/

/-- The matrix of the system. -/
def R (K : Type*) [Field K] : Matrix (Fin 3) (Fin 4) K := !![1, 2, 0, 3; 0, 0, 1, -1; 0, 0, 0, 0]

variable {K : Type*} [Field K]

theorem equations (v : Fin 4 → K) :
    R K *ᵥ v = ![5, 2, 0] ↔
      (v 0 + 2 * v 1 + 3 * v 3 = 5 ∧ v 2 - v 3 = 2 ∧ (0 : K) = 0) := by
  simp [funext_iff, Fin.forall_fin_succ, R, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg,
    add_assoc]

theorem pivot_first : Leads (R K) 0 0 := by
  refine ⟨fun a => ?_, fun b hb => absurd hb (by simp), fun a ha => absurd ha (by simp)⟩
  fin_cases a <;> simp [R]

theorem pivot_second : Leads (R K) 1 2 := by
  refine ⟨fun a => ?_, fun b hb => ?_, fun a ha => ⟨0, by decide, ?_⟩⟩
  · fin_cases a <;> simp [R]
  · fin_cases b <;> first | rfl | exact absurd hb (by decide)
  · have : a = 0 := by omega
    simp [this, R]

theorem reduced : Reduced (R K) := by
  intro i
  fin_cases i
  · exact .inr ⟨0, pivot_first⟩
  · exact .inr ⟨2, pivot_second⟩
  · left
    intro j
    fin_cases j <;> rfl

/-- The columns without a pivot are those of `x₂` and `x₄`. -/
theorem free_unknowns : {j | ¬ ∃ i, Leads (R K) i j} = ({1, 3} : Set (Fin 4)) := by
  ext j
  constructor
  · intro h
    fin_cases j
    · exact absurd ⟨0, pivot_first⟩ h
    · exact .inl rfl
    · exact absurd ⟨1, pivot_second⟩ h
    · exact .inr rfl
  · rintro (rfl | rfl) ⟨i, h⟩
    · -- a pivot is the first nonzero entry of its row
      fin_cases i
      · exact one_ne_zero (h.2.1 0 (by decide))
      · exact zero_ne_one (h.1 1)
      · exact zero_ne_one (h.1 2)
    · fin_cases i
      · exact one_ne_zero (h.2.1 0 (by decide))
      · exact one_ne_zero (h.2.1 2 (by decide))
      · exact zero_ne_one (h.1 2)

/-- The pivot of a row is its first entry that is not zero, in the words of the reading. The columns
without a pivot in this sense are the same two. -/
theorem free_unknowns_first (j : Fin 4) :
    (¬ ∃ i, R K i j ≠ 0 ∧ ∀ b < j, R K i b = 0) ↔ (j = 1 ∨ j = 3) := by
  constructor
  · intro h
    fin_cases j
    · exact absurd ⟨0, one_ne_zero, fun b hb => absurd hb (by simp)⟩ h
    · exact .inl rfl
    · exact absurd ⟨1, one_ne_zero, pivot_second.2.1⟩ h
    · exact .inr rfl
  · rintro (rfl | rfl) ⟨i, ne, before⟩
    · fin_cases i
      · exact one_ne_zero (before 0 (by decide))
      · exact ne rfl
      · exact ne rfl
    · fin_cases i
      · exact one_ne_zero (before 0 (by decide))
      · exact one_ne_zero (before 2 (by decide))
      · exact ne rfl

theorem solved (v : Fin 4 → K) (s t : K) :
    ((v 0 + 2 * v 1 + 3 * v 3 = 5 ∧ v 2 - v 3 = 2 ∧ (0 : K) = 0) ∧ v 1 = s ∧ v 3 = t) ↔
      v = ![5 - 2 * s - 3 * t, s, 2 + t, t] := by
  constructor
  · rintro ⟨⟨h1, h2, _⟩, rfl, rfl⟩
    ext i
    fin_cases i
    · exact show v 0 = 5 - 2 * v 1 - 3 * v 3 by linear_combination h1
    · rfl
    · exact show v 2 = 2 + v 3 by linear_combination h2
    · rfl
  · rintro rfl
    exact ⟨⟨show 5 - 2 * s - 3 * t + 2 * s + 3 * t = 5 by ring, show 2 + t - t = 2 by ring, rfl⟩,
      rfl, rfl⟩

/-- The whole check. -/
theorem certificate :
    -- the matrix is that of the system, and it is reduced
    (∀ v : Fin 4 → K, R K *ᵥ v = ![5, 2, 0] ↔
      (v 0 + 2 * v 1 + 3 * v 3 = 5 ∧ v 2 - v 3 = 2 ∧ (0 : K) = 0)) ∧
    Reduced (R K) ∧
    -- two unknowns are free, `x₂` and `x₄`
    {j | ¬ ∃ i, Leads (R K) i j} = ({1, 3} : Set (Fin 4)) ∧
    {j | ¬ ∃ i, Leads (R K) i j}.ncard = 2 ∧
    -- the same with a pivot as the first nonzero entry of a row
    (∀ j, (¬ ∃ i, R K i j ≠ 0 ∧ ∀ b < j, R K i b = 0) ↔ (j = 1 ∨ j = 3)) ∧
    -- the only solution with `x₂ = x₄ = 1` has `x₁ = 0` and `x₃ = 3`
    (∀ v : Fin 4 → K,
      ((v 0 + 2 * v 1 + 3 * v 3 = 5 ∧ v 2 - v 3 = 2 ∧ (0 : K) = 0) ∧ v 1 = 1 ∧ v 3 = 1) ↔
        v = ![0, 1, 3, 1]) ∧
    -- every choice of the free unknowns gives exactly one solution
    (∀ (v : Fin 4 → K) (s t : K),
      ((v 0 + 2 * v 1 + 3 * v 3 = 5 ∧ v 2 - v 3 = 2 ∧ (0 : K) = 0) ∧ v 1 = s ∧ v 3 = t) ↔
        v = ![5 - 2 * s - 3 * t, s, 2 + t, t]) := by
  refine ⟨equations, reduced, free_unknowns, ?_, free_unknowns_first, fun v => ?_, solved⟩
  · rw [free_unknowns, Set.ncard_pair (by decide)]
  · rw [solved, show (5 : K) - 2 * 1 - 3 * 1 = 0 by ring, show (2 : K) + 1 = 3 by ring]

end Arche.Developments.LinearSystems.Check04
