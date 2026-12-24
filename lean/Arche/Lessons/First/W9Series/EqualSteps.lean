import Arche.Lessons.First.W9Series.Recurrence
import Mathlib.Analysis.Complex.Basic

/-!
# Equal steps

The recurrence `a_n = 2 a_{n-1} - a_{n-2}` has the solution `0, 1, 2, …`, but its only geometric
solution is constant.
-/

namespace Arche.Lessons.First.W9Series.EqualSteps

open Finset Polynomial Recurrence

/-- The refuted claim: every solution of a homogeneous recurrence of order `r ≥ 1` over `ℂ` is a
finite sum of multiples of sequences `1, λ, λ², …` with roots `λ` of the characteristic
polynomial. -/
def Claim : Prop :=
  ∀ (r : ℕ) (c : Fin r → ℂ) (a : ℕ → ℂ), 1 ≤ r → Homogeneous c a →
    a ∈ Submodule.span ℂ {g : ℕ → ℂ | ∃ l : ℂ, (charPoly c).IsRoot l ∧ g = fun n => l ^ n}

/-- The coefficients of `a_n = 2 a_{n-1} - a_{n-2}`. -/
def coeff : Fin 2 → ℂ := ![2, -1]

theorem homogeneous_iff_rec (a : ℕ → ℂ) :
    Homogeneous coeff a ↔ ∀ n, 2 ≤ n → a n = 2 * a (n - 1) - a (n - 2) := by
  simp [Homogeneous, coeff, Fin.sum_univ_two, sub_eq_add_neg]

/-- The recurrence says that the steps are equal. -/
theorem homogeneous_iff_steps (a : ℕ → ℂ) :
    Homogeneous coeff a ↔ ∀ n, 2 ≤ n → a n - a (n - 1) = a (n - 1) - a (n - 2) := by
  rw [homogeneous_iff_rec]
  refine forall₂_congr fun n _ => ⟨fun h => ?_, fun h => ?_⟩
  · linear_combination h
  · linear_combination h

theorem numbers_solution : Homogeneous coeff fun n => (n : ℂ) := by
  rw [homogeneous_iff_steps]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  push_cast
  ring

theorem charPoly_eq : charPoly coeff = X ^ 2 - 2 * X + 1 := by
  have h2 : (C 2 : ℂ[X]) = 2 := rfl
  simp only [charPoly, coeff, Fin.sum_univ_two]
  simp [h2]
  ring

theorem charPoly_eq_sq : charPoly coeff = (X - 1) ^ 2 := by
  rw [charPoly_eq]; ring

theorem isRoot_iff (l : ℂ) : (charPoly coeff).IsRoot l ↔ l = 1 := by
  simp [charPoly_eq_sq, IsRoot, sub_eq_zero]

/-- The combinations of geometric solutions are exactly the constant sequences: one root gives one
free constant. -/
theorem span_iff_constant (a : ℕ → ℂ) : a ∈ Submodule.span ℂ
    {g : ℕ → ℂ | ∃ l : ℂ, (charPoly coeff).IsRoot l ∧ g = fun n => l ^ n} ↔
    ∃ u : ℂ, ∀ n, a n = u := by
  have hset : {g : ℕ → ℂ | ∃ l : ℂ, (charPoly coeff).IsRoot l ∧ g = fun n => l ^ n}
      = {fun _ => 1} := by
    ext g
    simp only [isRoot_iff, Set.mem_ofPred_eq, exists_eq_left, one_pow, Set.mem_singleton_iff]
  rw [hset, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, fun n => by simp⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, by funext n; simp [hu n]⟩

/-- The solutions are the sequences `u + v n`: one of them has the given first two terms. -/
theorem solutions_iff (a : ℕ → ℂ) :
    Homogeneous coeff a ↔ ∃ u v : ℂ, ∀ n, a n = u + v * n := by
  have hline : ∀ u v : ℂ, Homogeneous coeff fun n => u + v * n := by
    intro u v
    have h1 : Homogeneous coeff fun n => (1 : ℂ) ^ n := geometric_solution ((isRoot_iff 1).2 rfl)
    have := add_solution (smul_solution u h1) (smul_solution v numbers_solution)
    convert this using 2 with n
    simp
  constructor
  · intro ha
    refine ⟨a 0, a 1 - a 0, fun n => ?_⟩
    refine congrFun (eq_of_initial ((homogeneous_iff _ _).1 ha)
      ((homogeneous_iff _ _).1 (hline (a 0) (a 1 - a 0))) fun i => ?_) n
    fin_cases i <;> simp
  · rintro ⟨u, v, h⟩
    rw [show a = fun n : ℕ => u + v * n from funext h]
    exact hline u v

/-- comb.genfun.false-geometric.witness. The recurrence of order 2, its solution `0, 1, 2, …`, the
only root `1`, the combinations of geometric solutions (the constant sequences), the failure of the
claim, the free choice of two initial values, and all solutions `u + v n`. -/
theorem equal_steps :
    (∀ a : ℕ → ℂ, Homogeneous coeff a ↔ ∀ n, 2 ≤ n → a n = 2 * a (n - 1) - a (n - 2)) ∧
    (∀ a : ℕ → ℂ, Homogeneous coeff a ↔
      ∀ n, 2 ≤ n → a n - a (n - 1) = a (n - 1) - a (n - 2)) ∧
    (Homogeneous coeff fun n => (n : ℂ)) ∧
    charPoly coeff = X ^ 2 - 2 * X + 1 ∧ charPoly coeff = (X - 1) ^ 2 ∧
    (∀ l : ℂ, (charPoly coeff).IsRoot l ↔ l = 1) ∧
    (∀ a : ℕ → ℂ, a ∈ Submodule.span ℂ
      {g : ℕ → ℂ | ∃ l : ℂ, (charPoly coeff).IsRoot l ∧ g = fun n => l ^ n} ↔
        ∃ u : ℂ, ∀ n, a n = u) ∧
    (¬ ∃ u : ℂ, ∀ n : ℕ, (n : ℂ) = u) ∧
    ¬ Claim ∧
    (∀ b : Fin 2 → ℂ, ∃! a : ℕ → ℂ, Homogeneous coeff a ∧ ∀ i : Fin 2, a i = b i) ∧
    (∀ a : ℕ → ℂ, Homogeneous coeff a ↔ ∃ u v : ℂ, ∀ n, a n = u + v * n) := by
  have hnot : ¬ ∃ u : ℂ, ∀ n : ℕ, (n : ℂ) = u := by
    rintro ⟨u, hu⟩
    have h := (hu 0).trans (hu 1).symm
    norm_num at h
  exact ⟨homogeneous_iff_rec, homogeneous_iff_steps, numbers_solution, charPoly_eq, charPoly_eq_sq,
    isRoot_iff, span_iff_constant, hnot,
    fun h => hnot ((span_iff_constant _).1 (h 2 coeff _ (by norm_num) numbers_solution)),
    fun b => by simpa only [homogeneous_iff] using part_a coeff (fun _ => 0) b, solutions_iff⟩

end Arche.Lessons.First.W9Series.EqualSteps
