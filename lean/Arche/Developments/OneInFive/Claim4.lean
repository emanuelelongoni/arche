import Arche.Lessons.First.L2Volume.Division
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

namespace Arche.Developments.OneInFive.Claim4

open Matrix

/-!
Certificate for the claim `m4` of `dev.lin.det.division.one-in-five`: the table in the section
"What is sent to zero?".
-/

/-- The three lines of the table, for an element `d` of the ring: `d` is invertible, or some
`r ≠ 0` has `r d = 0`, or neither. -/
def Line {R : Type*} [CommRing R] (d : R) : Fin 3 → Prop
  | 0 => IsUnit d
  | 1 => ∃ r : R, r ≠ 0 ∧ r * d = 0
  | 2 => ¬ IsUnit d ∧ ¬ ∃ r : R, r ≠ 0 ∧ r * d = 0

/-- Exactly one of the three lines holds. This needs no hypothesis on the ring. -/
theorem existsUnique_line {R : Type*} [CommRing R] (d : R) : ∃! i, Line d i := by
  have excl : IsUnit d → ¬ ∃ r : R, r ≠ 0 ∧ r * d = 0 := fun hu ⟨r, hr, h⟩ =>
    hr (hu.mul_left_eq_zero.1 h)
  by_cases h₀ : IsUnit d
  · refine ⟨0, h₀, fun i hi => ?_⟩
    fin_cases i
    · rfl
    · exact absurd hi (excl h₀)
    · exact absurd h₀ hi.1
  · by_cases h₁ : ∃ r : R, r ≠ 0 ∧ r * d = 0
    · refine ⟨1, h₁, fun i hi => ?_⟩
      fin_cases i
      · exact absurd hi h₀
      · rfl
      · exact absurd h₁ hi.2
    · refine ⟨2, ⟨h₀, h₁⟩, fun i hi => ?_⟩
      fin_cases i
      · exact absurd hi h₀
      · exact absurd hi h₁
      · rfl

/-- The map `x ↦ A x` is injective exactly if no `r ≠ 0` has `r det A = 0`. -/
theorem injective_iff {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Function.Injective (fun x => A *ᵥ x) ↔ ¬ ∃ r : R, r ≠ 0 ∧ r * A.det = 0 := by
  rw [← Arche.Lessons.First.L2Volume.Division.kernel_iff A]
  constructor
  · rintro h ⟨x, hx, h₀⟩
    exact hx (h (by simpa using h₀))
  · intro h x y hxy
    by_contra hne
    exact h ⟨x - y, sub_ne_zero.2 hne, by rw [mulVec_sub]; exact sub_eq_zero.2 hxy⟩

/-- The map `x ↦ A x` is surjective exactly if `det A` is invertible. -/
theorem surjective_iff {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Function.Surjective (fun x => A *ᵥ x) ↔ IsUnit A.det := by
  rw [← isUnit_iff_isUnit_det]
  exact mulVec_surjective_iff_isUnit

/-- The claim `m4`. The size of the matrix is `n + 1 ≥ 1`. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      -- exactly one of the three lines holds
      (∃! i, Line A.det i) ∧
      -- and each says what the table says about `x ↦ A x`
      (Line A.det 0 → Function.Bijective fun x => A *ᵥ x) ∧
      (Line A.det 1 → ¬ Function.Injective fun x => A *ᵥ x) ∧
      (Line A.det 2 → (Function.Injective fun x => A *ᵥ x) ∧
        ¬ Function.Surjective fun x => A *ᵥ x)) ∧
    -- over a field the third line is empty
    (∀ (K : Type*) [Field K] (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K),
      ¬ Line A.det 2) ∧
    -- over the integers
    (∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
      (Line A.det 0 ↔ A.det = 1 ∨ A.det = -1) ∧ (Line A.det 1 ↔ A.det = 0) ∧
      (Line A.det 2 ↔ A.det ≠ 1 ∧ A.det ≠ -1 ∧ A.det ≠ 0)) := by
  refine ⟨fun R _ _ n A => ⟨existsUnique_line _, fun h => ⟨?_, (surjective_iff A).2 h⟩,
    fun h k => (injective_iff A).1 k h,
    fun h => ⟨(injective_iff A).2 h.2, fun k => h.1 ((surjective_iff A).1 k)⟩⟩, ?_, ?_⟩
  · exact (injective_iff A).2 fun ⟨r, hr, h₀⟩ => hr (h.mul_left_eq_zero.1 h₀)
  · rintro K _ n A ⟨h₀, h₁⟩
    exact h₁ ⟨1, one_ne_zero, by simpa [isUnit_iff_ne_zero] using h₀⟩
  · intro n A
    have h₀ : IsUnit A.det ↔ A.det = 1 ∨ A.det = -1 := Int.isUnit_iff
    have h₁ : (∃ r : ℤ, r ≠ 0 ∧ r * A.det = 0) ↔ A.det = 0 :=
      ⟨fun ⟨r, hr, h⟩ => (mul_eq_zero.1 h).resolve_left hr, fun h => ⟨1, one_ne_zero, by simp [h]⟩⟩
    refine ⟨h₀, h₁, ?_⟩
    change (¬ IsUnit A.det ∧ ¬ ∃ r : ℤ, r ≠ 0 ∧ r * A.det = 0) ↔ _
    rw [h₀, h₁, not_or, and_assoc]

end Arche.Developments.OneInFive.Claim4
