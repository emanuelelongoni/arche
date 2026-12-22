import Mathlib

namespace Arche.Representatives

theorem difference : ¬ ∃ f : ℤ → ℤ, ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → f (x-y) = x := by
  rintro ⟨f, h⟩
  have a := h 7 3 (by decide) (by decide)
  have b := h 9 5 (by decide) (by decide)
  norm_num at a b
  omega

def bySum : Setoid (ℤ × ℤ) := Setoid.ker fun p => p.1 + p.2

theorem pairs : ¬ ∃ f : Quotient bySum → ℤ, ∀ p : ℤ × ℤ, f (Quotient.mk bySum p) = p.1 := by
  rintro ⟨f, h⟩
  have eq : Quotient.mk bySum (1,6) = Quotient.mk bySum (4,3) :=
    Quotient.sound (show (1:ℤ)+6 = 4+3 by decide)
  have e := congrArg f eq
  rw [h, h] at e
  exact absurd e (by decide)

open Polynomial

def same (f g : ℝ[X]) : Prop := f.degree = g.degree
def reps (g : ℝ[X]) : Prop := g = 0 ∨ ∃ n : ℕ, g = X ^ n

theorem degreeClasses : Equivalence same ∧
    (∀ f : ℝ[X], same f 0 ↔ f = 0) ∧
    (∀ f : ℝ[X], ∃! g : ℝ[X], reps g ∧ same f g) := by
  have sep : ∀ f : ℝ[X], same f 0 ↔ f = 0 := by
    intro f
    simp [same]
  refine ⟨⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩, sep, ?_⟩
  intro f
  by_cases hf : f = 0
  · subst f
    refine ⟨0, ⟨Or.inl rfl,rfl⟩, ?_⟩
    exact fun g h => (sep g).mp (Eq.symm h.2)
  · refine ⟨X ^ f.natDegree, ⟨Or.inr ⟨_,rfl⟩,?_⟩,?_⟩
    · simp [same, degree_eq_natDegree hf]
    · rintro g ⟨rfl | ⟨n,rfl⟩, h⟩
      · exact (hf ((sep f).mp h)).elim
      · simp [same, degree_eq_natDegree hf] at h
        rw [h]

end Arche.Representatives

namespace Arche.Representatives

theorem twoPivots :
    let a : Fin 3 → ℝ := ![0,2,6]
    let b : Fin 3 → ℝ := ![0,1,3]
    (a - (2:ℝ) • b = 0) ∧ ((2:ℝ)⁻¹ • a = b) ∧ (b - (2:ℝ)⁻¹ • a = 0) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> norm_num

end Arche.Representatives
