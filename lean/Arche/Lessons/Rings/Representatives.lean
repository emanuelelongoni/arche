import Mathlib
import Arche.Lessons.Rings.RowRepresentatives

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

open Matrix Arche.Pivots Arche.RowRepresentatives

noncomputable section
abbrev Rect := Matrix (Fin 3) (Fin 4) ℝ
abbrev Square := Matrix (Fin 3) (Fin 3) ℝ

def start : Rect := !![0,2,4,2; 1,1,3,4; 2,4,10,10]
def first : Rect := !![1,1,3,4; 0,2,4,2; 0,2,4,2]
def last : Rect := !![1,0,1,3; 0,1,2,1; 0,0,0,0]
def multiplier : Square := !![-1/2,1,0; 1/2,0,0; -1,-2,1]
def undo : Square := !![0,2,0; 1,1,0; 2,4,1]

theorem twoPivots :
    first 0 = start 1 ∧ first 1 = start 0 ∧ first 2 = start 2 - (2 : ℝ) • start 1 ∧
    last 1 = (2 : ℝ)⁻¹ • first 1 ∧ last 0 = first 0 - last 1 ∧
    last 2 = first 2 - (2 : ℝ) • last 1 ∧
    multiplier * start = last ∧ multiplier * undo = 1 ∧ undo * multiplier = 1 ∧
    Rel start last ∧ Moves start last ∧ Reduced last ∧
    (∀ B, Rel start B → Reduced B → B = last) := by
  have p : multiplier * start = last := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [multiplier, start, last, Matrix.mul_apply, Fin.sum_univ_succ]
  have q : multiplier * undo = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [multiplier, undo, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_succ]
  have r : undo * multiplier = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [multiplier, undo, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_succ]
  have rel : Rel start last := ⟨⟨_, _, q, r⟩, p⟩
  have red : Reduced last := by
    intro i
    fin_cases i
    · refine Or.inr ⟨0, ?_, ?_, ?_⟩ <;> intro t <;> fin_cases t <;> norm_num [last]
    · refine Or.inr ⟨1, ?_, ?_, ?_⟩
      · intro t; fin_cases t <;> norm_num [last]
      · intro t; fin_cases t <;> norm_num [last]
      · intro t ht
        refine ⟨0, by decide, ?_⟩
        fin_cases t <;> norm_num [last] at *
    · exact Or.inl (by intro j; fin_cases j <;> norm_num [last])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, p, q, r, rel, (elementary _ _).mpr rel, red,
    fun _ e h => (representatives start).unique ⟨e,h⟩ ⟨rel,red⟩⟩ <;>
    funext j <;> fin_cases j <;> norm_num [start, first, last]

end
end Arche.Representatives
