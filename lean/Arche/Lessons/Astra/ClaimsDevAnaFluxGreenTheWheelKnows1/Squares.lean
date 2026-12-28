import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Squares
open Finset

/-- Identify a closed unit square by its lower left corner. -/
abbrev Cell := ℤ × ℤ

/-- Translate each shared side to the same side of the neighbouring square,
where it is traversed in reverse. No assumption on connectedness or holes. -/
lemma cancel (S : Finset Cell) (d : Cell) (f g : Cell → ℝ)
    (rev : ∀ s, f s = -g (s + d)) :
    (∑ s ∈ S, f s) + (∑ s ∈ S, g s) =
      (∑ s ∈ S with s + d ∉ S, f s) + (∑ s ∈ S with s - d ∉ S, g s) := by
  have inside : (∑ s ∈ S with s + d ∈ S, f s) =
      -(∑ s ∈ S with s - d ∈ S, g s) := by
    rw [← sum_neg_distrib]
    apply sum_bij' (fun s _ => s + d) (fun s _ => s - d)
    · intro s hs
      obtain ⟨hs,h⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨h, by simpa using hs⟩
    · intro s hs
      obtain ⟨hs,h⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨h, by simpa using hs⟩
    · exact fun s _ => add_sub_cancel_right s d
    · exact fun s _ => sub_add_cancel s d
    · exact fun s _ => rev s
  rw [← sum_filter_add_sum_filter_not S (fun s => s + d ∈ S) f,
    ← sum_filter_add_sum_filter_not S (fun s => s - d ∈ S) g, inside]
  abel

/-- Oriented work on the four sides, counterclockwise from the bottom.
The horizontal parts integrate P dx, the vertical parts Q dy. -/
def bottom (P : ℝ → ℝ → ℝ) (s : Cell) :=
  ∫ x in (s.1 : ℝ)..(s.1 : ℝ) + 1, P x s.2

def right (Q : ℝ → ℝ → ℝ) (s : Cell) :=
  ∫ y in (s.2 : ℝ)..(s.2 : ℝ) + 1, Q (s.1 + (1 : ℝ)) y

def top (P : ℝ → ℝ → ℝ) (s : Cell) :=
  ∫ x in (s.1 : ℝ) + 1..(s.1 : ℝ), P x (s.2 + (1 : ℝ))

def left (Q : ℝ → ℝ → ℝ) (s : Cell) :=
  ∫ y in (s.2 : ℝ) + 1..(s.2 : ℝ), Q s.1 y

/-- Keep each oriented side exactly when the other square touching it is
absent. Reversing interval endpoints requires no regularity, so the identity
of integrals holds in particular for every continuous field. -/
theorem certificate (S : Finset Cell) (P Q : ℝ → ℝ → ℝ) :
    (∑ s ∈ S, (bottom P s + right Q s + top P s + left Q s)) =
      (∑ s ∈ S with s - (0,1) ∉ S, bottom P s) +
      (∑ s ∈ S with s + (1,0) ∉ S, right Q s) +
      (∑ s ∈ S with s + (0,1) ∉ S, top P s) +
      (∑ s ∈ S with s - (1,0) ∉ S, left Q s) := by
  have h := cancel S (0,1) (top P) (bottom P) (by
    intro s
    simp only [top, bottom, Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add, Int.cast_one]
    exact intervalIntegral.integral_symm _ _)
  have v := cancel S (1,0) (right Q) (left Q) (by
    intro s
    simp only [right, left, Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add, Int.cast_one]
    exact intervalIntegral.integral_symm _ _)
  simp only [sum_add_distrib]
  linear_combination h + v

end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Squares
