import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap1.Shears

open Real Matrix

def horizontal (r : ℤ → ℤ) (p : ℤ × ℤ) := (p.1 + r p.2, p.2)
def vertical (r : ℤ → ℤ) (p : ℤ × ℤ) := (p.1, p.2 + r p.1)

theorem certificate (t : ℝ) (ht : 0 < t) (hp : t < π) :
    (∀ a b : ℝ,
      !![1,a; 0,1] * !![1,0; b,1] * !![1,a; 0,1] = !![cos t,-sin t; sin t,cos t] ↔
        b = sin t ∧ a = (cos t - 1) / sin t) ∧
    (∀ r : ℤ → ℤ, Function.Bijective (fun p : ℤ × ℤ => (p.1 + r p.2, p.2)) ∧
      Function.Bijective (vertical r)) ∧
    (∀ r s : ℤ → ℤ, Function.Bijective (horizontal r ∘ vertical s ∘ horizontal r)) := by
  have h (r : ℤ → ℤ) : Function.Bijective (horizontal r) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨horizontal (-r), ?_, ?_⟩ <;>
      rintro ⟨x,y⟩ <;> simp [horizontal]
  have v (r : ℤ → ℤ) : Function.Bijective (vertical r) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨vertical (-r), ?_, ?_⟩ <;>
      rintro ⟨x,y⟩ <;> simp [vertical]
  refine ⟨?_,fun r => ⟨h r,v r⟩,fun r s => (h r).comp ((v s).comp (h r))⟩
  intro a b
  have hs := sin_pos_of_pos_of_lt_pi ht hp
  have product : !![1,a; 0,1] * !![1,0; b,1] * !![1,a; 0,1] =
      !![1+a*b,2*a+a^2*b; b,1+a*b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [product]
  constructor
  · intro hm
    have hb : b = sin t := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hm
    have hc : 1 + a * b = cos t := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hm
    refine ⟨hb,(eq_div_iff hs.ne').mpr ?_⟩
    rw [← hb]
    linarith
  · rintro ⟨rfl,rfl⟩
    have hc : 1 + (cos t - 1) / sin t * sin t = cos t := by field_simp; ring
    have ha : 2 * ((cos t - 1) / sin t) + ((cos t - 1) / sin t)^2 * sin t = -sin t := by
      field_simp
      nlinarith [sin_sq_add_cos_sq t]
    rw [hc,ha]

end Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap1.Shears
