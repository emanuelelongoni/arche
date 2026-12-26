import Arche.Lessons.FourierPointwise.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays2.Translations

open Arche.Lessons.FourierPointwise.Shared
open scoped Real

def multiplies (a : ℝ) (f : ℝ → ℂ) := ∃ c : ℂ, ∀ x, f (x+a) = c * f x

def allShifts (f : ℝ → ℂ) := ∀ a : ℝ, multiplies a f

lemma add_wave (n : ℤ) (x a : ℝ) : wave n (x+a) = wave n x * wave n a := by
  simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma half_wave (n : ℤ) : wave n (1/2) = if Even n then 1 else -1 := by
  rw [wave, show 2 * (π : ℂ) * Complex.I * n * ((1/2 : ℝ) : ℂ) =
    (n:ℂ) * (π * Complex.I) by push_cast; ring, Complex.exp_intCast_mul,
    Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]

lemma mixed : ¬ multiplies (1/2) (fun x => wave 1 x + wave 2 x) := by
  rintro ⟨c,h⟩
  have a := h 0
  have b := h (1/2)
  rw [show (1/2:ℝ) + 1/2 = 1 by norm_num] at b
  have e (n : ℤ) : wave n 1 = 1 := by simpa using wave_per n 0
  norm_num [e,half_wave] at a b

lemma cosine : ¬ multiplies (1/4) (fun x => (Real.cos (2*π*x) : ℂ)) := by
  rintro ⟨c,h⟩
  have e := h (1/4)
  dsimp only at e
  rw [show 2*π*(1/4+1/4) = π by ring, show 2*π*(1/4) = π/2 by ring] at e
  simp at e

theorem every_shift_multiplies :
    allShifts (fun x => 5 * wave 3 x) ∧
    ¬ allShifts (fun x => (Real.cos (2*π*x) : ℂ)) ∧
    allShifts (fun _ => 7) ∧
    ¬ allShifts (fun x => wave 1 x + wave 2 x) ∧
    allShifts (wave (-2)) := by
  refine ⟨fun a => ⟨wave 3 a,fun x => ?_⟩,fun h => cosine (h _),
    fun _ => ⟨1,fun _ => (one_mul _).symm⟩,fun h => mixed (h _),
    fun a => ⟨wave (-2) a,fun x => ?_⟩⟩
  · dsimp only
    rw [add_wave]
    ring
  · rw [add_wave,mul_comm]


theorem which_shift_multiplies :
    multiplies (1/2) (fun x => wave 1 x + wave 3 x) ∧
    multiplies (1/2) (fun x => wave 2 x + 4 * wave (-4) x) ∧
    ¬ multiplies (1/2) (fun x => wave 1 x + wave 2 x) ∧
    multiplies (1/2) (fun x => (Real.cos (6*π*x) : ℂ)) := by
  refine ⟨⟨-1,fun x => ?_⟩,⟨1,fun x => ?_⟩,mixed,⟨-1,fun x => ?_⟩⟩
  · norm_num [add_wave,half_wave]
    exact add_comm _ _
  · norm_num [add_wave,half_wave]
  · dsimp only
    rw [show 6*π*(x+1/2) = 6*π*x + π + 2*π by ring,
      Real.cos_add_two_pi, Real.cos_add_pi]
    simp

end Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays2.Translations
