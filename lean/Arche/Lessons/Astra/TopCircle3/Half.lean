import Arche.Lessons.CircleMaps.Shared
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Arche.Lessons.Astra.TopCircle3.Half

open Arche.Lessons.CircleMaps.Shared Real

noncomputable section

def wave (c w x : ℝ) : ℝ := x + c * sin (w * x)

theorem slope (c w : ℝ) (hw : c * w = π / 5) (x : ℝ) :
    HasDerivAt (wave c w) (1 + π/5 * cos (w * x)) x ∧ 0 < 1 + π/5 * cos (w * x) := by
  constructor
  · have d := (hasDerivAt_id x).add (((hasDerivAt_id x).const_mul w).sin.const_mul c)
    refine d.congr_deriv ?_
    simp only [id, mul_one]
    rw [← hw]
    ring
  · linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos (w*x)) pi_pos.le, pi_lt_four]

def raised (c w : ℝ) (hw : c * w = π/5)
    (turn : ∀ x : ℝ, wave c w (x+1/2) = wave c w x + 1/2) : Lift :=
  Lift.of (wave c w) (by unfold wave; fun_prop)
    (strictMono_of_deriv_pos fun x => by
      rw [(slope c w hw x).1.deriv]
      exact (slope c w hw x).2)
    (fun x => by
      rw [show x+1 = x+1/2+1/2 by ring, turn, turn]
      ring)

theorem turnG (x : ℝ) : wave (1/20) (4*π) (x+1/2) = wave (1/20) (4*π) x + 1/2 := by
  unfold wave
  rw [show 4*π*(x+1/2) = 4*π*x + 2*π by ring, sin_add_two_pi]
  ring

theorem turnK (x : ℝ) : wave (1/40) (8*π) (x+1/2) = wave (1/40) (8*π) x + 1/2 := by
  unfold wave
  rw [show 8*π*(x+1/2) = 8*π*x + 2*π + 2*π by ring, sin_add_two_pi, sin_add_two_pi]
  ring

def G := raised (1/20) (4*π) (by ring) turnG
def K := raised (1/40) (8*π) (by ring) turnK

theorem eighth :
    G (K (1/8)) = 7/40 ∧ K (G (1/8)) = 7/40 + 1/40 * sin (7*π/5) := by
  have g : G (1/8) = 7/40 := by
    change 1/8 + 1/20 * sin (4*π*(1/8)) = (7/40 : ℝ)
    rw [show 4*π*(1/8) = π/2 by ring, sin_pi_div_two]
    ring
  have k : K (1/8) = 1/8 := by
    change 1/8 + 1/40 * sin (8*π*(1/8)) = (1/8 : ℝ)
    rw [show 8*π*(1/8) = π by ring, sin_pi]
    ring
  rw [k,g]
  exact ⟨rfl, by rw [show 7*π/5 = 8*π*(7/40) by ring]; rfl⟩

theorem different : G.circle * K.circle ≠ K.circle * G.circle := by
  intro he
  have hc := DFunLike.congr_fun he ((1/8 : ℝ) : RZ)
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply, Lift.circle_coe, Lift.circle_coe,
    Lift.circle_coe, Lift.circle_coe, eighth.1, eighth.2] at hc
  obtain ⟨m,hm⟩ := coe_eq.mp hc
  have hs : -1 < sin (7*π/5) ∧ sin (7*π/5) < 0 := by
    rw [show 7*π/5 = 2*π/5 + π by ring, sin_add_pi]
    have pos := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos] : 0 < 2*π/5)
      (by linarith [pi_pos])
    have lt := strictMonoOn_sin
      (show 2*π/5 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos])
      (show π/2 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos])
      (by linarith [pi_pos])
    rw [sin_pi_div_two] at lt
    constructor <;> linarith
  have lo : -1 < (m:ℝ) := by linarith
  have hi : (m:ℝ) < 0 := by linarith
  have l : -1 < m := by exact_mod_cast lo
  have u : m < 0 := by exact_mod_cast hi
  omega

theorem half : ∃ G K : Lift,
    (∀ z, (Lift.shift (1/2)).circle (G.circle z) = G.circle ((Lift.shift (1/2)).circle z)) ∧
    (∀ z, (Lift.shift (1/2)).circle (K.circle z) = K.circle ((Lift.shift (1/2)).circle z)) ∧
    G.circle 0 = 0 ∧ G.circle ≠ 1 ∧ G.circle * K.circle ≠ K.circle * G.circle := by
  refine ⟨G, K, circle_ind (fun x => ?_), circle_ind (fun x => ?_), ?_, ?_, different⟩
  · exact congrArg (fun y : ℝ => (y : RZ)) (turnG x).symm
  · exact congrArg (fun y : ℝ => (y : RZ)) (turnK x).symm
  · exact congrArg (fun y : ℝ => (y : RZ)) (show wave (1/20) (4*π) 0 = 0 by simp [wave])
  · intro h
    exact different (by rw [h, one_mul, mul_one])

end
end Arche.Lessons.Astra.TopCircle3.Half
