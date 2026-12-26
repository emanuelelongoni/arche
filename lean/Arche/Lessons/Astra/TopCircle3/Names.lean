import Arche.Lessons.CircleMaps.Semiconjugacy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false

namespace Arche.Lessons.Astra.TopCircle3.Names

open Arche.Lessons.CircleMaps.Shared Arche.Lessons.CircleMaps.Semiconjugacy
open Real
noncomputable section

/-- The oscillating change of coordinates is strictly increasing because the
sine term has Lipschitz constant at most 2π/10, strictly less than one. -/
def k : Lift := Lift.of (fun x => x + sin (2 * π * x) / 10) (by fun_prop)
  (by
    intro x y h
    have e := abs_sin_sub_sin_le (2 * π * x) (2 * π * y)
    rw [abs_of_neg (sub_neg.mpr (mul_lt_mul_of_pos_left h (by positivity : 0 < 2 * π)))] at e
    dsimp
    linarith [le_abs_self (sin (2 * π * x) - sin (2 * π * y)),
      mul_pos (sub_pos.mpr pi_lt_four) (sub_pos.mpr h)])
  (by
    intro x
    rw [show 2 * π * (x+1) = 2 * π * x + 2 * π by ring, sin_add_two_pi]
    ring)

def F : Lift := k⁻¹ * Lift.shift (1/2) * k

def h : Lift := Lift.of (fun x => (x + F x) / 2 - 1 / 4)
  (by have := F.continuous; fun_prop)
  (by intro x y hxy; dsimp; linarith [F.strictMono hxy])
  (by intro x; rw [F.map_add_one]; ring)

lemma k_apply (x : ℝ) : k x = x + sin (2 * π * x) / 10 := rfl
lemma h_apply (x : ℝ) : h x = (x + F x) / 2 - 1 / 4 := rfl

lemma k_turn (x : ℝ) : k (F x) = k x + 1/2 := by simp [F]

lemma twice (x : ℝ) : F (F x) = x + 1 := by
  apply k.strictMono.injective
  rw [k_turn,k_turn,k.map_add_one]
  ring

lemma fixedFree (z : RZ) : F.circle z ≠ z := by
  induction z using circle_ind with
  | h x =>
    intro he
    obtain ⟨m,hm⟩ := coe_eq.mp he.symm
    have E := k_turn x
    rw [hm,k.map_add_int] at E
    have a : (0 : ℝ) < m := by linarith
    have b : (m : ℝ) < 1 := by linarith
    have a' : (0 : ℤ) < m := by exact_mod_cast a
    have b' : m < 1 := by exact_mod_cast b
    omega

lemma h_turn (x : ℝ) : h (F x) = h x + 1/2 := by
  rw [h_apply,h_apply,twice]
  ring

lemma k_zero : k 0 = 0 := by simp [k_apply]
lemma k_half : k (1/2) = 1/2 := by
  rw [k_apply, show 2 * π * (1/2) = π by ring, sin_pi]
  ring

lemma F_zero : F 0 = 1/2 := by
  apply k.strictMono.injective
  rw [k_turn,k_zero,k_half,zero_add]

lemma h_zero : h 0 = 0 := by rw [h_apply,F_zero]; ring

/-- At one quarter the value demanded by a constant difference would put
F at 19/20, whose k-coordinate is strictly too large. -/
lemma quarter : h (1/4) < k (1/4) := by
  have K : k (1/4) = 7/20 := by
    rw [k_apply,show 2 * π * (1/4) = π / 2 by ring,sin_pi_div_two]
    ring
  have bound : sin (π/10) < 2/5 := by
    have e := sin_le (show 0 ≤ π / 10 by positivity)
    linarith [pi_lt_four]
  have big : 17/20 < k (19/20) := by
    rw [k_apply,show 2 * π * (19/20) = -(π / 10) + 2 * π by ring,
      sin_add_two_pi,sin_neg]
    linarith
  have lt : F (1/4) < 19/20 := by
    apply k.strictMono.lt_iff_lt.mp
    rw [k_turn,K]
    linarith
  rw [h_apply,K]
  linarith

/-- x.top.circle.two-sets-of-names.solution, with the two coordinate
changes exhibited as lifts, the induced circle equalities, and the contrast
for arbitrary nondecreasing solutions at an irrational rotation number. -/
theorem names :
    (∀ x : ℝ, k x = x + sin (2 * π * x) / 10 ∧
      F x = k⁻¹ (k x + 1/2) ∧ h x = (x + F x) / 2 - 1 / 4) ∧
    (∀ x : ℝ, F (F x) = x+1) ∧
    (∀ z : RZ, F.circle (F.circle z) = z ∧ F.circle z ≠ z) ∧
    (∀ x : ℝ, h (F x) = h x + 1/2 ∧ k (F x) = k x + 1/2) ∧
    (¬ ∃ c : ℝ, ∀ x : ℝ, h x - k x = c) ∧
    (∀ L : Lift, Irrational L.rho → ∀ u v : ℝ → ℝ,
      Solves L u → Solves L v → ∃ c : ℝ, ∀ x, u x - v x = c) := by
  refine ⟨fun _ => ⟨rfl,rfl,rfl⟩,twice,fun z => ⟨?_,fixedFree z⟩,
    fun x => ⟨h_turn x,k_turn x⟩,?_,fun _ irr _ _ U V => ⟨_,U.unique irr V⟩⟩
  · induction z using circle_ind with
    | h x => rw [F.circle_coe,F.circle_coe,twice,AddCircle.coe_add_period]
  · rintro ⟨c,hc⟩
    have e := hc 0
    rw [h_zero,k_zero] at e
    linarith [quarter,hc (1/4)]

end
end Arche.Lessons.Astra.TopCircle3.Names
