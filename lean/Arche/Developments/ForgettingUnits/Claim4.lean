import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ForgettingUnits.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.factors.associates.forgetting-units`, stated in
"Each divides the other".
The ring is `C(I, ℝ)`, the continuous real functions on the interval `I = [0, 3]`.
-/

/-- The interval from `0` to `3`. -/
abbrev I : Type := Set.Icc (0 : ℝ) 3

/-- `f` is `1 - t` on `[0, 1]`, `0` on `[1, 2]` and `t - 2` on `[2, 3]`. -/
def IsF (f : I → ℝ) : Prop :=
  ∀ t : I, (t.1 ≤ 1 → f t = 1 - t.1) ∧ (1 ≤ t.1 → t.1 ≤ 2 → f t = 0) ∧ (2 ≤ t.1 → f t = t.1 - 2)

/-- `g` is `f` on `[0, 2]` and `-f` on `[2, 3]`. -/
def IsG (f g : I → ℝ) : Prop := ∀ t : I, (t.1 ≤ 2 → g t = f t) ∧ (2 ≤ t.1 → g t = -f t)

/-- There are continuous functions `f` and `g` as described. -/
theorem exist : ∃ f g : C(I, ℝ), IsF f ∧ IsG f g := by
  refine ⟨⟨fun t => max (1 - t.1) 0 + max (t.1 - 2) 0, by fun_prop⟩,
    ⟨fun t => max (1 - t.1) 0 - max (t.1 - 2) 0, by fun_prop⟩, fun t => ⟨fun h => ?_, fun h k => ?_,
      fun h => ?_⟩, fun t => ⟨fun h => ?_, fun h => ?_⟩⟩ <;> simp only [ContinuousMap.coe_mk]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_right (show t.1 - 2 ≤ 0 by linarith)]; ring
  · rw [max_eq_right (show 1 - t.1 ≤ 0 by linarith)]; ring

/-- The functions `f` and `g` of the claim exist as continuous functions on `[0, 3]`. For them there
is a continuous `c` with `g = c f` and `f = c g`, and there is no unit `u` of the ring of continuous
real functions on `[0, 3]` with `g = u f`. -/
theorem certificate :
    (∃ f g : C(I, ℝ), IsF f ∧ IsG f g) ∧
    (∀ f g : C(I, ℝ), IsF f → IsG f g →
      (∃ c : C(I, ℝ), g = c * f ∧ f = c * g) ∧ ¬ ∃ u : C(I, ℝ), IsUnit u ∧ g = u * f) := by
  refine ⟨exist, fun f g hf hg => ⟨?_, ?_⟩⟩
  · let c : C(I, ℝ) := ⟨fun t => max (-1) (min 1 (3 - 2 * t.1)), by fun_prop⟩
    have key : ∀ t, g t = c t * f t ∧ f t = c t * g t := by
      intro t
      rcases le_total t.1 1 with h | h
      · have hc : c t = 1 := by
          change max (-1) (min 1 (3 - 2 * t.1)) = 1
          rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        rw [hc, (hg t).1 (by linarith)]
        simp
      rcases le_total t.1 2 with k | k
      · rw [(hg t).1 k, (hf t).2.1 h k]
        simp
      · have hc : c t = -1 := by
          change max (-1) (min 1 (3 - 2 * t.1)) = -1
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hc, (hg t).2 k]
        simp
    exact ⟨c, ContinuousMap.ext fun t => (key t).1, ContinuousMap.ext fun t => (key t).2⟩
  · rintro ⟨u, hu, e⟩
    let l : I := ⟨0, by norm_num, by norm_num⟩
    let r : I := ⟨3, by norm_num, by norm_num⟩
    have hl : g l = u l * f l := DFunLike.congr_fun e l
    have hr : g r = u r * f r := DFunLike.congr_fun e r
    rw [(hg l).1 (by norm_num [l]), (hf l).1 (by norm_num [l])] at hl
    rw [(hg r).2 (by norm_num [r]), (hf r).2.2 (by norm_num [r])] at hr
    have ul : u l = 1 := by norm_num [l] at hl; exact hl.symm
    have ur : u r = -1 := by norm_num [r] at hr; exact hr.symm
    have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ r) (Set.mem_univ l)
      u.continuous.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (u r) (u l) by rw [ul, ur]; constructor <;> norm_num)
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hz : u t * v t = 1 := DFunLike.congr_fun hv t
    simp [ht] at hz

end Arche.Developments.ForgettingUnits.Claim4
