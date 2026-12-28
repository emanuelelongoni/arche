import Arche.Lessons.VectorFields.Rotation

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Indices

open Set Complex Arche.Lessons.VectorFields.Rotation
open scoped Real ComplexConjugate

noncomputable section

/-- For these examples the only zero is the origin and all positive radii work. -/
def Index (v : ℂ → ℂ) (n : ℤ) : Prop :=
  Continuous v ∧ (∀ z, v z = 0 ↔ z = 0) ∧ ∀ r : ℝ, 0 < r → circ v 0 r = n

private lemma turns (r : ℝ) (hr : 0 < r) :
    circ (fun z => -z) 0 r = 1 ∧ circ (fun z => I * conj z) 0 r = -1 ∧
    circ (fun z => I * z) 0 r = 1 ∧ circ (fun z => z ^ 2) 0 r = 2 := by
  let c : ℝ → ℂ := fun t => r * exp (t * I)
  have hp : 0 ≤ 2 * π := by positivity
  have hc : ContinuousOn c (Icc 0 (2 * π)) := by unfold c; fun_prop
  have hn : ∀ t ∈ Icc 0 (2 * π), c t ≠ 0 :=
    fun _ _ => mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
  have ht : rot c 0 (2 * π) = 1 := by
    unfold c
    rw [rot_const_mul hp (ofReal_ne_zero.mpr hr.ne') (by fun_prop) (fun _ _ => exp_ne_zero _)]
    simpa [Real.pi_ne_zero] using rot_exp hp 1
  simp only [circ, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [neg_one_mul] using
      (rot_const_mul hp (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)) hc hn).trans ht
  · have hn' : ∀ t ∈ Icc 0 (2 * π), conj (c t) ≠ 0 :=
      fun t h => (map_ne_zero _).mpr (hn t h)
    exact (rot_const_mul hp I_ne_zero (continuous_star.comp_continuousOn hc) hn').trans
      ((rot_conj hp hc hn).trans (congrArg Neg.neg ht))
  · exact (rot_const_mul hp I_ne_zero hc hn).trans ht
  · simp only [sq]
    exact (rot_mul hp hc hn hc hn).trans (by rw [ht]; norm_num)

theorem fourFields :
    Index (fun z => ⟨-z.re, -z.im⟩) 1 ∧
    Index (fun z => ⟨z.im, z.re⟩) (-1) ∧
    Index (fun z => ⟨-z.im, z.re⟩) 1 ∧
    Index (fun z => ⟨z.re ^ 2 - z.im ^ 2, 2 * z.re * z.im⟩) 2 := by
  have e1 : (fun z : ℂ => (⟨-z.re, -z.im⟩ : ℂ)) = fun z => -z := rfl
  have e2 : (fun z : ℂ => (⟨z.im, z.re⟩ : ℂ)) = fun z => I * conj z := by
    funext z; apply Complex.ext <;> simp
  have e3 : (fun z : ℂ => (⟨-z.im, z.re⟩ : ℂ)) = fun z => I * z := by
    funext z; apply Complex.ext <;> simp
  have e4 : (fun z : ℂ => (⟨z.re ^ 2 - z.im ^ 2, 2 * z.re * z.im⟩ : ℂ)) =
      fun z => z ^ 2 := by
    funext z; apply Complex.ext <;> simp [sq]; ring
  rw [e1, e2, e3, e4]
  refine ⟨⟨by fun_prop, by simp, ?_⟩, ⟨by fun_prop, by simp [I_ne_zero], ?_⟩,
    ⟨by fun_prop, by simp [I_ne_zero], ?_⟩, ⟨by fun_prop, by simp, ?_⟩⟩
  · intro r hr; simpa using (turns r hr).1
  · intro r hr; simpa using (turns r hr).2.1
  · intro r hr; simpa using (turns r hr).2.2.1
  · intro r hr; simpa using (turns r hr).2.2.2

def east (z : ℂ) : ℂ := ⟨z.re ^ 2 + z.im ^ 2, 0⟩

theorem noTurn : Index east 0 ∧ ContinuousOn east (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.sphere (0 : ℂ) 1, east z ≠ 0) ∧ circ east 0 1 = 0 ∧
    (∃ z ∈ Metric.ball (0 : ℂ) 1, east z = 0) := by
  have he : east = fun z : ℂ => (↑(‖z‖ ^ 2) : ℂ) := by
    funext z; rw [Complex.sq_norm]; apply Complex.ext <;> simp [east, Complex.normSq_apply, sq]
  rw [he]
  have hi : Index (fun z : ℂ => (↑(‖z‖ ^ 2) : ℂ)) 0 := by
    refine ⟨by fun_prop, by simp, ?_⟩
    intro r hr
    simp only [circ, zero_add, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hr.le, Int.cast_zero]
    exact rot_const (by positivity) (ofReal_ne_zero.mpr (by positivity))
  refine ⟨hi, hi.1.continuousOn, ?_, by simpa using hi.2.2 1 one_pos, ⟨0, by simp, by simp⟩⟩
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right] at hz
  simp [hz]

end

end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Indices
