import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Sticky

open Real
noncomputable section

def W (m g b : ℝ) := m*g/b
def τ (m b : ℝ) := m/b
def speed (m g b t : ℝ) := W m g b * (1 - exp (-t / τ m b))
def way (m g b t : ℝ) := W m g b * (t - τ m b * (1 - exp (-t / τ m b)))

lemma constant {I : Set ℝ} (hi : Convex ℝ I) (h0 : 0 ∈ I) {f : ℝ → ℝ}
    (hd : ∀ t ∈ I, HasDerivWithinAt f 0 I t) (t : ℝ) (ht : t ∈ I) : f t = f 0 := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) hd (C := 0) (by simp) hi h0 ht
  simpa [sub_eq_zero] using h

theorem certificate {m g b : ℝ} (hm : 0 < m) (hg : 0 < g) (hb : 0 < b) :
    0 < W m g b ∧ τ m b = W m g b / g ∧
    speed m g b 0 = 0 ∧ way m g b 0 = 0 ∧
    (∀ t, HasDerivAt (speed m g b) ((m*g-b*speed m g b t)/m) t ∧
      HasDerivAt (way m g b) (speed m g b t) t) ∧
    Tendsto (speed m g b) atTop (𝓝 (W m g b)) ∧
    ∀ I : Set ℝ, Convex ℝ I → 0 ∈ I → ∀ v : ℝ → ℝ, v 0 = 0 →
      (∀ t ∈ I, HasDerivWithinAt v ((m*g-b*v t)/m) I t) →
      I.EqOn v (speed m g b) ∧ ∀ s : ℝ → ℝ, s 0 = 0 →
        (∀ t ∈ I, HasDerivWithinAt s (v t) I t) → I.EqOn s (way m g b) := by
  have hp : 0 < τ m b := by unfold τ; positivity
  have sol (t : ℝ) : HasDerivAt (speed m g b) ((m*g-b*speed m g b t)/m) t ∧
      HasDerivAt (way m g b) (speed m g b t) t := by
    have d := (((hasDerivAt_id' t).neg.div_const (τ m b)).exp.const_sub 1)
    constructor
    · convert d.const_mul (W m g b) using 1
      · rfl
      unfold speed W τ
      simp only [Pi.neg_apply]
      field_simp
      ring
    · convert ((hasDerivAt_id' t).sub (d.const_mul (τ m b))).const_mul (W m g b) using 1
      · rfl
      unfold speed
      simp only [Pi.neg_apply]
      field_simp
      <;> ring
  refine ⟨by unfold W; positivity, by unfold W τ; field_simp, by simp [speed],
    by simp [way], sol, ?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => exp (-t / τ m b)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot).atBot_div_const hp)
    simpa using!
      ((tendsto_const_nhds (x := (1:ℝ))).sub h).const_mul (W m g b)
  intro I hi h0 v hv dv
  have eq : I.EqOn v (speed m g b) := by
    let F := fun t => (v t - W m g b) * exp (t / τ m b)
    have hd (t) (ht : t ∈ I) : HasDerivWithinAt F 0 I t := by
      convert ((dv t ht).sub_const (W m g b)).mul
        (((hasDerivAt_id' t).div_const (τ m b)).exp.hasDerivWithinAt) using 1
      unfold W τ
      field_simp
      ring
    intro t ht
    have he := constant hi h0 hd t ht
    simp [F,hv] at he
    unfold speed
    rw [neg_div,exp_neg]
    field_simp
    linarith
  refine ⟨eq, ?_⟩
  intro s hs ds t ht
  have hd (u) (hu : u ∈ I) : HasDerivWithinAt (fun z => s z - way m g b z) 0 I u := by
    simpa [eq hu] using! (ds u hu).sub (sol u).2.hasDerivWithinAt
  simpa [hs,way,sub_eq_zero] using constant hi h0 hd t ht

end

end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Sticky
