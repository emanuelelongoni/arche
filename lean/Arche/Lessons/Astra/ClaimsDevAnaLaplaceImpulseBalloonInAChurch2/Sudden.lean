import Mathlib

open Set Real

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch2.Sudden

def Free (x v : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (v t) (Ici 0) t ∧
    HasDerivWithinAt v (-4*x t) (Ici 0) t

def Response (x : ℝ → ℂ) : Prop := x 0 = 0 ∧ ∃ v, v 0 = 1 ∧ Free x v

def S (t : ℝ) : ℂ := sin (2*t)
def C (t : ℝ) : ℂ := cos (2*t)

lemma ds (t : ℝ) : HasDerivAt S (2*C t) t := by
  apply ((hasDerivAt_id' t).const_mul 2).sin.ofReal_comp.congr_deriv
  simp [C,mul_comm]

lemma dc (t : ℝ) : HasDerivAt C (-2*S t) t := by
  apply ((hasDerivAt_id' t).const_mul 2).cos.ofReal_comp.congr_deriv
  simp [S,mul_comm]

-- Evolve the data at s through the remaining time t-s.
lemma motion {x v : ℝ → ℂ} (h : Free x v) {t : ℝ} (ht : 0 ≤ t) :
    x t = x 0 * C t + (v 0 / 2) * S t := by
  let F (s : ℝ) := x s * C (t-s) + (v s / 2) * S (t-s)
  have d (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt F 0 (Ici 0) s := by
    have a := (hasDerivAt_id' s).const_sub t
    have b := (dc (t-s)).scomp s a
    have c := (ds (t-s)).scomp s a
    have e := ((h s hs).1.mul b.hasDerivWithinAt).add
      (((h s hs).2.div_const 2).mul c.hasDerivWithinAt)
    apply e.congr_deriv
    simp
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := F) (f' := fun _ => (0 : ℂ)) ht
    (fun s hs => (d s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (d s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) intervalIntegrable_const
  have z := sub_eq_zero.mp (show F t - F 0 = 0 by simpa using eq.symm)
  simpa [F,C,S] using z

lemma start {x : ℝ → ℂ} (hx : Response x) {a : ℂ} (d : HasDerivAt x a 0) : a = 1 := by
  obtain ⟨_,v,init,hv⟩ := hx
  exact ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ d.hasDerivWithinAt (hv 0 le_rfl).1).trans init

theorem certificate :
    ¬ Response S ∧ Response (fun t => (1/2:ℂ) * S t) ∧ ¬ Response C ∧
    ¬ Response (fun t => 2*S t) ∧
    ∀ x, Response x → ∀ t : ℝ, 0 ≤ t → x t = (1/2:ℂ)*S t := by
  refine ⟨fun h => ?_, ⟨by simp [S], C, by simp [C], ?_⟩, fun h => ?_, fun h => ?_, ?_⟩
  · have := start h (ds 0)
    norm_num [C] at this
  · intro t _
    constructor
    · apply ((ds t).const_mul (1/2:ℂ)).hasDerivWithinAt.congr_deriv
      ring
    · apply (dc t).hasDerivWithinAt.congr_deriv
      ring
  · have := h.1
    simp [C] at this
  · have := start h ((ds 0).const_mul 2)
    norm_num [C] at this
  · rintro x ⟨hx,v,hv,h⟩ t ht
    rw [motion h ht, hx, hv, zero_mul, zero_add]

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch2.Sudden
