import Arche.Lessons.Astra.PhysForce1.Shared

open Set Real Filter
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough2.Valleys
open Arche.Lessons.Astra.PhysForce1

variable {m a b c : ℝ} {V : ℝ → ℝ}

/-- Any continuous trajectory with this energy stays entirely on one side.
The speed is fixed even if the direction is unknown. -/
lemma trapped (hm : 0 < m) (hb : V b = 5)
    {I : Set ℝ} (hi : IsPreconnected I) {x v : ℝ → ℝ} (hx : ContinuousOn x I)
    (he : ∀ t ∈ I, m/2 * v t^2 + V (x t) = 3) :
    ((∀ t ∈ I, x t < b) ∨ (∀ t ∈ I, b < x t)) ∧
    (∀ t ∈ I, |v t| = √(2/m*(3-V (x t)))) := by
  constructor
  · by_contra! h
    obtain ⟨⟨t,ht,et⟩,⟨s,hs,es⟩⟩ := h
    obtain ⟨r,hr,e⟩ := hi.intermediate_value hs ht hx ⟨es,et⟩
    have f := he r hr
    rw [e,hb] at f
    linarith [show 0 ≤ m/2 * v r^2 by positivity]
  · intro t ht
    rw [← he t ht,add_sub_cancel_right,← mul_assoc,
      show 2/m*(m/2) = 1 by field_simp,one_mul,sqrt_sq_eq_abs]

def Possible (m : ℝ) (V : ℝ → ℝ) (p w : ℝ) : Prop :=
  ∃ x v, Shared.Path m V x v ∧ x 0 = p ∧ v 0 = w ∧
    ∀ t, m/2 * v t^2 + V (x t) = 3

def Both (m : ℝ) (V : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ w > 0, Possible m V p w ∧ Possible m V p (-w)

lemma both (hm : 0 < m) (cv : ContDiff ℝ 2 V)
    (rise : Tendsto V (Bornology.cobounded ℝ) atTop)
    (p : ℝ) (hp : V p < 3) : Both m V p := by
  obtain ⟨q,hq⟩ := cv.continuous.exists_forall_le_of_isBounded p (by
    rw [Bornology.isBounded_def]
    exact (rise.eventually (eventually_gt_atTop (V p))).mono fun _ h => h.not_ge)
  have bound : ∃ M, ∀ y, -M ≤ V y := ⟨-V q,by simpa using hq⟩
  have possible (w : ℝ) (hw : w^2 = 2/m * (3-V p)) : Possible m V p w := by
    obtain ⟨x,v,h,hx,hv⟩ := Shared.global hm cv bound p w
    refine ⟨x,v,h,hx,hv,fun t => ?_⟩
    rw [h.energy hm cv t,hx,hv,hw,← mul_assoc,
      show m/2*(2/m) = 1 by field_simp, one_mul,sub_add_cancel]
  have pos : 0 < 2/m * (3-V p) := mul_pos (by positivity) (sub_pos.mpr hp)
  exact ⟨_,sqrt_pos.mpr pos,possible _ (sq_sqrt pos.le),
    possible _ ((neg_sq _).trans (sq_sqrt pos.le))⟩

theorem certificate (hm : 0 < m) (cv : ContDiff ℝ 2 V)
    (rise : Tendsto V (Bornology.cobounded ℝ) atTop)
    (hab : a < b) (hbc : b < c) (ha : V a < 3) (hc : V c < 3) (hb : V b = 5) :
    (∀ (I : Set ℝ) (x v : ℝ → ℝ), IsPreconnected I → ContinuousOn x I →
      (∀ t ∈ I, m/2 * v t^2 + V (x t) = 3) →
      ((∀ t ∈ I, x t < b) ∨ (∀ t ∈ I, b < x t)) ∧
      (∀ t ∈ I, |v t| = √(2/m*(3-V (x t))))) ∧
    (∃ p < b, Both m V p) ∧ (∃ p > b, Both m V p) ∧
    (∀ p, V p < 3 → Both m V p) :=
  ⟨fun _ _ _ hi hx he => trapped hm hb hi hx he,
    ⟨a,hab,both hm cv rise a ha⟩, ⟨c,hbc,both hm cv rise c hc⟩,both hm cv rise⟩

end Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough2.Valleys
