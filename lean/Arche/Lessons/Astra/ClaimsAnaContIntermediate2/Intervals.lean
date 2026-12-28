import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsAnaContIntermediate2.Intervals

noncomputable section

open Set Filter Topology

variable {a b c : ℝ} {f : ℝ → ℝ}

/-- The two closed level sets attain their respective extremal points.
A strict inequality there would allow us to move farther. -/
theorem greatest (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (ha : f a ≤ c) (hb : c ≤ f b) :
    IsGreatest {x ∈ Icc a b | f x = c} (sSup {x ∈ Icc a b | f x ≤ c}) ∧
    IsLeast {x ∈ Icc a b | f x = c} (sInf {x ∈ Icc a b | c ≤ f x}) := by
  let S := {x ∈ Icc a b | f x ≤ c}
  let T := {x ∈ Icc a b | c ≤ f x}
  have cs : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ct : IsClosed T := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have bs : BddAbove S := ⟨b,fun _ h => h.1.2⟩
  have bt : BddBelow T := ⟨a,fun _ h => h.1.1⟩
  have hs := cs.csSup_mem ⟨a,⟨le_rfl,hab.le⟩,ha⟩ bs
  have ht := ct.csInf_mem ⟨b,⟨hab.le,le_rfl⟩,hb⟩ bt
  refine ⟨⟨⟨hs.1,le_antisymm hs.2 ?_⟩,fun x hx => le_csSup bs ⟨hx.1,hx.2.le⟩⟩,
    ⟨⟨ht.1,le_antisymm ?_ ht.2⟩,fun x hx => csInf_le bt ⟨hx.1,hx.2.ge⟩⟩⟩
  · by_contra! h
    have sb := hs.1.2.lt_of_ne (by intro e; rw [e] at h; exact h.not_ge hb)
    obtain ⟨δ,p,d⟩ := Metric.continuousWithinAt_iff.mp (hf _ hs.1) (c-f (sSup S)) (by linarith)
    obtain ⟨y,sy,yb⟩ := exists_between (lt_min sb (show sSup S < sSup S + δ by linarith))
    rw [lt_min_iff] at yb
    have yi : y ∈ Icc a b := ⟨hs.1.1.trans sy.le,yb.1.le⟩
    have e := d yi (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at e
    exact sy.not_ge (le_csSup bs ⟨yi, by linarith⟩)
  · by_contra! h
    have at' := ht.1.1.lt_of_ne (by intro e; rw [← e] at h; exact h.not_ge ha)
    obtain ⟨δ,p,d⟩ := Metric.continuousWithinAt_iff.mp (hf _ ht.1) (f (sInf T)-c) (by linarith)
    obtain ⟨y,ay,yt⟩ := exists_between (max_lt at' (show sInf T - δ < sInf T by linarith))
    rw [max_lt_iff] at ay
    have yi : y ∈ Icc a b := ⟨ay.1.le,yt.le.trans ht.1.2⟩
    have e := d yi (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at e
    exact yt.not_ge (csInf_le bt ⟨yi,by linarith⟩)

end
end Arche.Lessons.Astra.ClaimsAnaContIntermediate2.Intervals

