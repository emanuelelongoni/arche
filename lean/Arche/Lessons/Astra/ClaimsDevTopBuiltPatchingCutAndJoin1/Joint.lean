import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopBuiltPatchingCutAndJoin1.Joint
open Set Filter Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

noncomputable def join (f g : ℝ → Y) (w : Y) (x : ℝ) :=
  if x < 2 then f x else if 2 < x then g x else w

theorem certificate (f g : ℝ → Y) (u v : Y)
    (hf : ContinuousOn f (Iio 2)) (hg : ContinuousOn g (Ioi 2))
    (hu : Tendsto f (𝓝[<] 2) (𝓝 u)) (hv : Tendsto g (𝓝[>] 2) (𝓝 v)) :
    ((∃ w, Continuous (join f g w)) ↔ u = v) ∧
    (∀ w, Continuous (join f g w) ↔ u = v ∧ w = u) := by
  have exactValue (w : Y) : Continuous (join f g w) ↔ u = v ∧ w = u := by
    have l : EqOn f (join f g w) (Iio 2) := fun x hx => by
      simp [join, show x < 2 from hx]
    have r : EqOn g (join f g w) (Ioi 2) := fun x hx => by
      have h : 2 < x := hx
      simp [join, h, h.not_gt]
    have a := hu.congr' (l.eventuallyEq_nhdsWithin (a := (2 : ℝ)))
    have b := hv.congr' (r.eventuallyEq_nhdsWithin (a := (2 : ℝ)))
    have e : join f g w 2 = w := by simp [join]
    constructor
    · intro h
      obtain ⟨c,d⟩ := continuousAt_iff_continuous_left'_right'.mp (h.continuousAt (x := 2))
      have p := tendsto_nhds_unique a c
      exact ⟨p.trans (tendsto_nhds_unique b d).symm, e.symm.trans p.symm⟩
    · rintro ⟨rfl,rfl⟩
      apply continuous_iff_continuousAt.mpr
      intro x
      rcases lt_trichotomy x 2 with h|h|h
      · exact (hf.congr l.symm).continuousAt (isOpen_Iio.mem_nhds h)
      · subst x
        rw [continuousAt_iff_continuous_left'_right', ContinuousWithinAt, ContinuousWithinAt, e]
        exact ⟨a,b⟩
      · exact (hg.congr r.symm).continuousAt (isOpen_Ioi.mem_nhds h)
  exact ⟨⟨fun ⟨w,h⟩ => ((exactValue w).mp h).1, fun h => ⟨u,(exactValue u).mpr ⟨h,rfl⟩⟩⟩,
    exactValue⟩
end Arche.Lessons.Astra.ClaimsDevTopBuiltPatchingCutAndJoin1.Joint
