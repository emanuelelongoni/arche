import Mathlib

open Set Metric Filter Topology
namespace Arche.Lessons.SeveralComplex.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- ana.several-complex.preparation.proof, step 1 up to the argument principle.
Choose an isolating disc and keep its entire boundary free of zeros. -/
theorem isolatingCircle {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (0, 0))
    {m : ℕ} (hm : 1 ≤ m) (ho : analyticOrderAt (fun w : ℂ => f (0,w)) 0 = m) :
    f (0,0) = 0 ∧ ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧
      (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ ρ → f (0,w) ≠ 0) ∧
      (∀ z : E, ‖z‖ < δ → ∀ w : ℂ, ‖w‖ = ρ → f (z,w) ≠ 0) ∧
      (∀ z : E, ‖z‖ < δ → ∀ w : ℂ, ‖w‖ ≤ ρ → AnalyticAt ℂ f (z,w)) := by
  refine ⟨apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun w : ℂ => f (0,w)) (z₀ := 0) ?_, ?_⟩
  · rw [ho]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have ha : AnalyticAt ℂ (fun w : ℂ => f (0,w)) 0 :=
    hf.comp (f := fun w : ℂ => ((0 : E), w)) (analyticAt_const.prod analyticAt_id)
  have hn := ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    rw [← analyticOrderAt_eq_top, ho]
    simp)
  have he : ∀ᶠ w : ℂ in 𝓝 0, w ≠ 0 → f (0,w) ≠ 0 :=
    eventually_nhdsWithin_iff.mp hn
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hf.eventually_analyticAt
  obtain ⟨ρ, hρ, hsmall⟩ := nhds_basis_closedBall.mem_iff.mp
    (he.and (eventually_mem_set.mpr (ball_mem_nhds (0 : ℂ) hr)))
  have split (w : ℂ) (hw : ‖w‖ ≤ ρ) : (w ≠ 0 → f (0,w) ≠ 0) ∧ ‖w‖ < r := by
    simpa [mem_ball, dist_zero_right] using hsmall (show w ∈ closedBall 0 ρ by
      simpa [mem_closedBall] using hw)
  have regular (z : E) (hz : ‖z‖ < r) (w : ℂ) (hw : ‖w‖ ≤ ρ) :
      AnalyticAt ℂ f (z,w) := by
    apply hball
    simpa [mem_closedBall, Prod.dist_eq, max_le_iff] using And.intro hz.le (split w hw).2.le
  let U := interior {p | f p ≠ 0}
  have sub : ({0} : Set E) ×ˢ sphere (0 : ℂ) ρ ⊆ U := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    change z = 0 at hz
    subst z
    have eq : ‖w‖ = ρ := by simpa [mem_sphere] using hw
    have hne := (split w eq.le).1 (norm_pos_iff.mp (eq.symm ▸ hρ : 0 < ‖w‖))
    exact mem_interior_iff_mem_nhds.mpr
      ((regular 0 (by simpa using hr) w eq.le).continuousAt.eventually_ne hne)
  obtain ⟨V,W,hV,_,h0,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (show IsOpen U from isOpen_interior) sub
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨ρ, min δ r, hρ, lt_min hδ hr, fun w hw h => (split w h).1 (norm_pos_iff.mp hw),
    ?_, fun z hz => regular z (lt_min_iff.mp hz).2⟩
  intro z hz w hw
  exact interior_subset (hVW (show (z,w) ∈ V ×ˢ W from
    ⟨hd (by simpa [mem_ball] using (lt_min_iff.mp hz).1),
     hW (by simpa [mem_sphere] using hw)⟩))

end Arche.Lessons.SeveralComplex.Preparation
