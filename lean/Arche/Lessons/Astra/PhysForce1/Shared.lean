import Arche.Lessons.Astra.PhysForce1.Energy
import Arche.Lessons.Mechanics.Global

open Real Set Filter Metric Arche.Lessons.Mechanics
open scoped Topology
noncomputable section
namespace Arche.Lessons.Astra.PhysForce1.Shared

variable {a b m w : ℝ} {J : Set ℝ} {V : ℝ → ℝ}

/-- Cut off outside a neighbourhood of the two relevant endpoints. -/
lemma cutoff (op : IsOpen J) (co : Convex ℝ J) (ca : a ∈ J) (cb : b ∈ J)
    (lt : a < b) (smooth : ContDiffOn ℝ 2 V J) :
    ∃ U : ℝ → ℝ, ContDiff ℝ 2 U ∧ (∃ M, ∀ x, -M ≤ U x) ∧
      ∀ x ∈ Icc a b, U =ᶠ[𝓝 x] V := by
  obtain ⟨l,_,⟨hl,ha⟩,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds ca)
  obtain ⟨l,hl',hl⟩ := exists_between hl
  have lJ := H (show l ∈ Ioo _ _ from ⟨hl',hl.trans ha⟩)
  obtain ⟨_,r,⟨hb,hr⟩,G⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds cb)
  obtain ⟨r,hr,hr'⟩ := exists_between hr
  have rJ := G (show r ∈ Ioo _ _ from ⟨hb.trans hr,hr'⟩)
  let c := (a+b)/2
  let δ := min (a-l) (r-b)
  have pd : 0 < δ := lt_min (by linarith) (by linarith)
  let B : ContDiffBump c := ⟨(b-a)/2+δ/2,(b-a)/2+δ,by linarith,by linarith⟩
  let U := fun x => B x * V x
  have inside : closedBall c B.rOut ⊆ J := by
    intro x hx
    rw [mem_closedBall,Real.dist_eq,abs_le] at hx
    change -((b-a)/2+δ) ≤ x-(a+b)/2 ∧ x-(a+b)/2 ≤ (b-a)/2+δ at hx
    exact co.ordConnected.out lJ rJ (show x ∈ Icc l r from
      ⟨by linarith [show δ ≤ a-l from min_le_left _ _],
       by linarith [show δ ≤ r-b from min_le_right _ _]⟩)
  have cd : ContDiff ℝ 2 U := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ closedBall c B.rOut
    · exact B.contDiffAt.mul (smooth.contDiffAt (op.mem_nhds (inside h)))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with z hz
      have hh : B.rOut ≤ dist z c := le_of_not_ge (fun e => hz (mem_closedBall.mpr e))
      simp [U,B.zero_of_le_dist hh]
  obtain ⟨M,hM⟩ := (isCompact_closedBall c B.rOut).exists_bound_of_continuousOn cd.continuous.continuousOn
  refine ⟨U,cd,⟨|M|,fun x => ?_⟩,?_⟩
  · by_cases h : x ∈ closedBall c B.rOut
    · exact (abs_le.mp (le_trans (hM x h) (le_abs_self M))).1
    · simp [U,B.zero_of_le_dist (le_of_not_ge (fun e => h (mem_closedBall.mpr e)))]
  · rintro x ⟨h,k⟩
    have mem : x ∈ ball c B.rIn := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      change -((b-a)/2+δ/2) < x-(a+b)/2 ∧ x-(a+b)/2 < (b-a)/2+δ/2
      constructor <;> linarith
    filter_upwards [B.eventuallyEq_one_of_mem_ball mem] with z hz
    simp [U,hz]

end Arche.Lessons.Astra.PhysForce1.Shared
