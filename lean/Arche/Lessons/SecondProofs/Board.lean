import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Tactic
noncomputable section
namespace Arche.Lessons.SecondProofs.Board
open Set Topology

/-- The closed unit disc in the plane. -/
abbrev Disc := {z : ℂ // ‖z‖ ≤ 1}
/-- The interval `[-1,1]`. -/
abbrev J := Icc (-1 : ℝ) 1

/-- The square `[-1,1]²` as a subset of the plane. -/
def square : Set ℂ := Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1

lemma mem_square {z : ℂ} : z ∈ square ↔ z.re ∈ J ∧ z.im ∈ J := Iff.rfl

/-- Coordinates of the points of the square. -/
def coordinates : square ≃ₜ J × J where
  toFun z := (⟨z.1.re, z.2.1⟩, ⟨z.1.im, z.2.2⟩)
  invFun p := ⟨⟨p.1, p.2⟩, p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : J × J => ((p.1 : ℝ), (p.2 : ℝ))) (by fun_prop)

/-- The disc and the square `[-1,1]²` are homeomorphic: every ray from the centre is stretched
linearly until the circle becomes the boundary of the square. -/
def stretch : Disc ≃ₜ J × J := by
  have hc : Convex ℝ square :=
    ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.imLm)
  have hk : IsCompact square := isCompact_Icc.reProdIm isCompact_Icc
  have hn : square ∈ 𝓝 0 := by
    rw [mem_nhds_iff]
    refine ⟨Ioo (-1) 1 ×ℂ Ioo (-1) 1, fun z hz => ⟨Ioo_subset_Icc_self hz.1,
      Ioo_subset_Icc_self hz.2⟩, isOpen_Ioo.reProdIm isOpen_Ioo, ?_⟩
    simp [Complex.mem_reProdIm]
  let D := Metric.closedBall (0 : ℂ) 1
  have dc := convex_closedBall (0 : ℂ) (1 : ℝ)
  have dn := Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one
  have db := NormedSpace.isVonNBounded_of_isBounded ℝ
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1))
  have sb := NormedSpace.isVonNBounded_of_isBounded ℝ hk.isBounded
  let g := gaugeRescaleHomeomorph D square dc dn db hc hn sb
  have im : g '' D = square := by
    simpa only [Metric.isClosed_closedBall.closure_eq, hk.isClosed.closure_eq] using
      image_gaugeRescaleHomeomorph_closure dc dn db hc hn sb
  exact (Homeomorph.setCongr (show {z : ℂ | ‖z‖ ≤ 1} = D by ext; simp [D])).trans
    ((g.image D).trans ((Homeomorph.setCongr im).trans coordinates))

/-- A fixed point of `h ∘ f ∘ h⁻¹` gives a fixed point of `f`. -/
lemma transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (H : ∀ f : Y → Y, Continuous f → ∃ y, f y = y) (f : X → X) (hf : Continuous f) :
    ∃ x, f x = x := by
  obtain ⟨y, hy⟩ := H (fun y => h (f (h.symm y))) (by fun_prop)
  exact ⟨h.symm y, h.injective (hy.trans (h.apply_symm_apply y).symm)⟩

end Arche.Lessons.SecondProofs.Board
