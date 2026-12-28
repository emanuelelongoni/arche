import Mathlib
namespace Arche.Lessons.Astra.ClaimsNearest1.Kaczmarz
open scoped RealInnerProductSpace Topology
open Filter
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def step (a : E) (b : ℝ) (x : E) : E :=
  x + ((b - ⟪a,x⟫) / ⟪a,a⟫) • a

lemma hits {a : E} (ha : a ≠ 0) (b : ℝ) (x : E) : ⟪a,step a b x⟫ = b := by
  rw [step, inner_add_right, real_inner_smul_right, div_mul_cancel₀ _
    (real_inner_self_pos.mpr ha).ne']
  ring

theorem closer {a z : E} {b : ℝ} (ha : a ≠ 0) (hz : ⟪a,z⟫ = b) (x : E) :
    ‖z - step a b x‖^2 = ‖z - x‖^2 - ‖step a b x - x‖^2 := by
  let y := step a b x
  have h : ⟪y-x,z-y⟫ = 0 := by
    rw [show y-x = ((b - ⟪a,x⟫) / ⟪a,a⟫) • a by unfold y step; abel, real_inner_smul_left,
      inner_sub_right, hz, hits ha, sub_self, mul_zero]
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y-x) (z-y) h
  rw [show y-x+(z-y) = z-x by abel] at e
  change ‖z-y‖^2 = ‖z-x‖^2 - ‖y-x‖^2
  linarith

#check tendsto_iff_tendsto_subseq_of_antitone
#check tendsto_iff_norm_sub_tendsto_zero
#check tendsto_iff_dist_tendsto_zero
#check IsCompact.tendsto_subseq
#check tendsto_nat_add_atTop_iff
#check tendsto_atTop_mono
#check Filter.Tendsto.inner
#check Filter.Tendsto.sqrt
