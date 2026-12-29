import Mathlib
import Arche.Lessons.Astra.AnaPiecesComputation4.Maximum

open Complex InnerProductSpace Laplacian
noncomputable section
namespace Arche.Lessons.Astra.AnaPiecesComputation4.Particular

/-- Coordinates have been doubled from the unit square. -/
def Poisson (u : ℂ → ℝ) : Prop :=
  ∀ z ∈ Maximum.inside, ContDiffAt ℝ 2 u z ∧ (Δ u) z = -1/4

lemma quadratic (z : ℂ) : (Δ (fun w : ℂ => ‖w‖ ^ 2)) z = 4 := by
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := 2 • innerSL ℝ
  have he : fderiv ℝ (fun w : ℂ => ‖w‖ ^ 2) = L := by
    funext w
    exact (hasStrictFDerivAt_norm_sq w).hasFDerivAt.fderiv
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, he, L.fderiv]
  norm_num [L]
  change 2 * inner ℝ (1:ℂ) 1 + 2 * inner ℝ I I = 4
  norm_num [real_inner_self_eq_norm_sq]

def correction (z : ℂ) := (normSq z - 1)/16

lemma smooth (z : ℂ) : ContDiffAt ℝ 2 correction z := by
  unfold correction
  simp only [normSq_eq_norm_sq]
  exact ((contDiff_norm_sq ℝ).contDiffAt.sub contDiffAt_const).div_const _

lemma quarter (z : ℂ) : Δ correction z = 1/4 := by
  let f (z : ℂ) := ‖z‖^2
  let g (_ : ℂ) := (1:ℝ)
  have hf : ContDiffAt ℝ 2 f z := (contDiff_norm_sq ℝ).contDiffAt
  have hg : ContDiffAt ℝ 2 g z := contDiffAt_const
  have eq : correction = (16:ℝ)⁻¹ • (f - g) := by
    funext w
    simp [correction, normSq_eq_norm_sq, f, g, div_eq_mul_inv, mul_comm]
  have hs : ContDiffAt ℝ 2 (f - g) z := hf.sub hg
  rw [eq, laplacian_smul _ hs, hf.laplacian_sub hg]
  simp [f, g, quadratic]
  norm_num

theorem reduce (u : ℂ → ℝ) (hu : Poisson u) :
    HarmonicOnNhd (fun z : ℂ => u z + (normSq z - 1)/16) Maximum.inside := by
  have ho : IsOpen Maximum.inside := (isOpen_lt continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_im.abs continuous_const)
  intro z hz
  refine ⟨(hu z hz).1.add (smooth z), ?_⟩
  filter_upwards [ho.mem_nhds hz] with w hw
  change Δ (u + correction) w = 0
  rw [(hu w hw).1.laplacian_add (smooth w), quarter, (hu w hw).2]
  norm_num

end Arche.Lessons.Astra.AnaPiecesComputation4.Particular
