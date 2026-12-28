import Mathlib
namespace Arche.Lessons.Astra.AnaPiecesComputation1.LayerBounds
open MeasureTheory Set
noncomputable section

abbrev μ := volume.restrict (Ioc (0:ℝ) 1)

structure Hzero (u : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval u 0 1
  left : u 0 = 0
  right : u 1 = 0
  finite : MemLp (deriv u) 2 μ

def slopeNorm (u : ℝ → ℝ) := Real.sqrt (∫ x, deriv u x ^ 2 ∂μ)
def form (ε : ℝ) (u v : ℝ → ℝ) :=
  ∫ x, ε * (deriv u x * deriv v x) + deriv u x * v x ∂μ

#check integral_mul_norm_le_Lp_mul_Lq
#check Real.HolderConjugate.two_two
#check Real.rpow_two
#check MemLp.integrable_mul
#check MemLp.integrable_mul_of_memLp
#check integral_mono_measure
#check intervalIntegral.integral_mono_interval
#check ContinuousOn.memLp_of_isCompact
#check MemLp.mono_measure
#check integral_mono_ae
#check Real.volume_Ioc
#check intervalIntegrable_iff_integrableOn_Ioc_of_le
