import Arche.Lessons.Astra.AnaEndsTwoEnds2.Shared

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisParseval
open Filter Shared MeasureTheory Set
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section

abbrev H (P : Coeff) := Lp ℂ 2 (volume.restrict P.I)
def coeff (P : Coeff) (w : ℝ → ℝ) (U : ℕ → ℝ → ℝ) (f : F) (n : ℕ) :=
  ∫ x in P.a..P.b, (w x : ℂ)*f x*U n x
def wt (w : ℝ → ℝ) (f : F) (x : ℝ) := (Real.sqrt (w x):ℂ)*f x
variable {P : Coeff} {w : ℝ → ℝ} {U : ℕ → ℝ → ℝ} {f g : F}

#check HilbertBasis.hasSum_repr
#check HilbertBasis.repr_apply_apply
#check HilbertBasis.hasSum_inner_mul_inner
#check HilbertBasis.hasSum_inner_sq
#check HilbertBasis.hasSum_norm_sq
#check Lp.coeFn_finsetSum
#check Lp.coeFn_smul
#check Lp.coeFn_sub
#check L2.inner_def
#check RCLike.inner_apply
#check MeasureTheory.eqOn_Icc_of_ae_eq
#check ContinuousOn.aestronglyMeasurable
#check ContinuousOn.integrableOn_Icc
#check HasSum.re
#check Complex.hasSum_ofReal
#check integral_complex_ofReal
#check integral_re
#check tendstoInMeasure_of_tendsto_Lp
#check Filter.eventually_countable_forall
#check ae_all_iff
#check TendstoUniformlyOn.tendsto_at
#check ContinuousOn.sqrt
#check memLp_two_iff_integrable_sq_norm
#check Complex.ofRealCLM
