import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.NullPairs

open MeasureTheory

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma zero_set (μ : Measure E) [μ.IsAddHaarMeasure] (f : E →ₗ[ℂ] ℂ) (v : E)
    (h : f v ≠ 0) : μ {x | f x = 0} = 0 := by
  let := InnerProductSpace.rclikeToReal ℂ E
  let := FiniteDimensional.trans ℝ ℂ E
  apply Measure.addHaar_submodule μ ((LinearMap.ker f).restrictScalars ℝ)
  intro e
  have hv := Submodule.eq_top_iff'.mp e v
  exact h hv

theorem null_pairs (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℂ E)
    {i j : ι} (hij : i ≠ j) :
    μ.prod μ {p : E × E | b.repr p.1 i * b.repr p.2 j - b.repr p.2 i * b.repr p.1 j = 0} = 0 := by
  classical
  have ci := (b.coord i).continuous_of_finiteDimensional
  have cj := (b.coord j).continuous_of_finiteDimensional
  have hs : MeasurableSet {p : E × E | b.repr p.1 i * b.repr p.2 j -
      b.repr p.2 i * b.repr p.1 j = 0} :=
    (isClosed_eq (((ci.comp continuous_fst).mul (cj.comp continuous_snd)).sub
      ((ci.comp continuous_snd).mul (cj.comp continuous_fst))) continuous_const).measurableSet
  rw [Measure.measure_prod_null hs]
  have h : ∀ᵐ x ∂μ, b.repr x i ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact zero_set μ (b.coord i) (b i) (by simp)
  filter_upwards [h] with x hx
  let f := b.repr x i • b.coord j - b.repr x j • b.coord i
  have ne : f (b j) ≠ 0 := by simp [f, hij,hx]
  convert zero_set μ f (b j) ne using 2
  ext y
  change _ * _ - _ * _ = (0 : ℂ) ↔ f y = 0
  simp only [f,LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,Module.Basis.coord_apply]
  rw [mul_comm (b.repr y i)]

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.NullPairs
