import Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.Powers
import Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.NullPairs
import Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.Plane

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.Iteration
open Filter Topology MeasureTheory
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma pair (b : Module.Basis ι ℂ E) (i j : ι) (ij : i ≠ j) :
    LinearIndependent ℂ ![b i,b j] := by
  have h : Function.Injective ![i,j] := by
    intro a c
    fin_cases a <;> fin_cases c <;> simp [ij,Ne.symm ij]
  have e : ![b i,b j] = b ∘ ![i,j] := by funext a; fin_cases a <;> rfl
  rw [e]
  exact b.linearIndependent.comp _ h

lemma dimPair {x y : E} (h : LinearIndependent ℂ ![x,y]) :
    Module.finrank ℂ (Submodule.span ℂ {x,y}) = 2 := by
  have e : Set.range ![x,y] = {x,y} := by
    ext a
    simp [or_comm]
  rw [← e, finrank_span_eq_card h]
  simp

variable [Fintype ι] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

theorem certificate (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℂ E) (i j : ι) (ij : i ≠ j)
    (A : E →ₗ[ℂ] E) (l : ι → ℂ) (eig : ∀ a, A (b a) = l a • b a)
    (nz : ∀ a, l a ≠ 0) (gap : ‖l j‖ < ‖l i‖)
    (rest : ∀ a, a ≠ i → a ≠ j → ‖l a‖ < ‖l j‖) :
    (∀ x y, b.repr x i * b.repr y j - b.repr y i * b.repr x j ≠ 0 →
      (∀ᶠ k : ℕ in atTop, Module.finrank ℂ (Submodule.span ℂ {(A^k) x,(A^k) y}) = 2) ∧
      Tendsto (fun k : ℕ => (Submodule.span ℂ {(A^k) x,(A^k) y}).starProjection) atTop
        (𝓝 (Submodule.span ℂ {b i,b j}).starProjection)) ∧
    μ.prod μ {p : E × E | b.repr p.1 i * b.repr p.2 j - b.repr p.2 i * b.repr p.1 j = 0} = 0 := by
  refine ⟨?_, NullPairs.null_pairs μ b ij⟩
  intro x y h
  obtain ⟨u,v,hu,hv,hs⟩ := Powers.powers b i j ij A l eig nz gap rest x y h
  obtain ⟨hd,hp⟩ := Plane.converge (K := ℂ) hu hv (pair b i j ij)
  constructor
  · filter_upwards [hd] with k hk
    rw [← hs k]
    exact dimPair hk
  · exact hp.congr' (Filter.Eventually.of_forall fun k => by dsimp only; rw [hs k])

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.Iteration
