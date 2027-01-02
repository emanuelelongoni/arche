import Arche.Lessons.Sparse.RangeFinderRows
import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox1.Sampling
open Matrix Module WithLp Filter MeasureTheory ProbabilityTheory Set
open Arche.Lessons.Sparse.RangeFinderRows

variable {m n k : ℕ}

/-- At each step the next sample must avoid the inverse image of the earlier span. -/
theorem samples (A : Matrix (Fin m) (Fin n) ℝ) (hk : k ≤ A.rank) :
    ∀ᵐ g ∂Measure.pi (fun _ : Fin k => gauss (Fin n)),
      LinearIndependent ℝ fun i => A.mulVecLin (g i) := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => linearIndependent_empty_type
  | succ k ih =>
    let T : Set ((Fin k → Fin n → ℝ) × (Fin n → ℝ)) :=
      {p | LinearIndependent ℝ fun i => A.mulVecLin ((Fin.snoc p.1 p.2 : Fin (k+1) → Fin n → ℝ) i)}
    have hT : MeasurableSet T := by
      have c : Continuous fun p : (Fin k → Fin n → ℝ) × (Fin n → ℝ) =>
          (Fin.snoc p.1 p.2 : Fin (k+1) → Fin n → ℝ) :=
        Continuous.finSnoc (A := fun _ => Fin n → ℝ) continuous_fst continuous_snd
      have d : Continuous fun p : (Fin k → Fin n → ℝ) × (Fin n → ℝ) =>
          fun i => A.mulVecLin ((Fin.snoc p.1 p.2 : Fin (k+1) → Fin n → ℝ) i) :=
        continuous_pi fun i => A.mulVecLin.continuous_of_finiteDimensional.comp
          ((continuous_apply i).comp c)
      exact (isOpen_setOfPred_linearIndependent.preimage d).measurableSet
    have key : ∀ᵐ p ∂(Measure.pi fun _ : Fin k => gauss (Fin n)).prod (gauss (Fin n)), p ∈ T := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem hT]
      filter_upwards [ih (by omega)] with h hh
      let E := Submodule.span ℝ (Set.range fun j => A.mulVecLin (h j))
      let B := A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
      have ne : E.comap B ≠ ⊤ := by
        intro he
        have sub : A.mulVecLin.range ≤ E := by
          rintro _ ⟨v,rfl⟩
          have hv : toLp 2 v ∈ E.comap B := by rw [he]; trivial
          exact hv
        have le := Submodule.finrank_mono sub
        rw [Matrix.finrank_range_mulVecLin, show finrank ℝ E = k by
          unfold E; rw [finrank_span_eq_card hh, Fintype.card_fin]] at le
        omega
      have dim : finrank ℝ (E.comap B) < n := by simpa using Submodule.finrank_lt ne
      filter_upwards [proper_null _ dim] with x hx
      have avoid : A.mulVecLin x ∉ E := hx
      change LinearIndependent ℝ _
      rw [linearIndependent_finSucc']
      have e : (Fin.init fun i => A.mulVecLin ((Fin.snoc h x : Fin (k+1) → Fin n → ℝ) i)) =
          fun j => A.mulVecLin (h j) := by
        ext1 j
        simp [Fin.init]
      rw [e]
      exact ⟨hh, by simpa [E] using avoid⟩
    filter_upwards [(split_row (gauss (Fin n)) (Fin.last k)).quasiMeasurePreserving.ae key] with g hg
    have e : (Fin.snoc (fun j => g ((Fin.last k).succAbove j)) (g (Fin.last k)) :
        Fin (k+1) → Fin n → ℝ) = g := by
      ext1 j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    simpa only [T, mem_ofPred_eq, e] using hg

theorem certificate (A : Matrix (Fin m) (Fin n) ℝ) (hk : A.rank = k) :
    (∀ᵐ g ∂Measure.pi (fun _ : Fin k => gauss (Fin n)),
      LinearIndependent ℝ fun i => A *ᵥ g i) ∧
    (∀ (ι : Type) (v : ι → Fin n → ℝ), Submodule.span ℝ (Set.range v) ≠ ⊤ →
      ∃ D : Matrix (Fin n) (Fin n) ℝ, D ≠ 0 ∧ ∀ i, D *ᵥ v i = 0) := by
  refine ⟨samples A hk.ge, ?_⟩
  intro ι v hv
  obtain ⟨f, hf, sub⟩ := (Submodule.span ℝ (Set.range v)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hv)
  have pos : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    exact hf (Subsingleton.elim _ _)
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun _ => f
  refine ⟨B.toMatrix', ?_, fun i => ?_⟩
  · intro h
    apply hf
    apply LinearMap.ext
    intro x
    have b : B x = 0 := by rw [← LinearMap.toMatrix'_mulVec, h, zero_mulVec]
    exact congrFun b ⟨0,pos⟩
  · rw [LinearMap.toMatrix'_mulVec]
    ext j
    exact sub (Submodule.subset_span (Set.mem_range_self i))

end Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox1.Sampling

