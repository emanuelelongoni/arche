import Mathlib
import Arche.Lessons.Haar.Mean
import Arche.Lessons.Haar.Orthogonality

/-! Two small bridges for the examples of compact groups: the Haar probability measure is the
certified mean, and a representation without a chosen norm becomes an object of the certificate
of top.haar.orthogonality. -/

noncomputable section
namespace Arche.Lessons.Haar.Shared
open MeasureTheory Measure Module Orthogonality
open scoped ComplexOrder

variable {G : Type} [Group G] [MetricSpace G]

section Mean
variable [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

omit [Group G] [IsTopologicalGroup G] in
lemma integrable (μ : Measure G) [IsFiniteMeasure μ] (f : C(G, ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral as a linear functional on the continuous functions. -/
def integral (μ : Measure G) [IsFiniteMeasure μ] : Mean.Z G →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x ∂μ
  map_add' f h := integral_add (integrable μ f) (integrable μ h)
  map_smul' c _ := integral_const_mul c _

/-- An integral of nonnegative values is nonnegative. -/
lemma nonneg {X : Type*} [MeasurableSpace X] (ν : Measure X) {f : X → ℂ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ ∫ x, f x ∂ν := by
  have e : f = fun x => (((f x).re : ℝ) : ℂ) := funext fun x => Complex.eq_re_of_ofReal_le (h x)
  rw [e, integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun x => (Complex.le_def.mp (h x)).1)

lemma good (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] : Mean.Good (integral μ) where
  unit := by simp [integral]
  pos f h := nonneg μ h
  left g f := integral_mul_left_eq_self (μ := μ) (fun x => f x) g

omit [MeasurableSpace G] [BorelSpace G] in
/-- The uniqueness in top.haar.mean. -/
lemma unique {I J : Mean.Z G →ₗ[ℂ] ℂ} (hI : Mean.Good I) (hJ : Mean.Good J) : I = J := by
  obtain ⟨K, -, h, -⟩ := (Mean.certificate (G := G)).1
  rw [h I hI, h J hJ]

end Mean

/-- Coordinates carry a norm to a finite-dimensional space. -/
abbrev normOf (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    NormedAddCommGroup V :=
  NormedAddCommGroup.induced V (Fin (finrank ℂ V) → ℂ) (finBasis ℂ V).equivFun.toLinearMap
    (finBasis ℂ V).equivFun.injective

/-- A representation whose coefficients are continuous, as an object of the certificate
of top.haar.orthogonality. The norm is irrelevant: all norms are equivalent. -/
def ofRep (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (r : G →* Module.End ℂ V) (cont : ∀ (l : V →ₗ[ℂ] ℂ) (v : V), Continuous fun g => l (r g v)) :
    Obj G :=
  letI : NormedAddCommGroup V := normOf V
  letI : NormedSpace ℂ V := NormedSpace.induced ℂ V (Fin (finrank ℂ V) → ℂ)
    (finBasis ℂ V).equivFun.toLinearMap
  { V := V
    r := { toFun := fun g => LinearMap.toContinuousLinearMap (r g)
           map_one' := by rw [map_one]; rfl
           map_mul' := fun x y => by rw [map_mul]; rfl }
    cont := by
      apply continuous_clm_apply.mpr
      intro v
      have ind : Topology.IsInducing (finBasis ℂ V).equivFun := ⟨rfl⟩
      rw [ind.continuous_iff]
      exact continuous_pi fun i => cont ((finBasis ℂ V).coord i) v }

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {r : G →* Module.End ℂ V} {cont : ∀ (l : V →ₗ[ℂ] ℂ) (v : V), Continuous fun g => l (r g v)}

lemma ofRep_char (g : G) : (ofRep V r cont).char g = LinearMap.trace ℂ V (r g) := rfl

lemma ofRep_irr : (ofRep V r cont).Irr ↔
    ∀ W : Submodule ℂ V, (∀ g, ∀ v ∈ W, r g v ∈ W) → W = ⊥ ∨ W = ⊤ := Iff.rfl

end Arche.Lessons.Haar.Shared
