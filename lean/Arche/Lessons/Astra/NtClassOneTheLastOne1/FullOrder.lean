import Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
import TauCeti.NumberTheory.NumberField.Quadratic.Model

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.FullOrder
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open NumberField

variable {p : ℕ}

lemma negative (h : PrimeData p) : ¬ IsSquare (-(p:ℤ)) := by
  intro hh
  have := hh.nonneg
  have := h.prime.pos
  omega

/-- K in the basis (1, √(-p)), and the unmodified hypothesis that the
full ring of integers of K is a principal ideal ring. -/
def ClassOne (p : ℕ) (h : PrimeData p) : Prop :=
  letI : Fact (¬ IsSquare (-(p:ℤ))) := ⟨negative h⟩
  IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ ((-(p:ℤ)) : ℚ) 0))

/-- The embedding of this maximal order into ℂ has image ℤ[ω]. -/
theorem order_pid (h : PrimeData p) (hc : ClassOne p h) : IsPrincipalIdealRing (ints p) := by
  let d : ℤ := -(p:ℤ)
  letI : Fact (¬ IsSquare d) := ⟨negative h⟩
  let K := QuadraticAlgebra ℚ (d:ℚ) 0
  let _ : IsPrincipalIdealRing (𝓞 K) := hc
  have hs : Squarefree d := by
    exact Squarefree.squarefree_of_dvd (by unfold d; simp : d ∣ (p:ℤ))
      (Int.squarefree_natCast.mpr h.prime.squarefree)
  have hm : d % 4 = 1 := by have := h.mod; unfold d; omega
  have hd : (d:ℚ) ≤ 0 := by unfold d; simp
  let e := QuadraticAlgebra.ringOfIntegersEquivHalf hs hm
  let f : 𝓞 K →+* ℂ := (QuadraticAlgebra.complexEmbedding hd).toRingHom.comp
    (algebraMap (𝓞 K) K)
  have val (z : QuadraticAlgebra ℤ ((d-1)/4) 1) :
      f (e.symm z) = z.re + z.im * om p := by
    have H := QuadraticAlgebra.complexEmbedding_ringOfIntegersEquivHalf_symm hs hm hd z
    simpa [f,e,K,om,delta,d,← NumberField.RingOfIntegers.coe_eq_algebraMap] using H
  have hf (x : 𝓞 K) : f x ∈ ints p := by
    obtain ⟨z,rfl⟩ := e.symm.surjective x
    exact (coeffs h).mpr ⟨z.re,z.im,val z⟩
  refine IsPrincipalIdealRing.of_surjective (f.codRestrict (ints p) hf) ?_
  intro x
  obtain ⟨a,b,he⟩ := (coeffs h).mp x.property
  exact ⟨e.symm ⟨a,b⟩,Subtype.ext ((val ⟨a,b⟩).trans he.symm)⟩
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.FullOrder

