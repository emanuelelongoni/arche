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
  let d : ℤ := -(p:ℤ)
  let _ : Fact (¬ IsSquare d) := ⟨negative h⟩
  IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0))

/-- The embedding of this maximal order into ℂ has image ℤ[ω]. -/
theorem order_pid_iff (h : PrimeData p) : ClassOne p h ↔ IsPrincipalIdealRing (ints p) := by
  let d : ℤ := -(p:ℤ)
  let _ : Fact (¬ IsSquare d) := ⟨negative h⟩
  let K := QuadraticAlgebra ℚ (d:ℚ) 0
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
    change QuadraticAlgebra.complexEmbedding hd (algebraMap (𝓞 K) K (e.symm z)) = _
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap]
    refine H.trans ?_
    simp [om,delta,d]
  have hf (x : 𝓞 K) : f x ∈ ints p := by
    obtain ⟨z,rfl⟩ := e.symm.surjective x
    exact (coeffs h).mpr ⟨z.re,z.im,val z⟩
  let g : 𝓞 K →+* ints p := f.codRestrict (ints p) hf
  have hi : Injective g := by
    intro x y he
    have hxy : f x = f y := congrArg Subtype.val he
    exact (IsFractionRing.injective (𝓞 K) K) ((QuadraticAlgebra.complexEmbedding hd).injective hxy)
  have ho : Surjective g := by
    intro x
    obtain ⟨a,b,he⟩ := (coeffs h).mp x.property
    exact ⟨e.symm ⟨a,b⟩,Subtype.ext ((val ⟨a,b⟩).trans he.symm)⟩
  let i := RingEquiv.ofBijective g ⟨hi,ho⟩
  change IsPrincipalIdealRing (𝓞 K) ↔ _
  constructor
  · intro hI
    exact IsPrincipalIdealRing.of_surjective i i.surjective
  · intro hI
    exact IsPrincipalIdealRing.of_surjective i.symm i.symm.surjective
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.FullOrder

