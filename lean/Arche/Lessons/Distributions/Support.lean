import Arche.Lessons.Distributions.Shared
import Mathlib.Geometry.Manifold.PartitionOfUnity
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
namespace Arche.Lessons.Distributions.Support

/-!
# The support of a distribution

There is a largest open set on which a distribution is `0`, as the definition of the support in
`ana.distributions.distribution` says. The proof uses a smooth partition of unity.
-/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E] {U : Opens E}

/-- `T` is `0` on `V ⊆ U` if `T(φ) = 0` for all test functions with support in `V`. -/
def Vanishes (T : Distr U) (V : Set E) : Prop := ∀ φ : Test U, tsupport φ ⊆ V → T φ = 0

/-- The union of all open sets `V ⊆ U` on which `T` is `0`. -/
def zeroSet (T : Distr U) : Set E := ⋃₀ {V | IsOpen V ∧ V ⊆ (U : Set E) ∧ Vanishes T V}

/-- The support of `T` is the complement in `U` of the largest open set on which `T` is `0`. -/
def support (T : Distr U) : Set E := U \ zeroSet T

/-- `T` is `0` on the union of the open sets on which it is `0`. So there is a largest such set. -/
theorem vanishes_zeroSet [FiniteDimensional ℝ E] (T : Distr U) : Vanishes T (zeroSet T) := by
  intro φ hφ
  let ι := {V : Set E // IsOpen V ∧ V ⊆ (U : Set E) ∧ Vanishes T V}
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) (isClosed_tsupport φ)
    (fun V : ι => V.1) (fun V => V.2.1) fun x hx => by
      obtain ⟨V, hV, hxV⟩ := hφ hx
      exact mem_iUnion.2 ⟨⟨V, hV⟩, hxV⟩
  have fin := f.locallyFinite.finite_nonempty_inter_compact φ.compact
  have hs (V : ι) : ContDiffOn ℝ ∞ (fun x => (f V x : ℂ)) U :=
    (Complex.ofRealCLM.contDiff.comp (f V).contMDiff.contDiff).contDiffOn
  have sum : φ = ∑ V ∈ fin.toFinset, mT _ (hs V) φ := by
    ext x
    rw [Test.sum_apply]
    simp only [mT_apply]
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport φ
    · have h1 := f.sum_eq_one hx
      rw [finsum_eq_sum_of_support_subset (s := fin.toFinset) _ fun V hV => by
        simpa using ⟨x, hV, hx⟩] at h1
      rw [← Complex.ofReal_sum, h1]; simp
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h0 : T φ = ∑ V ∈ fin.toFinset, T (mT _ (hs V) φ) := by
    conv_lhs => rw [sum]
    exact map_sum T.1 _ _
  rw [h0]
  refine Finset.sum_eq_zero fun V _ => V.2.2.2 _ ?_
  refine (closure_mono fun x hx => ?_).trans (hf V)
  intro h
  exact hx (by simp [mT_apply, h])

lemma zeroSet_open (T : Distr U) : IsOpen (zeroSet T) := isOpen_sUnion fun _ h => h.1

lemma subset_zeroSet {T : Distr U} {V : Set E} (hV : IsOpen V) (hU : V ⊆ (U : Set E))
    (h : Vanishes T V) : V ⊆ zeroSet T := subset_sUnion_of_mem ⟨hV, hU, h⟩

/-- The support is contained in a closed set `A` if and only if `T` is `0` on `U \ A`. -/
theorem support_subset_iff [FiniteDimensional ℝ E] {T : Distr U} {A : Set E} (hA : IsClosed A) :
    support T ⊆ A ↔ Vanishes T (U \ A) := by
  constructor
  · intro h φ hφ
    refine vanishes_zeroSet T φ fun x hx => ?_
    by_contra H
    exact (hφ hx).2 (h ⟨(hφ hx).1, H⟩)
  · intro h x hx
    by_contra H
    exact hx.2 (subset_zeroSet (U.isOpen.sdiff hA) sdiff_subset h ⟨hx.1, H⟩)

end Arche.Lessons.Distributions.Support
