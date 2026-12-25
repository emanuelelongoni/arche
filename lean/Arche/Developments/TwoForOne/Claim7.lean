import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic

set_option autoImplicit false

namespace Arche.Developments.TwoForOne.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.dimension.equal.two-for-one`,
stated in the statement "A basis of the image from a basis of the kernel".

A basis is here a set of vectors, finite or infinite, that is independent and spans.
-/

/-- The set `S` of vectors is a basis of the subspace `W`: it is independent and its span is `W`. -/
def IsBasisOf (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Set V) (W : Submodule K V) : Prop :=
  LinearIndepOn K id S ∧ Submodule.span K S = W

/-- The claim `m7`, over every field and in any dimension. -/
theorem certificate {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y]
    [Module K Y] (T : V →ₗ[K] Y) (B₀ B : Set V) (h₀ : IsBasisOf K B₀ (LinearMap.ker T))
    (hB : IsBasisOf K B ⊤) (hsub : B₀ ⊆ B) :
    Set.InjOn T (B \ B₀) ∧ IsBasisOf K (T '' (B \ B₀)) (LinearMap.range T) := by
  -- the span of the added vectors meets the kernel only in 0
  have hdisj : Disjoint (Submodule.span K (B \ B₀)) (LinearMap.ker T) := by
    rw [← h₀.2]
    have h := LinearIndependent.disjoint_span_image hB.1
      (s := Subtype.val ⁻¹' (B \ B₀)) (t := Subtype.val ⁻¹' B₀)
      (Disjoint.preimage _ Set.disjoint_sdiff_left)
    have e1 : (fun x : B => id x.1) '' (Subtype.val ⁻¹' (B \ B₀)) = B \ B₀ := by
      simp
    have e2 : (fun x : B => id x.1) '' (Subtype.val ⁻¹' B₀) = B₀ := by
      simpa using hsub
    rwa [e1, e2] at h
  have hind : LinearIndependent K (T ∘ (Subtype.val : ↥(B \ B₀) → V)) := by
    refine LinearIndependent.map (hB.1.mono Set.sdiff_subset) ?_
    change Disjoint (Submodule.span K (Set.range (Subtype.val : ↥(B \ B₀) → V))) _
    rwa [Subtype.range_coe]
  have hind' : LinearIndepOn K T (B \ B₀) := hind
  refine ⟨Set.injOn_iff_injective.2 hind.injective, hind'.id_image, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  · rw [LinearMap.range_eq_map, ← hB.2, Submodule.map_span_le]
    intro b hb
    by_cases hb0 : b ∈ B₀
    · have : T b = 0 := by
        rw [← LinearMap.mem_ker, ← h₀.2]
        exact Submodule.subset_span hb0
      rw [this]
      exact zero_mem _
    · exact Submodule.subset_span ⟨b, ⟨hb, hb0⟩, rfl⟩

end Arche.Developments.TwoForOne.Claim7
