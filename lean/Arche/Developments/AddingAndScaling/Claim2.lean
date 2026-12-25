import Arche.Developments.AddingAndScaling.Claim1

set_option autoImplicit false

namespace Arche.Developments.AddingAndScaling.Claim2

open Claim1

/-!
Certificate for the claim `m2` of `dev.lin.spaces.laws.adding-and-scaling`, stated at the end of the
section "What was used".

As in `Claim1`, the term number `k + 1` of a sequence `a` is `a k`. The space of good sequences is
`goodSpace K`, a subspace of the space of all sequences in `K`.
-/

/-- The claim `m2`, for every field `K` and linear maps into any vector space `W`. -/
theorem certificate (K : Type*) [Field K] :
    -- the space contains exactly the good sequences
    (∀ a : ℕ → K, a ∈ goodSpace K ↔ Good a) ∧
    -- two linear maps on it that agree on `E` and on `F` are equal
    (∀ (W : Type*) [AddCommGroup W] [Module K W] (S T : goodSpace K →ₗ[K] W),
      S ⟨E, good_E⟩ = T ⟨E, good_E⟩ → S ⟨F, good_F⟩ = T ⟨F, good_F⟩ → S = T) ∧
    -- the sum of the first ten terms is a linear map
    (∃ S : goodSpace K →ₗ[K] K, ∀ a, S a = ∑ k ∈ Finset.range 10, a.1 k) ∧
    -- and so is 11 times the seventh term
    (∃ T : goodSpace K →ₗ[K] K, ∀ a, T a = 11 * a.1 6) := by
  refine ⟨fun a => Iff.rfl, ?_, ⟨⟨⟨fun a => ∑ k ∈ Finset.range 10, a.1 k, ?_⟩, ?_⟩, fun a => rfl⟩,
    ⟨⟨⟨fun a => 11 * a.1 6, ?_⟩, ?_⟩, fun a => rfl⟩⟩
  · intro W _ _ S T hE hF
    ext a
    have h : a = a.1 0 • (⟨E, good_E⟩ : goodSpace K) + a.1 1 • (⟨F, good_F⟩ : goodSpace K) :=
      Subtype.ext (Good.eq_combination a.2)
    rw [h, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hE, hF]
  · intro a b
    simp [Finset.sum_add_distrib]
  · intro r a
    simp [Finset.mul_sum]
  · intro a b
    simp [mul_add]
  · intro r a
    simp [mul_left_comm]

end Arche.Developments.AddingAndScaling.Claim2
