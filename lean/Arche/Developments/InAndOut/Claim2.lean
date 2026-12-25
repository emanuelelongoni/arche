import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false

namespace Arche.Developments.InAndOut.Claim2

open TensorProduct

/-!
Certificate for the claim `m2` of `dev.lin.tensors.maps.in-and-out`, stated in the section
"Measure, then multiply". The linear map that belongs to a tensor in `V* ⊗ W` is Mathlib's
`dualTensorHom K V W`; the first part of the certificate says what it does.
-/

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- `t` is a sum of `r` products `f ⊗ w`. -/
def IsSumOf (t : Module.Dual K V ⊗[K] W) (r : ℕ) : Prop :=
  ∃ (f : Fin r → Module.Dual K V) (w : Fin r → W), t = ∑ k, f k ⊗ₜ[K] w k

/-- The map of a sum of products. -/
theorem map_sum {r : ℕ} (f : Fin r → Module.Dual K V) (w : Fin r → W) (v : V) :
    dualTensorHom K V W (∑ k, f k ⊗ₜ[K] w k) v = ∑ k, f k v • w k := by
  simp [LinearMap.sum_apply]

/-- A tensor whose map is 0 is 0, in every dimension. -/
theorem map_injective : Function.Injective (dualTensorHom K V W) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.Basis.ofVectorSpace K W
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b t
  have hc : c = 0 := by
    ext i v
    have h := LinearMap.congr_fun ht v
    simp only [Finsupp.sum, _root_.map_sum, LinearMap.sum_apply, dualTensorHom_apply,
      LinearMap.zero_apply] at h
    by_cases hi : i ∈ c.support
    · exact linearIndependent_iff'.1 b.linearIndependent c.support (fun j => c j v) h i hi
    · simp [Finsupp.notMem_support_iff.1 hi]
  simp [hc]

/-- The image of the map of a sum of `r` products lies in the span of the `r` vectors. -/
theorem range_le {r : ℕ} (f : Fin r → Module.Dual K V) (w : Fin r → W) :
    LinearMap.range (dualTensorHom K V W (∑ k, f k ⊗ₜ[K] w k)) ≤
      Submodule.span K (Set.range w) := by
  rintro _ ⟨v, rfl⟩
  rw [map_sum]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Every tensor is a finite sum of products. -/
theorem exists_isSumOf (t : Module.Dual K V ⊗[K] W) : ∃ r, IsSumOf t r := by
  induction t with
  | tmul f w => exact ⟨1, fun _ => f, fun _ => w, by simp⟩
  | add s t hs ht =>
    obtain ⟨p, f, w, rfl⟩ := hs
    obtain ⟨q, g, x, rfl⟩ := ht
    exact ⟨p + q, Fin.append f g, Fin.append w x, by simp [Fin.sum_univ_add]⟩

/-- The image of the map of a tensor has finite dimension. -/
theorem finite_range (t : Module.Dual K V ⊗[K] W) :
    FiniteDimensional K (LinearMap.range (dualTensorHom K V W t)) := by
  obtain ⟨r, f, w, rfl⟩ := exists_isSumOf t
  have := FiniteDimensional.span_of_finite K (Set.finite_range w)
  exact Submodule.finiteDimensional_of_le (range_le f w)

/-- The least number of products is the dimension of the image. -/
theorem isLeast_rank (t : Module.Dual K V ⊗[K] W) :
    IsLeast {r | IsSumOf t r} (Module.finrank K (LinearMap.range (dualTensorHom K V W t))) := by
  constructor
  · have := finite_range t
    let T := dualTensorHom K V W t
    let b := Module.finBasis K (LinearMap.range T)
    refine ⟨fun k => (b.coord k).comp T.rangeRestrict, fun k => (b k : W), map_injective ?_⟩
    ext v
    rw [map_sum]
    have h := congrArg Subtype.val (b.sum_repr (T.rangeRestrict v))
    rw [Submodule.coe_sum] at h
    exact h.symm
  · rintro r ⟨f, w, rfl⟩
    have := FiniteDimensional.span_of_finite K (Set.finite_range w)
    refine (Submodule.finrank_mono (range_le f w)).trans ?_
    exact (finrank_range_le_card (R := K) w).trans (Fintype.card_fin r).le

/-- The claim `m2`, for all vector spaces over a field, of finite or infinite dimension. -/
theorem certificate (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] :
    -- the map that belongs to a sum of products
    (∀ (r : ℕ) (f : Fin r → Module.Dual K V) (w : Fin r → W) (v : V),
      dualTensorHom K V W (∑ k, f k ⊗ₜ[K] w k) v = ∑ k, f k v • w k) ∧
    -- its image has finite dimension, and this dimension is the least number of products
    (∀ t : Module.Dual K V ⊗[K] W,
      FiniteDimensional K (LinearMap.range (dualTensorHom K V W t)) ∧
      IsLeast {r | IsSumOf t r} (Module.finrank K (LinearMap.range (dualTensorHom K V W t)))) ∧
    -- in infinite dimension the identity is not a finite sum of maps `v ↦ f(v) w`
    (¬ FiniteDimensional K V →
      ¬ ∃ (r : ℕ) (f : Fin r → Module.Dual K V) (w : Fin r → V), ∀ v, v = ∑ k, f k v • w k) := by
  refine ⟨fun r f w v => map_sum f w v, fun t => ⟨finite_range t, isLeast_rank t⟩, ?_⟩
  rintro hV ⟨r, f, w, h⟩
  apply hV
  have hs : Submodule.span K (Set.range w) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    rw [h v]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact Module.finite_def.2 (hs ▸ Submodule.fg_span (Set.finite_range w))

end Arche.Developments.InAndOut.Claim2
