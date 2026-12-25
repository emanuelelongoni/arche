import Arche.Lessons.Linear.BasisExtension
import Arche.Lessons.Linear.Tensor

/-! A bilinear map factors through the quotient of the free space on the pairs, in one way only. -/

namespace Arche.Lessons.First.L2Tensors.Exists
open Module Arche.Lessons.Linear.Tensor

universe k i j t
variable {K : Type k} [Field K] {U : Type i} {V : Type j} [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] {W : Type t} [AddCommGroup W] [Module K W]

omit [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] in
/-- Step 1. The pairs are a basis of the free space, so the values of `F` on them may be chosen. -/
lemma on_formal (f : U → V → W) :
    ∃ F : ((U × V) →₀ K) →ₗ[K] W, ∀ u v, F (Finsupp.single (u, v) 1) = f u v := by
  obtain ⟨F, hF, _⟩ := Arche.BasisExtension.uniqueExtension
    (Finsupp.basisSingleOne : Basis (U × V) K ((U × V) →₀ K)) fun p => f p.1 p.2
  exact ⟨F, fun u v => by simpa using hF (u, v)⟩

/-- Step 2. `F` is zero on the relations, hence on their span. -/
lemma zero_on_relations {f : U → V → W} (hf : IsBilinear K f) {F : ((U × V) →₀ K) →ₗ[K] W}
    (hF : ∀ u v, F (Finsupp.single (u, v) 1) = f u v) :
    ∀ z ∈ Submodule.span K (relations K U V), F z = 0 := by
  have generators : relations K U V ⊆ LinearMap.ker F := by
    rintro _ (⟨a, b, u, u', v, rfl⟩ | ⟨a, b, u, v, v', rfl⟩)
    · have first : f (a • u + b • u') v - a • f u v - b • f u' v = 0 := by
        rw [hf.1, sub_sub, sub_self]
      simpa only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hF] using first
    · have second : f u (a • v + b • v') - a • f u v - b • f u v' = 0 := by
        rw [hf.2, sub_sub, sub_self]
      simpa only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hF] using second
  exact fun z hz => Submodule.span_le.mpr generators hz

/-- Step 3. `σ (z + S) = F z` does not depend on the representative, it is linear, and there is no
other linear map with the values `f u v`. -/
lemma on_quotient {f : U → V → W} (hf : IsBilinear K f) :
    ∃! σ : Tensor K U V →ₗ[K] W, ∀ u v, σ (tmul K u v) = f u v := by
  let S := Submodule.span K (relations K U V)
  obtain ⟨F, hF⟩ := on_formal (K := K) f
  have well (z z' : (U × V) →₀ K) (h : S.mkQ z = S.mkQ z') : F z = F z' := by
    have mem : z - z' ∈ S := (Submodule.Quotient.eq S).mp h
    have zero := zero_on_relations hf hF _ mem
    rwa [map_sub, sub_eq_zero] at zero
  -- The value on a class is the value of `F` on any representative of it.
  let value (x : Tensor K U V) : W := F (S.mkQ_surjective x).choose
  have value_mk (z : (U × V) →₀ K) : value (S.mkQ z) = F z :=
    well _ _ (S.mkQ_surjective (S.mkQ z)).choose_spec
  let σ : Tensor K U V →ₗ[K] W :=
    { toFun := value
      map_add' := fun x y => by
        obtain ⟨z, rfl⟩ := S.mkQ_surjective x
        obtain ⟨z', rfl⟩ := S.mkQ_surjective y
        rw [← map_add, value_mk, value_mk, value_mk, map_add]
      map_smul' := fun r x => by
        obtain ⟨z, rfl⟩ := S.mkQ_surjective x
        rw [← map_smul, value_mk, value_mk, map_smul, RingHom.id_apply] }
  have hσ (u : U) (v : V) : σ (tmul K u v) = f u v := (value_mk _).trans (hF u v)
  exact ⟨σ, hσ, fun τ hτ => ((unique.{k, i, j, t} K U V).1 W).2 f τ σ hτ hσ⟩

/-- **lin.bilinear.exists.proof.** Every bilinear `f` is `σ (u ⊗ v)` for exactly one linear `σ` on
the quotient `U ⊗ V`. So `U ⊗ V` with `⊗` has the universal property for bilinear maps, with
targets in any universe. -/
theorem linearization (K : Type k) [Field K] (U : Type i) (V : Type j) [AddCommGroup U]
    [Module K U] [AddCommGroup V] [Module K V] :
    (∀ (W : Type t) [AddCommGroup W] [Module K W] (f : U → V → W), IsBilinear K f →
      ∃! σ : Tensor K U V →ₗ[K] W, ∀ u v, σ (tmul K u v) = f u v) ∧
    IsUniversal.{k, i, j, max k i j, t} K (tmul K : U → V → Tensor K U V) :=
  ⟨fun _ _ _ _ hf => on_quotient hf, tmul_bilinear K U V, fun _ _ _ _ hf => on_quotient hf⟩

end Arche.Lessons.First.L2Tensors.Exists
