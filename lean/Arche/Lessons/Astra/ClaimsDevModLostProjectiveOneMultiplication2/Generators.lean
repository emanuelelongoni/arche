import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication2.Generators
open MeasureTheory Set Real Filter Topology
noncomputable section

def μ : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

theorem certificate :
    (∀ (R P M N ι : Type*) [Ring R] [AddCommGroup P] [AddCommGroup M] [AddCommGroup N]
      [Module R P] [Module R M] [Module R N] (x : ι → P) (f : M →ₗ[R] N)
      (u : P →ₗ[R] N), Function.Surjective f →
      (∃ y : ι → M, ∀ i, f (y i) = u (x i)) ∧
      (∀ b : Module.Basis ι R P, ∀ y : ι → M, ∃ v : P →ₗ[R] M, ∀ i, v (b i) = y i) ∧
      (Submodule.span R (Set.range x) = ⊤ → ∀ (y : ι → M) (v : P →ₗ[R] M),
        (∀ i, f (y i) = u (x i)) → (∀ i, v (x i) = y i) → f ∘ₗ v = u)) ∧
    Submodule.span ℤ ({1} : Set (ZMod 2)) = ⊤ ∧ Function.Surjective μ ∧ μ 1 = 1 ∧
    (2:ℤ) • (1:ZMod 4) ≠ 0 ∧ ¬ ∃ v : ZMod 2 →ₗ[ℤ] ZMod 4, v 1 = 1 := by
  refine ⟨?_,?_,?_,by decide,by decide,?_⟩
  · intro R P M N ι _ _ _ _ _ _ _ x f u hf
    refine ⟨⟨fun i => (hf (u (x i))).choose, fun i => (hf (u (x i))).choose_spec⟩,?_⟩
    constructor
    · exact fun b y => ⟨b.constr ℤ y, fun i => by simp⟩
    · intro h y v hy hv
      exact LinearMap.ext_on_range h (fun i => by rw [LinearMap.comp_apply,hv,hy])
  · apply top_unique
    intro x _
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
    exact Submodule.mem_span_singleton.mpr ⟨j,by simp [zsmul_eq_mul]⟩
  · change ∀ x : ZMod 2, ∃ y : ZMod 4, μ y = x
    decide
  · rintro ⟨v,hv⟩
    have h := congrArg v (show (2:ℤ) • (1:ZMod 2) = 0 by decide)
    rw [map_smul,hv,map_zero] at h
    exact (by decide : (2:ℤ) • (1:ZMod 4) ≠ 0) h

end
end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication2.Generators
