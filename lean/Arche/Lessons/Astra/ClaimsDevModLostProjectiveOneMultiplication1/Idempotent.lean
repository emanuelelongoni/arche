import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Idempotent
noncomputable section

variable {R : Type*} [Ring R]

-- In the left regular module the span consists of left multiples.
abbrev left (e : R) : Submodule R R := Submodule.span R {e}

def gen (e : R) : left e := ⟨e, Submodule.subset_span (by simp)⟩

private theorem fixed {e : R} (he : e*e = e) {x : R} (hx : x ∈ left e) :
    x*e = x := by
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_eq_mul, mul_assoc, he]

theorem certificate (e : R) (he : e*e = e) :
    IsCompl (left e) (left (1-e)) ∧ Module.Projective R (left e) ∧
    ∀ {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
      (μ : M →ₗ[R] N) (u : left e →ₗ[R] N) (y : M), μ y = u (gen e) →
      ∃ v : left e →ₗ[R] M, (∀ x, v x = (x : R) • y) ∧ μ.comp v = u := by
  refine ⟨⟨Submodule.disjoint_def.mpr ?_, ?_⟩, ?_, ?_⟩
  · intro x hx hx'
    have h := fixed he hx
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hx'
    rw [smul_eq_mul, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero] at h
    exact h.symm
  · rw [codisjoint_iff_le_sup]
    intro x _
    exact Submodule.mem_sup.mpr ⟨x*e, Submodule.mem_span_singleton.mpr ⟨x,rfl⟩,
      x*(1-e), Submodule.mem_span_singleton.mpr ⟨x,rfl⟩, by rw [mul_sub, mul_one, add_sub_cancel]⟩
  · let proj : R →ₗ[R] left e := (LinearMap.mulRight R e).codRestrict (left e)
      (fun r => Submodule.mem_span_singleton.mpr ⟨r,rfl⟩)
    apply Module.Projective.of_split (left e).subtype proj
    exact LinearMap.ext (fun x => Subtype.ext (fixed he x.property))
  · intro M N _ _ _ _ μ u y hy
    refine ⟨(LinearMap.toSpanSingleton R M y).comp (left e).subtype, fun _ => rfl, ?_⟩
    apply LinearMap.ext
    intro x
    change μ ((x : R) • y) = u x
    have h : (x : R) • gen e = x := Subtype.ext (fixed he x.property)
    rw [map_smul, hy, ← map_smul, h]

end
end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Idempotent
