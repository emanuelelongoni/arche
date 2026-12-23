import Mathlib

namespace Arche.Lessons.LieAlgebras.CrossProduct

abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

open scoped Matrix
noncomputable def half : V →ₗ[ℝ] Quaternion ℝ where
  toFun u := ⟨0, u 0 / 2, u 1 / 2, u 2 / 2⟩
  map_add' u v := by ext <;> simp <;> ring
  map_smul' a u := by ext <;> simp <;> ring

lemma inj : Function.Injective half := by
  intro u v h
  funext i
  fin_cases i
  · simpa [half] using congrArg QuaternionAlgebra.imI h
  · simpa [half] using congrArg QuaternionAlgebra.imJ h
  · simpa [half] using congrArg QuaternionAlgebra.imK h

lemma bracket (u v : V) :
    half (u ⨯₃ v) = half u * half v - half v * half u := by
  ext <;> simp [half, cross_apply] <;> ring

/-- x.ring.lie.cross-product.solution, step 1. Bilinearity is built into crossProduct. -/
theorem lie (u v w : V) : u ⨯₃ u = 0 ∧
    u ⨯₃ (v ⨯₃ w) = (u ⨯₃ v) ⨯₃ w + v ⨯₃ (u ⨯₃ w) := by
  constructor
  · apply inj
    rw [bracket, sub_self, map_zero]
  · apply inj
    simp only [map_add, bracket]
    noncomm_ring

lemma plane (u : V) (hu : u ≠ 0) (v : V) :
    (∃ w, u ⨯₃ w = v) ↔ u ⬝ᵥ v = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact dot_self_cross _ _
  · intro hv
    refine ⟨(u ⬝ᵥ u)⁻¹ • (v ⨯₃ u), ?_⟩
    rw [map_smul, cross_cross_eq_smul_sub_smul', dotProduct_comm v u, hv,
      zero_smul, sub_zero, inv_smul_smul₀ (mt dotProduct_self_eq_zero.mp hu)]

/-- x.ring.lie.cross-product.solution, step 2. -/
theorem simple (I : Submodule ℝ V) (h : ∀ u ∈ I, ∀ v, u ⨯₃ v ∈ I) (hi : I ≠ ⊥) :
    I = ⊤ ∧ ∃ u v : V, u ⨯₃ v ≠ 0 := by
  obtain ⟨u, hu, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  constructor
  · apply top_unique
    intro v _
    let a := (u ⬝ᵥ v) / (u ⬝ᵥ u)
    have hp : u ⬝ᵥ (v - a • u) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,
        div_mul_cancel₀ _ (mt dotProduct_self_eq_zero.mp hn), sub_self]
    obtain ⟨w, hw⟩ := (plane u hn _).mpr hp
    have hm := h u hu w
    rw [hw] at hm
    simpa using I.add_mem hm (I.smul_mem a hu)
  · refine ⟨![1,0,0], ![0,1,0], ?_⟩
    intro he
    simpa [cross_apply] using congrFun he 2

lemma realWeight (u v : V) (a : ℝ) (hv : v ≠ 0) (he : u ⨯₃ v = a • v) : a = 0 := by
  have hp := dot_cross_self u v
  rw [he, dotProduct_smul, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp).resolve_right (mt dotProduct_self_eq_zero.mp hv)

/-- x.ring.lie.cross-product.solution, step 3. Even an injective homomorphism is impossible. -/
theorem noIso (φ : LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ) →ₗ[ℝ] V)
    (hi : Function.Injective φ)
    (hb : ∀ x y z : LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ), (x.val : M) * y.val - y.val * x.val = z.val →
      φ x ⨯₃ φ y = φ z) : False := by
  let H : LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ) :=
    ⟨!![1,0;0,-1], by simp [LinearMap.mem_ker, Matrix.trace, Fin.sum_univ_two]⟩
  let E : LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ) :=
    ⟨!![0,1;0,0], by simp [LinearMap.mem_ker, Matrix.trace, Fin.sum_univ_two]⟩
  have hn : φ E ≠ 0 := by
    rw [← map_zero φ]
    intro eq
    have he := hi eq
    have hh := congrArg (fun x : M => x 0 1) (congrArg Subtype.val he)
    simp [E] at hh
  have he := hb H E ((2 : ℝ) • E) (by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H,E,Matrix.mul_apply,Fin.sum_univ_two])
  rw [map_smul] at he
  exact two_ne_zero (realWeight _ _ _ hn he)

end Arche.Lessons.LieAlgebras.CrossProduct
