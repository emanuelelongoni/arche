import Mathlib
namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Basis
open Module
open scoped RealInnerProductSpace

theorem both {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : Module.End ℝ V) :
    (∃ (B : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) (r : Fin (finrank ℝ V) → ℝ),
      ∀ i, T (B i) = r i • B i) ↔ ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫ := by
  constructor
  · rintro ⟨B,r,h⟩ v w
    rw [← B.sum_repr v, ← B.sum_repr w]
    simp only [map_sum, map_smul, h, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : i = j
    · subst j; ring
    · simp [B.inner_eq_zero (Ne.symm e)]
  · intro h
    have hs : T.IsSymmetric := h
    exact ⟨hs.eigenvectorBasis rfl, hs.eigenvalues rfl, hs.apply_eigenvectorBasis rfl⟩

theorem right {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : Module.End ℝ V) :
    (∃ (n : ℕ) (B : Module.Basis (Fin n) ℝ V) (r : Fin n → ℝ),
      ∀ i, T (B i) = r i • B i) ↔
    ∃ C : InnerProductSpace.Core ℝ V, ∀ x y, C.inner (T x) y = C.inner x (T y) := by
  constructor
  · rintro ⟨n,B,r,h⟩
    let f : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toLinearMap).comp
        B.equivFun.toLinearMap
    have fi : Function.Injective f :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.injective.comp B.equivFun.injective
    let C : InnerProductSpace.Core ℝ V := {
      inner := fun x y => ⟪f x, f y⟫
      conj_inner_symm := by intros; simp [real_inner_comm]
      add_left := by intros; simp [inner_add_left]
      smul_left := by intros; simp [real_inner_smul_left]
      re_inner_nonneg := by intro x; change 0 ≤ ⟪f x, f x⟫; exact real_inner_self_nonneg
      definite := by
        intro x hx
        apply fi
        rw [map_zero]
        exact inner_self_eq_zero.mp hx }
    refine ⟨C, fun x y => ?_⟩
    have coord (z : V) (i : Fin n) : f (T z) i = r i * f z i := by
      change B.equivFun (T z) i = r i * B.equivFun z i
      nth_rw 1 [← B.sum_repr z]
      simp only [map_sum, map_smul, h, Finset.sum_apply]
      simp [Module.Basis.equivFun_apply, Finsupp.single_apply, mul_comm]
    change ⟪f (T x), f y⟫ = ⟪f x, f (T y)⟫
    simp only [PiLp.inner_apply, coord, Real.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rintro ⟨C,h⟩
    let _ : NormedAddCommGroup V := C.toNormedAddCommGroup
    let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore C.toCore
    obtain ⟨B,r,hr⟩ := (both T).mpr h
    exact ⟨_,B.toBasis,r,hr⟩

end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Basis
