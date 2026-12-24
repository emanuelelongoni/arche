import Mathlib

noncomputable section
open Module Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Arche.Lessons.Spectral.Riesz

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

-- The atoms' first-linear ⟨v,w⟩ is Mathlib's second-linear ⟪w,v⟫_K.
variable [FiniteDimensional K E] (f : E →ₗ[K] K)

omit [FiniteDimensional K E] in
private lemma uniqueRep {x y : E} (hx : ∀ v, f v = ⟪x,v⟫_K)
    (hy : ∀ v, f v = ⟪y,v⟫_K) : x = y := by
  have h (v : E) : ⟪x-y,v⟫_K = 0 := by rw [inner_sub_left, ← hx, ← hy, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (h (x-y)))

/-- lin.spectral.riesz.proof-by-a-basis -/
theorem byBasis : ∃! w, ∀ v, f v = ⟪w,v⟫_K := by
  let b := stdOrthonormalBasis K E
  let w := ∑ i, conj (f (b i)) • b i
  have agree : f = innerₛₗ K w := by
    apply b.toBasis.ext
    intro i
    rw [b.coe_toBasis]
    change f (b i) = ⟪w,b i⟫_K
    rw [← inner_conj_symm, show ⟪b i,w⟫_K = conj (f (b i)) from
      b.orthonormal.inner_right_fintype (fun j => conj (f (b j))) i, starRingEnd_self_apply]
  have hw (v) : f v = ⟪w,v⟫_K := DFunLike.congr_fun agree v
  exact ⟨w, hw, fun _ h => uniqueRep f h hw⟩

/-- lin.spectral.riesz.proof-by-the-kernel -/
theorem byKernel : ∃! w, ∀ v, f v = ⟪w,v⟫_K := by
  have ex : ∃ w, ∀ v, f v = ⟪w,v⟫_K := by
    by_cases hf : f = 0
    · exact ⟨0, by simp [hf]⟩
    have hn : (LinearMap.ker f)ᗮ ≠ ⊥ := by
      simpa [orthogonal_eq_bot_iff, LinearMap.ker_eq_top] using hf
    obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    let u := (‖x‖ : K)⁻¹ • x
    have hu : u ∈ (LinearMap.ker f)ᗮ := Submodule.smul_mem _ _ hx
    have unit : ⟪u,u⟫_K = 1 := by
      rw [inner_self_eq_norm_sq_to_K, show ‖u‖ = 1 from norm_smul_inv_norm h0]
      simp
    refine ⟨conj (f u) • u, fun v => ?_⟩
    have hk : f u • v - f v • u ∈ LinearMap.ker f := by
      simp [LinearMap.mem_ker, mul_comm]
    have h := (mem_orthogonal' _ _).mp hu _ hk
    rw [inner_sub_right, inner_smul_right, inner_smul_right, unit, mul_one] at h
    rw [inner_smul_left, starRingEnd_self_apply]
    exact (sub_eq_zero.mp h).symm
  obtain ⟨w, hw⟩ := ex
  exact ⟨w, hw, fun _ h => uniqueRep f h hw⟩

