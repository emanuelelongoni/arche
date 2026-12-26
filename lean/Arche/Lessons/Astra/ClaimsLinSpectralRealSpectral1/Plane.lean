import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.Plane

open Matrix
open scoped RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 2)
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def eigen (A : M) (v : V) : Prop := v ≠ 0 ∧ ∃ t : ℝ, A.toEuclideanLin v = t • v

def hasBasis (A : M) : Prop := ∃ b : OrthonormalBasis (Fin 2) ℝ V, ∀ i, eigen A (b i)

private theorem spectral {A : M} (h : A.IsHermitian) : hasBasis A := by
  refine ⟨h.eigenvectorBasis, fun i =>
    ⟨h.eigenvectorBasis.orthonormal.ne_zero i, h.eigenvalues i, ?_⟩⟩
  ext j
  exact congrFun (h.mulVec_eigenvectorBasis i) j

private theorem coords (A : M) (v : V) (t : ℝ) :
    A.toEuclideanLin v = t • v ↔
      A 0 0 * v 0 + A 0 1 * v 1 = t * v 0 ∧
      A 1 0 * v 0 + A 1 1 * v 1 = t * v 1 := by
  rw [← (WithLp.ofLp_injective 2).eq_iff]
  change A *ᵥ v.ofLp = t • v.ofLp ↔ _  -- equality of underlying coordinate functions
  simp [funext_iff, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two]

private theorem zero (v : V) (h : v 0 = 0) (k : v 1 = 0) : v = 0 := by
  ext i
  fin_cases i
  · exact h
  · exact k

private theorem lines (v : V) :
    eigen !![1,3;0,2] v ↔ v ≠ 0 ∧ (v 1 = 0 ∨ v 0 = 3 * v 1) := by
  simp only [eigen, coords]
  constructor
  · rintro ⟨ne,t,h,k⟩
    norm_num at h k
    refine ⟨ne, or_iff_not_imp_left.mpr fun hn => ?_⟩
    have ht : t = 2 := (k.resolve_right hn).symm
    rw [ht] at h
    linarith
  · rintro ⟨ne,h | h⟩
    · exact ⟨ne,1,by simp [h]⟩
    · exact ⟨ne,2,by norm_num; linarith⟩

private theorem not_perp {v w : V} (hv : eigen !![1,3;0,2] v)
    (hw : eigen !![1,3;0,2] w) : ⟪v,w⟫ ≠ 0 := by
  rw [lines] at hv hw
  intro h
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h
  rcases hv with ⟨nv, a|a⟩ <;> rcases hw with ⟨nw, b|b⟩
  · rw [a,b] at h
    simp only [mul_zero,add_zero,mul_eq_zero] at h
    exact h.elim (fun u => nw (zero w u b)) (fun u => nv (zero v u a))
  · rw [a,b] at h
    have eq : w 1 * v 0 = 0 := by linarith
    rcases mul_eq_zero.mp eq with k|k
    · exact nw (zero w (by rw [b,k,mul_zero]) k)
    · exact nv (zero v k a)
  · rw [a,b] at h
    have eq : w 0 * v 1 = 0 := by linarith
    rcases mul_eq_zero.mp eq with k|k
    · exact nw (zero w k b)
    · exact nv (zero v (by rw [a,k,mul_zero]) k)
  · rw [a,b] at h
    have eq : w 1 * v 1 = 0 := by linarith
    rcases mul_eq_zero.mp eq with k|k
    · exact nw (zero w (by rw [b,k,mul_zero]) k)
    · exact nv (zero v (by rw [a,k,mul_zero]) k)

private theorem turn (v : V) : ¬ eigen !![0,-1;1,0] v := by
  rintro ⟨ne,t,h⟩
  rw [coords] at h
  norm_num at h
  apply ne
  apply zero <;> nlinarith [congrArg (fun x => x * v 1) h.1, congrArg (fun x => x * v 0) h.2,
    sq_nonneg (v 0), sq_nonneg (v 1)]

theorem which_have_one :
    hasBasis !![0,1;1,0] ∧ hasBasis !![2,0;0,2] ∧
    ¬ hasBasis !![1,3;0,2] ∧ ¬ hasBasis !![0,-1;1,0] ∧
    (∀ v, eigen !![1,3;0,2] v ↔ v ≠ 0 ∧ (v 1 = 0 ∨ v 0 = 3 * v 1)) ∧
    (∀ v w, eigen !![1,3;0,2] v → eigen !![1,3;0,2] w → ⟪v,w⟫ ≠ 0) ∧
    (∀ v, ¬ eigen !![0,-1;1,0] v) := by
  refine ⟨spectral ?_, spectral ?_, ?_, ?_, lines, fun _ _ => not_perp, turn⟩
  · rw [isHermitian_iff_isSymm]
    exact Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  · rw [isHermitian_iff_isSymm]
    exact Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨b,h⟩
    exact not_perp (h 0) (h 1) (by simp [b.inner_eq_ite])
  · rintro ⟨b,h⟩
    exact turn _ (h 0)

theorem best_without_symmetry :
    let A : M := !![0,-1;1,0]
    (∀ v : V, ⟪A.toEuclideanLin v,v⟫ = 0) ∧
    (∃ u : V, ‖u‖ = 1) ∧
    (∀ u : V, ‖u‖ = 1 →
      IsMaxOn (fun v => ⟪A.toEuclideanLin v,v⟫) {v | ‖v‖ = 1} u ∧ ¬ eigen A u) ∧
    ¬ A.toEuclideanLin.IsSymmetric := by
  intro A
  have q (v : V) : ⟪A.toEuclideanLin v,v⟫ = 0 := by
    change v.ofLp ⬝ᵥ star (A *ᵥ v.ofLp) = 0
    simp [A, dotProduct, Fin.sum_univ_two]
    <;> ring
  refine ⟨q, ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0,
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0⟩,
    fun u _ => ⟨fun v _ => by change ⟪A.toEuclideanLin v,v⟫ ≤ ⟪A.toEuclideanLin u,u⟫; rw [q,q], turn u⟩, ?_⟩
  intro h
  have hA := isSymmetric_toEuclideanLin_iff.mp h
  obtain ⟨b,hb⟩ := spectral hA
  exact turn _ (hb 0)

end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.Plane
