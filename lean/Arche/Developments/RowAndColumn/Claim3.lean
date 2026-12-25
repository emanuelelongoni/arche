import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

set_option autoImplicit false

namespace Arche.Developments.RowAndColumn.Claim3

open Module Module.End ComplexConjugate

/-!
Certificate for the claim `m3` of `dev.lin.spectral.normal.row-and-column`, stated in the
section "Nothing is left beside the diagonal".
-/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- An eigenvector of a normal operator is an eigenvector of the adjoint, for the conjugate
number. -/
theorem adjoint_eigenvector {T : End ℂ V} (hT : T.adjoint * T = T * T.adjoint) (c : ℂ) (v : V)
    (hv : T v = c • v) : T.adjoint v = conj c • v := by
  have h1 : T (T.adjoint v) = c • T.adjoint v := by
    have := congrArg (fun f : End ℂ V => f v) hT
    rw [← map_smul, ← hv]
    exact this.symm
  have h2 : T (T.adjoint v - conj c • v) = c • (T.adjoint v - conj c • v) := by
    rw [map_sub, map_smul, h1, hv, smul_sub, smul_comm]
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  conv_lhs => rw [inner_sub_right]
  rw [LinearMap.adjoint_inner_right, h2, inner_smul_left, inner_smul_right, sub_self]

/-- If each eigenvector of `T` is one of the adjoint, for the conjugate number, there is an
orthonormal basis of common eigenvectors of `T` and its adjoint. -/
theorem eigenbasis (T : End ℂ V) (hE : ∀ (c : ℂ) v, T v = c • v → T.adjoint v = conj c • v) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) (c : Fin (finrank ℂ V) → ℂ),
      ∀ i, T (b i) = c i • b i ∧ T.adjoint (b i) = conj (c i) • b i := by
  classical
  -- different eigenspaces are perpendicular
  have orth : OrthogonalFamily ℂ (fun c : Eigenvalues T => eigenspace T (c : ℂ))
      fun c => (eigenspace T (c : ℂ)).subtypeₗᵢ := by
    rintro c d hcd ⟨v, hv⟩ ⟨w, hw⟩
    rw [mem_eigenspace_iff] at hv hw
    change inner ℂ v w = 0
    have h := LinearMap.adjoint_inner_left T w v
    rw [hE _ v hv, hw, inner_smul_left, inner_smul_right, starRingEnd_self_apply] at h
    have h' : ((c : ℂ) - d) * inner ℂ v w = 0 := by rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 fun h => hcd (Subtype.ext h))
  -- nothing is perpendicular to all of them
  have full : (⨆ c : Eigenvalues T, eigenspace T (c : ℂ))ᗮ = ⊥ := by
    set W := ⨆ c : Eigenvalues T, eigenspace T (c : ℂ) with hW
    have keep : W ≤ W.comap T.adjoint := iSup_le fun c v hv => by
      rw [Submodule.mem_comap, hE _ v (mem_eigenspace_iff.1 hv)]
      exact W.smul_mem _ (le_iSup (fun c : Eigenvalues T => eigenspace T (c : ℂ)) c hv)
    have inv : ∀ x ∈ Wᗮ, T x ∈ Wᗮ := fun x hx => (Submodule.mem_orthogonal _ _).2 fun w hw => by
      rw [← LinearMap.adjoint_inner_left]
      exact (Submodule.mem_orthogonal _ _).1 hx _ (keep hw)
    by_contra hne
    have : Nontrivial Wᗮ := Submodule.nontrivial_iff_ne_bot.2 hne
    obtain ⟨c, hc⟩ := exists_eigenvalue (T.restrict inv)
    obtain ⟨⟨x, hx⟩, hxe⟩ := hc.exists_hasEigenvector
    have hx1 : T x = c • x := congrArg Subtype.val hxe.apply_eq_smul
    have hx0 : x ≠ 0 := fun h => hxe.2 (Subtype.ext h)
    have hv : T.HasEigenvalue c := hasEigenvalue_of_hasEigenvector
      ⟨mem_eigenspace_iff.2 hx1, hx0⟩
    have hxW : x ∈ W := le_iSup (fun c : Eigenvalues T => eigenspace T (c : ℂ)) ⟨c, hv⟩
      (mem_eigenspace_iff.2 hx1)
    exact hx0 (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hx x hxW))
  have int := orth.isInternal_iff.2 full
  refine ⟨int.subordinateOrthonormalBasis rfl orth,
    fun i => ((int.subordinateOrthonormalBasisIndex rfl i orth : Eigenvalues T) : ℂ), fun i => ?_⟩
  have h := mem_eigenspace_iff.1 (int.subordinateOrthonormalBasis_subordinate rfl i orth)
  exact ⟨h, hE _ _ h⟩

/-- The claim `m3`. -/
theorem certificate (T : End ℂ V) (hT : T.adjoint * T = T * T.adjoint) :
    -- `T` is self-adjoint exactly if all its eigenvalues are real
    (T.adjoint = T ↔ ∀ c : ℂ, T.HasEigenvalue c → c.im = 0) ∧
    -- `T* T = 1` exactly if they all have the absolute value 1
    (T.adjoint * T = 1 ↔ ∀ c : ℂ, T.HasEigenvalue c → ‖c‖ = 1) := by
  obtain ⟨b, c, hb⟩ := eigenbasis T (adjoint_eigenvector hT)
  have hc : ∀ i, T.HasEigenvalue (c i) := fun i => hasEigenvalue_of_hasEigenvector
    ⟨mem_eigenspace_iff.2 (hb i).1, b.orthonormal.ne_zero i⟩
  refine ⟨⟨fun h d hd => ?_, fun h => ?_⟩, ⟨fun h d hd => ?_, fun h => ?_⟩⟩
  · obtain ⟨v, hv⟩ := hd.exists_hasEigenvector
    have h1 := adjoint_eigenvector hT d v hv.apply_eq_smul
    rw [h, hv.apply_eq_smul] at h1
    exact Complex.conj_eq_iff_im.1 (smul_left_injective ℂ hv.2 h1).symm
  · refine b.toBasis.ext fun i => ?_
    rw [b.coe_toBasis, (hb i).1, (hb i).2, Complex.conj_eq_iff_im.2 (h _ (hc i))]
  · obtain ⟨v, hv⟩ := hd.exists_hasEigenvector
    have h1 : T.adjoint (T v) = v := congrArg (fun f : End ℂ V => f v) h
    have h2 : (d * conj d) • v = (1 : ℂ) • v := by
      rw [mul_smul, ← adjoint_eigenvector hT d v hv.apply_eq_smul, ← map_smul,
        ← hv.apply_eq_smul, h1, one_smul]
    have h3 : d * conj d = 1 := smul_left_injective ℂ hv.2 h2
    rw [Complex.mul_conj'] at h3
    have h4 : ‖d‖ ^ 2 = 1 := by exact_mod_cast h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg d) two_ne_zero).1 h4
  · refine b.toBasis.ext fun i => ?_
    rw [b.coe_toBasis]
    change T.adjoint (T (b i)) = b i
    rw [(hb i).1, map_smul, (hb i).2, smul_smul, Complex.mul_conj', h _ (hc i)]
    simp

end Arche.Developments.RowAndColumn.Claim3
