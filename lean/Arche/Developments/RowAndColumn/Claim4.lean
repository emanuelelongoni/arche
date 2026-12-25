import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Lagrange

set_option autoImplicit false

namespace Arche.Developments.RowAndColumn.Claim4

open Module Module.End ComplexConjugate
open scoped Polynomial
open Polynomial (aeval)

/-!
Certificate for the claim `m4` of `dev.lin.spectral.normal.row-and-column`, stated in the
section "Several at once".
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

/-- The adjoint of a normal operator is a polynomial in the operator: interpolate the conjugation
at the eigenvalues. -/
theorem adjoint_eq_poly {T : End ℂ V} (hT : T.adjoint * T = T * T.adjoint) :
    ∃ p : ℂ[X], T.adjoint = aeval T p := by
  classical
  obtain ⟨b, c, hb⟩ := eigenbasis T (adjoint_eigenvector hT)
  let s := Finset.univ.image c
  let p := Lagrange.interpolate s id (fun z : ℂ => conj z)
  have hp (i) : p.eval (c i) = conj (c i) :=
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (show c i ∈ s by simp [s])
  refine ⟨p, b.toBasis.ext fun i => ?_⟩
  rw [b.coe_toBasis, (hb i).2, aeval_apply_of_mem_apply_eq_smul (hb i).1, hp]

omit [FiniteDimensional ℂ V] in
/-- What commutes with `T` commutes with every polynomial in `T`. -/
theorem commute_poly {S T : End ℂ V} (h : Commute S T) (p : ℂ[X]) : Commute S (aeval T p) := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun k _ => (h.pow_right k).smul_right _

/-- The claim `m4`. -/
theorem certificate (T : End ℂ V) (hT : T.adjoint * T = T * T.adjoint) :
    -- the adjoint is a polynomial in `T`
    (∃ p : ℂ[X], T.adjoint = aeval T p) ∧
    -- what commutes with `T` commutes with the adjoint, and its adjoint commutes with `T`
    (∀ S : End ℂ V, S * T = T * S →
      S * T.adjoint = T.adjoint * S ∧ T * S.adjoint = S.adjoint * T) := by
  refine ⟨adjoint_eq_poly hT, fun S hS => ?_⟩
  obtain ⟨p, hp⟩ := adjoint_eq_poly hT
  have h1 : S * T.adjoint = T.adjoint * S := by
    rw [hp]
    exact commute_poly hS p
  refine ⟨h1, ?_⟩
  have h2 := congrArg LinearMap.adjoint h1
  simpa only [← LinearMap.star_eq_adjoint, star_mul, star_star] using h2

end Arche.Developments.RowAndColumn.Claim4
