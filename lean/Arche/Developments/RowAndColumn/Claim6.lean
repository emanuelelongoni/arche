import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finsupp.Order

set_option autoImplicit false

namespace Arche.Developments.RowAndColumn.Claim6

open Module Module.End ComplexConjugate
open scoped Polynomial
open Polynomial (aeval)

/-!
Certificate for the claim `m6` of `dev.lin.spectral.normal.row-and-column`, stated in the
problem "A space and the one perpendicular to it".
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

/-- Normal operators are those that keep `Uᗮ` whenever they keep `U`. -/
theorem normal_iff (T : End ℂ V) : T.adjoint * T = T * T.adjoint ↔
    ∀ U : Submodule ℂ V, (∀ x ∈ U, T x ∈ U) → ∀ x ∈ Uᗮ, T x ∈ Uᗮ := by
  constructor
  · intro hT U hU x hx
    obtain ⟨p, hp⟩ := adjoint_eq_poly hT
    -- the adjoint is a polynomial in `T`, so it keeps `U` too
    have keep : ∀ w ∈ U, T.adjoint w ∈ U := by
      intro w hw
      rw [hp, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      refine U.sum_mem fun k _ => U.smul_mem _ ?_
      clear * - hU hw
      induction k with
      | zero => exact hw
      | succ k ih =>
        rw [pow_succ']
        exact hU _ ih
    refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
    rw [← LinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal _ _).1 hx _ (keep w hw)
  · intro H
    have hE : ∀ (c : ℂ) v, T v = c • v → T.adjoint v = conj c • v := by
      intro c v hv
      -- `T` keeps the line of `v`, so it keeps `vᗮ`, so the adjoint keeps the line
      have h1 := H (ℂ ∙ v) (fun x hx => by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [map_smul, hv]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
      have h2 : T.adjoint v ∈ (ℂ ∙ v)ᗮᗮ := (Submodule.mem_orthogonal _ _).2 fun x hx => by
        rw [LinearMap.adjoint_inner_right]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h1 x hx)
      rw [Submodule.orthogonal_orthogonal] at h2
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h2
      rcases eq_or_ne v 0 with rfl | h0
      · simp
      · have h3 := LinearMap.adjoint_inner_left T v v
        rw [← ha, hv, inner_smul_left, inner_smul_right] at h3
        have h4 : conj a = c := mul_right_cancel₀ (inner_self_ne_zero.2 h0) h3
        rw [← ha, ← h4, starRingEnd_self_apply]
    obtain ⟨b, c, hb⟩ := eigenbasis T hE
    refine b.toBasis.ext fun i => ?_
    rw [b.coe_toBasis]
    change T.adjoint (T (b i)) = T (T.adjoint (b i))
    rw [(hb i).1, (hb i).2, map_smul, map_smul, (hb i).1, (hb i).2, smul_comm]

/-- The lists of complex numbers, indexed by all integers, with only finitely many entries other
than `0`. -/
abbrev Lists : Type := ℤ →₀ ℂ

/-- The inner product `∑ xᵢ ȳᵢ`, a sum over the finitely many places with `xᵢ ≠ 0`. -/
noncomputable def ip (x y : Lists) : ℂ := x.sum fun i a => a * conj (y i)

/-- The push by `d` places to the right: the entry at the place `i` goes to the place `i + d`. -/
noncomputable def push (d : ℤ) : Lists →ₗ[ℂ] Lists := Finsupp.lmapDomain ℂ ℂ (· + d)

theorem push_apply (d : ℤ) (x : Lists) (i : ℤ) : push d x i = x (i - d) := by
  have h := Finsupp.mapDomain_apply_of_injective (add_left_injective d) x (i - d)
  simpa [push] using h

/-- The lists with `xᵢ = 0` for all `i < 0`. -/
def right : Submodule ℂ Lists where
  carrier := {x | ∀ i < 0, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c x hx i hi := by simp [hx i hi]

/-- `y` is perpendicular to every element of `U`. -/
def PerpTo (U : Submodule ℂ Lists) (y : Lists) : Prop := ∀ x ∈ U, ip y x = 0

/-- The lists perpendicular to `right` are those with `yᵢ = 0` for all `i ≥ 0`. -/
theorem perp_right_iff (y : Lists) : PerpTo right y ↔ ∀ i, 0 ≤ i → y i = 0 := by
  constructor
  · intro h i hi
    by_contra hy
    have h1 := h (Finsupp.single i 1) (fun j hj => Finsupp.single_eq_of_ne (by omega))
    rw [ip, Finsupp.sum, Finset.sum_eq_single i
      (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, map_zero, mul_zero])
      (fun hn => by rw [Finsupp.notMem_support_iff.1 hn, zero_mul]),
      Finsupp.single_eq_same, map_one, mul_one] at h1
    exact hy h1
  · intro h x hx
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_ge i 0 with hi | hi
    · simp [hx i hi]
    · simp [h i hi]

/-- The claim `m6`. -/
theorem certificate :
    -- in finite dimension: normal means that `Uᗮ` is kept whenever `U` is
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (T : End ℂ V), T.adjoint * T = T * T.adjoint ↔
        ∀ U : Submodule ℂ V, (∀ x ∈ U, T x ∈ U) → ∀ x ∈ Uᗮ, T x ∈ Uᗮ) ∧
    -- the push to the right and the push to the left
    (∀ (x : Lists) (i : ℤ), push 1 x i = x (i - 1) ∧ push (-1) x i = x (i + 1)) ∧
    -- they are adjoint to each other, and both products are 1
    (∀ x y : Lists, ip (push 1 x) y = ip x (push (-1) y)) ∧
    (push (-1) ∘ₗ push 1 = LinearMap.id ∧ push 1 ∘ₗ push (-1) = LinearMap.id) ∧
    -- the push to the right keeps `U`, the lists with `xᵢ = 0` for `i < 0`
    (∀ x : Lists, x ∈ right ↔ ∀ i < 0, x i = 0) ∧
    (∀ x ∈ right, push 1 x ∈ right) ∧
    -- the space perpendicular to `U`, and the push to the right does not keep it
    (∀ y : Lists, PerpTo right y ↔ ∀ i, 0 ≤ i → y i = 0) ∧
    (∃ y : Lists, PerpTo right y ∧ ¬ PerpTo right (push 1 y)) := by
  refine ⟨fun V _ _ _ T => normal_iff T,
    fun x i => ⟨push_apply 1 x i, by rw [push_apply, sub_neg_eq_add]⟩,
    fun x y => ?_, ⟨?_, ?_⟩, fun x => Iff.rfl, fun x hx i hi => ?_, perp_right_iff,
    Finsupp.single (-1) 1, ?_, ?_⟩
  · refine (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [push_apply, sub_neg_eq_add]
  · refine LinearMap.ext fun x => Finsupp.ext fun i => ?_
    simp [push_apply]
  · refine LinearMap.ext fun x => Finsupp.ext fun i => ?_
    simp [push_apply]
  · rw [push_apply]
    exact hx _ (by omega)
  · exact (perp_right_iff _).2 fun i hi => Finsupp.single_eq_of_ne (by omega)
  · intro h
    have h1 := (perp_right_iff _).1 h 0 le_rfl
    rw [push_apply] at h1
    simp at h1

end Arche.Developments.RowAndColumn.Claim6
