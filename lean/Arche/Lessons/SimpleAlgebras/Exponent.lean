import Arche.Lessons.SimpleAlgebras.Crossed
import Arche.Lessons.SimpleAlgebras.Splitting

/-! The index kills the class (`ring.simple-algebras.exponent`). The factor sets and `A_c = Crossed c` are
those of `CrossedAlgebra`; `Trivial K L` is the group of the factor sets that are equivalent to `1`. -/

namespace Arche.Lessons.SimpleAlgebras.Exponent
universe u
open TensorProduct Module
open Arche.Lessons.NoncommutativeRings Shared Shared2 DivisionPart CrossedAlgebra CrossedSimple CrossedForm Crossed

section Determinants
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (c : FactorSet K L)
  {S : Type*} [AddCommGroup S] [Module K S] [FiniteDimensional K S] (ρ : Crossed c →ₐ[K] End K S)

include ρ in
/-- Step 2. Let `A_c` act on a space `S` of dimension `m` over `L`. In a basis of `S` over `L` the symbol
`u_σ` acts by `x ↦ U_σ σ(x)`, and `U_σ σ(U_τ) = c(σ,τ) U_{στ}`. The determinants `b_σ = det U_σ` satisfy
`b_σ σ(b_τ) = c(σ,τ)^m b_{στ}`, so `c^m` is equivalent to `1`. -/
theorem determinants {m : ℕ} (h : finrank K S = finrank K L * m) : c^m ∈ Trivial K L := by
  let _ : Module L S := Module.compHom S (ρ.comp (incl c)).toRingHom
  have sm (x : L) (s : S) : x • s = ρ (incl c x) s := rfl
  have : IsScalarTower K L S := .of_algebraMap_smul fun k s => by
    rw [sm, AlgHom.commutes, AlgHom.commutes]; rfl
  have : FiniteDimensional L S := .of_restrictScalars_finite K L S
  have dS : finrank L S = m :=
    Nat.eq_of_mul_eq_mul_left (finrank_pos (R := K) (M := L)) ((finrank_mul_finrank K L S).trans h)
  let b := finBasisOfFinrankEq L S dS
  let U (σ : L ≃ₐ[K] L) : Matrix (Fin m) (Fin m) L := .of fun i j => b.repr (ρ (u c σ) (b j)) i
  -- `u_σ(yx) = σ(y) u_σ x`
  have semi (σ) (y : L) (s : S) : ρ (u c σ) (y • s) = σ y • ρ (u c σ) s := by
    rw [sm, sm, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, u_incl]
  have rel (σ τ) : U σ * (U τ).map σ = (c.1 σ τ : L) • U (σ*τ) := by
    ext i j
    have e1 : ρ (u c σ) (ρ (u c τ) (b j)) = (c.1 σ τ : L) • ρ (u c (σ*τ)) (b j) := by
      rw [sm, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, u_mul]
    have e2 : ρ (u c σ) (ρ (u c τ) (b j)) = ∑ k, σ (U τ k j) • ρ (u c σ) (b k) := by
      conv_lhs => rw [← b.sum_repr (ρ (u c τ) (b j)), map_sum]
      exact Finset.sum_congr rfl fun k _ => semi σ _ _
    have e := congrArg (b.coord i) (e2.symm.trans e1)
    simp only [map_sum, map_smul, smul_eq_mul] at e
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) e
    exact mul_comm _ _
  have dets (σ τ) : (U σ).det * σ (U τ).det = (c.1 σ τ : L)^m * (U (σ*τ)).det := by
    have := congrArg Matrix.det (rel σ τ)
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at this
    rw [← this]
    congr 1
    exact (σ : L →+* L).map_det (U τ)
  have one : U 1 = (c.1 1 1 : L) • 1 := by
    ext i j
    have : ρ (u c 1) (b j) = (c.1 1 1 : L) • b j := by rw [sm, u, mono_one, one_mul]
    change b.repr (ρ (u c 1) (b j)) i = _
    rw [this, map_smul, smul_apply, b.repr_self, Matrix.smul_apply, Matrix.one_apply,
      Finsupp.single_apply]
  have ne (σ) : (U σ).det ≠ 0 := by
    have := dets σ σ⁻¹
    rw [mul_inv_cancel, one, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at this
    exact left_ne_zero_of_mul (this.trans_ne (by simp))
  refine ⟨fun σ => Units.mk0 _ (ne σ), fun σ τ => ?_⟩
  change (((c.1 σ τ)^m : Lˣ) : L) = _
  rw [Units.val_mk0, Units.val_mk0, Units.val_mk0, dets, mul_div_cancel_right₀ _ (ne _),
    Units.val_pow_eq_pow_val]
end Determinants

variable {K : Type u} [Field K]

attribute [local instance] Brauer.group Brauer.tensorSimple Brauer.tensorCentral

/-- The tensor power `A ⊗ ⋯ ⊗ A` with `k` factors; it is `K` for `k = 0` and `A` for `k = 1`. -/
noncomputable def power (A : CSA.{u,u} K) : ℕ → CSA.{u,u} K
  | 0 => Brauer.csa K K
  | 1 => A
  | k+2 => Brauer.csa K (power A (k+1) ⊗[K] A)

lemma power_cls (A : CSA.{u,u} K) (k : ℕ) : Brauer.cls K (power A k) = Brauer.cls K A ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rw [pow_one]; rfl
  | more k _ ih => rw [pow_succ, ← ih]; rfl

/-- An algebra whose class is `1` is a matrix algebra over `K`. -/
lemma matrixOfOne (A : CSA.{u,u} K) (h : Brauer.cls K A = 1) :
    ∃ r, Nonempty (A ≃ₐ[K] Matrix (Fin r) (Fin r) K) := by
  obtain ⟨r,_,D,_,_,_,_,⟨a⟩⟩ := exists_division (K := K) (A := A)
  obtain ⟨d⟩ := (Brauer.cls_eq.mp h).division (.ofDivisionRing D) (.ofDivisionRing K) a
    (Matrix.uniqueAlgEquiv (m := Unit)).symm
  exact ⟨r, ⟨a.trans d.mapMatrix⟩⟩

/-- Steps 1 and 2: `[D]^m = 1` for a division algebra `D` with the centre `K` and `dim D = m²`. -/
theorem index {D : Type u} [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D]
    {m : ℕ} (hm : finrank K D = m^2) : Brauer.cls K D ^ m = 1 := by
  -- Step 1. `D` is similar to a crossed product `A_c ≅ M_r(D)`.
  obtain ⟨⟨L,_,_,_,_,hL⟩,-⟩ := Splitting.partC (K := K) (A := D)
  obtain ⟨c,hc⟩ := splitForm hL
  obtain ⟨r,_,D',_,_,_,_,⟨a⟩⟩ := exists_division (K := K) (A := Crossed c)
  obtain ⟨d⟩ := hc.division (.ofDivisionRing D) (.ofDivisionRing D') (Matrix.uniqueAlgEquiv (m := Unit)).symm a
  let a' : Crossed c ≃ₐ[K] Matrix (Fin r) (Fin r) D := a.trans d.symm.mapMatrix
  -- From `n² = r²m²` we get `n = rm`, and the simple module `D^r` has the dimension `rm² = nm`.
  have n : finrank K L = r * m := by
    have := a'.toLinearEquiv.finrank_eq
    rw [dim, finrank_matrix, Fintype.card_fin, hm] at this
    refine Nat.pow_left_injective (n := 2) two_ne_zero ?_
    change _^2 = (r*m)^2
    rw [this]; ring
  have dS : finrank K (Fin r → D) = finrank K L * m := by
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hm, n]
    ring
  -- Step 2. `c^m` is equivalent to `1`.
  have key := determinants c ((Algebra.lsmul (A := Matrix (Fin r) (Fin r) D) K K (Fin r → D)).comp a'.toAlgHom) dS
  have cl : Brauer.cls K D = classMap (c : H2 K L) := Brauer.cls_eq.mpr hc
  rw [cl, ← map_pow, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).mpr key, map_one]

/-- `ring.simple-algebras.exponent.proof`. If `D` is a division algebra with the centre `K` and
`dim D = m²`, then `[D]^m = 1` in `Br(K)`, that is, `D ⊗ ⋯ ⊗ D` with `m` factors is a matrix algebra over
`K`. Every element of `Br(K)` has finite order. -/
theorem exponent :
    (∀ (D : Type u) [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D] (m : ℕ),
      finrank K D = m^2 → Brauer.cls K D ^ m = 1 ∧
        ∃ r, Nonempty (power (Brauer.csa K D) m ≃ₐ[K] Matrix (Fin r) (Fin r) K)) ∧
    ∀ x : Brauer.Br K, ∃ m, 0 < m ∧ x^m = 1 := by
  constructor
  · intro D _ _ _ _ m hm
    exact ⟨index hm, matrixOfOne _ ((power_cls _ m).trans (index hm))⟩
  · intro x
    obtain ⟨A,rfl⟩ := Brauer.cls_surj x
    obtain ⟨r,_,D,_,_,_,hc,⟨a⟩⟩ := exists_division (K := K) (A := A)
    have := hc inferInstance
    obtain ⟨m,hm⟩ := (Splitting.partC (K := K) (A := D)).2
    refine ⟨m, Nat.pos_of_ne_zero fun e => ?_, ?_⟩
    · have := finrank_pos (R := K) (M := D)
      rw [hm, e] at this
      simp at this
    · rw [Brauer.cls_eq.mpr (.matrix a : Similar K A D)]
      exact index hm

end Arche.Lessons.SimpleAlgebras.Exponent
