import Mathlib

namespace Arche.Lessons.LieAlgebras.Cartan
/-
Copyright (c) 2026 Janos Wolosz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Janos Wolosz
-/

-- Eigenbasis and matrix-unit calculations adapted from Mathlib.Algebra.Lie.CartanCriterion.
open Algebra LieAlgebra LinearMap Module Module.End Polynomial
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "K" => ℂ
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  (L : LieSubalgebra ℂ (End ℂ M))

set_option maxHeartbeats 800000 in
/-- ring.lie.cartan.proof. Conjugate the spectrum and pair with the original element. -/
theorem derivedNil
    (h : ∀ x ∈ derivedSeries K L 1, ∀ z : L, trace K M (x.val * z.val) = 0)
    (x : L) (hx : x ∈ derivedSeries K L 1) : IsNilpotent x.val := by
  let φ := L.incl
  by_cases hzero : φ x = 0
  · change IsNilpotent (φ x)
    rw [hzero]; exact ⟨1,pow_one _⟩
  change IsNilpotent (φ x)
  obtain ⟨n, hn_adj, s, hns, hn_nil, hs_ss, hX_ns⟩ := (φ x).exists_isNilpotent_isSemisimple
  replace hns : Commute n s :=
    commute_of_mem_adjoin_singleton_of_commute hns (commute_of_mem_adjoin_self hn_adj).symm
  /- It suffices to prove `s = 0`. -/
  suffices s = 0 by aesop
  classical
  /- Decompose `M` as a direct sum of eigenspaces of `s`. -/
  let eigenDecomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    s.eigenspaces_iSupIndep hs_ss.iSup_eigenspace_eq_top
  let I := (ν : K) × Fin (finrank K (s.eigenspace ν))
  let v : Basis I K M := eigenDecomp.collectedBasis fun μ ↦ finBasis K (s.eigenspace μ)
  have : Fintype I := FiniteDimensional.fintypeBasisIndex v
  let μ : I → K := Sigma.fst
  have hsv (i : I) : s (v i) = μ i • v i :=
    mem_eigenspace_iff.mp (eigenDecomp.collectedBasis_mem _ i)
  let fμ (i : I) := conj (μ i)
  let y : End K M := (Matrix.diagonal fμ).toLin v v
  have hyv (i : I) : y (v i) = fμ i • v i :=
    mem_eigenspace_iff.mp (hasEigenvector_toLin_diagonal fμ i v).1
  let D := (derivedSeries K L 1).toSubmodule.map φ.toLinearMap
  have hy_range (z : L) : ⁅y, φ z⁆ ∈ D := by
    obtain ⟨q,hq,hq0⟩ : ∃ q : K[X], q.aeval (ad K _ (φ x)) = ad K _ y ∧ q.eval 0 = 0 := by
      obtain ⟨r, hr, hr0⟩ : ∃ r : K[X], r.aeval (ad K _ s) = ad K _ y ∧ r.eval 0 = 0 := by
        have h₁ (i j : I) : ⁅s, v.end (i, j)⁆ = (μ i - μ j) • v.end (i, j) := by
          rw [instLieRingModule_eq, v.lie_end_of_apply_eq_smul μ s hsv]
        have h₂ (i j : I) : ⁅y, v.end (i, j)⁆ = (fμ i - fμ j) • v.end (i, j) := by
          rw [instLieRingModule_eq, v.lie_end_of_apply_eq_smul fμ y hyv]
        obtain ⟨r,hr⟩ := (Polynomial.exists_eval_eq_iff
          (fun ij : I × I => μ ij.1 - μ ij.2)
          (fun ij => conj (μ ij.1 - μ ij.2))).mpr (by aesop)
        have ne : Nonempty I := by
          by_contra! e
          exact hzero (v.ext fun i => isEmptyElim i)
        obtain ⟨i⟩ := ne
        refine ⟨r, v.end.ext fun ⟨i,j⟩ => ?_, by simpa using hr (i,i)⟩
        rw [ad_apply, ← instLieRingModule_eq, aeval_apply_of_mem_apply_eq_smul (h₁ i j), h₂]
        simp [hr (i,j),fμ]
      obtain ⟨p, hp⟩ : ∃ p : K[X], p.aeval (ad K _ (φ x)) = ad K _ s :=
        adjoin_mem_exists_aeval K _ <| by
          simpa only [← hX_ns] using! ad_mem_adjoin_of_isSemisimple hns hn_nil hs_ss
      have hp0 : p.eval 0 = 0 := by
        have ez : ad K _ (φ x) (φ x) = (0 : K) • φ x := by simp
        have es : ad K _ s (φ x) = 0 := by
          rw [hX_ns, ad_apply, LieRing.of_associative_ring_bracket, add_mul, mul_add, hns.eq, sub_self]
        rw [← hp, aeval_apply_of_mem_apply_eq_smul ez] at es
        exact (smul_eq_zero.mp es).resolve_right hzero
      exact ⟨r.comp p, by rw [aeval_comp,hp,hr], by rw [eval_comp,hp0,hr0]⟩
    obtain ⟨t,ht⟩ := X_dvd_iff.mpr (show q.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,hq0])
    rw [instLieRingModule_eq, ← ad_apply K, ← hq,ht,mul_comm,map_mul,aeval_X,mul_apply_eq_comp]
    refine t.aeval_apply_smul_mem_of_le_comap ?_ _ ?_
    · exact ⟨⁅x,z⁆,LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _),
        φ.map_lie x z⟩
    · rintro _ ⟨w,_,rfl⟩
      exact ⟨⁅x,w⁆,LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _),
        φ.map_lie x w⟩
  have tr : trace K M (φ x * y) = 0 := by
    replace hx : x ∈ Submodule.span K {⁅u, v⁆ | (u : L) (v : L)} := by
      rw [← coe_derivedSeries_one_eq]; exact hx
    clear hzero hX_ns hn_adj
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a,b,rfl⟩ := hu
      obtain ⟨c,hc,he⟩ := hy_range b
      change φ c = ⁅y, φ b⁆ at he
      have hb : ⁅φ b,y⁆ = -φ c := by rw [he,instLieRingModule_eq,lie_skew]
      rw [LieHom.map_lie, LinearMap.trace_lie_mul_eq, Ring.lie_def,
        ← LieRing.of_associative_ring_bracket,hb,mul_neg,map_neg,neg_eq_zero,trace_mul_comm]
      exact h c hc a
    | zero => simp
    | add u v _ _ hu hv => simp [add_mul,hu,hv]
    | smul t u _ hu => simp [hu]
  have hny_comm : Commute n y := by
    suffices y ∈ K[s] from commute_of_mem_adjoin_singleton_of_commute this hns
    rw [adjoin_singleton_eq_range_aeval]
    obtain ⟨q, hq⟩ : ∃ q : K[X], ∀ i, q.eval (μ i) = fμ i :=
      (Polynomial.exists_eval_eq_iff μ fμ).mpr <| by aesop
    refine ⟨q, v.ext fun i ↦ ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apply_of_mem_apply_eq_smul (hsv i), hq, hyv]
  have htr_n : trace K M (n * y) = 0 :=
    (isNilpotent_trace_of_isNilpotent (hny_comm.isNilpotent_mul_right hn_nil)).eq_zero
  have htr_s : trace K M (s * y) = ∑ i, fμ i * μ i := by
    rw [trace_eq_matrix_trace _ v, Matrix.trace]
    exact Finset.sum_congr rfl <| by simp [toMatrix_apply, hyv, hsv]
  rw [hX_ns,add_mul,map_add,htr_n,htr_s,zero_add] at tr
  have realSum : ∑ i, Complex.normSq (μ i) = 0 := by
    exact_mod_cast (show (↑(∑ i, Complex.normSq (μ i)) : ℂ) = 0 by
      push_cast
      simpa [fμ,mul_comm,Complex.mul_conj] using tr)
  apply v.ext
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (μ i))).mp
    realSum i (Finset.mem_univ _)
  simp [hsv,Complex.normSq_eq_zero.mp hi]

/-- ring.lie.cartan.proof, step 3. Apply Engel to the derived algebra. -/
theorem cartan
    (h : ∀ x ∈ derivedSeries K L 1, ∀ z : L, trace K M (x.val * z.val) = 0) :
    IsSolvable L := by
  let D := derivedSeries K L 1
  have strict : LieModule.IsNilpotent D M := by
    apply LieModule.isNilpotent_iff_forall' (R := K) |>.mpr
    exact fun x => derivedNil L h _ x.property
  have nil : LieRing.IsNilpotent D := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    intro x
    apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (D : LieSubalgebra K L) (x := x)
    exact LieAlgebra.isNilpotent_ad_of_isNilpotent (x := x.val) ((LieModule.isNilpotent_iff_forall' (R := K)).mp strict x)
  obtain ⟨k,hk⟩ := IsSolvable.solvable K D
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  apply IsSolvable.mk (R := K) (k := k+1)
  rw [derivedSeries_def,derivedSeriesOfIdeal_add]
  exact hk

end Arche.Lessons.LieAlgebras.Cartan
