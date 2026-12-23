import Mathlib

namespace Arche.Lessons.CommutativeRings.Dedekind
open Ideal IsLocalRing
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

abbrev Point (R : Type*) [CommRing R] := {p : Ideal R // p ≠ ⊥ ∧ p.IsPrime}
instance (p : Point R) : p.val.IsPrime := p.property.2

-- Clearing denominators, adapted from Mathlib/RingTheory/IntegralClosure/IntegrallyClosed
-- (copyright 2021 Anne Baanen, Apache 2.0).
open scoped nonZeroDivisors
set_option backward.isDefEq.respectTransparency.types false in
lemma clearCoefficients (S : Type*) [CommRing S] [Algebra R S] (M : Submonoid R)
    (hM : M ≤ R⁰) [IsLocalization M S] : IsIntegrallyClosed S := by
  let K := FractionRing R
  let g : S →+* K := IsLocalization.map _ (T := R⁰) (RingHom.id R) hM
  let := g.toAlgebra
  have : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq'
    (by rw [RingHom.algebraMap_toAlgebra, IsLocalization.map_comp, RingHomCompTriple.comp_eq])
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M S K
  refine (isIntegrallyClosed_iff_isIntegralClosure (K := K)).mpr
    ⟨IsFractionRing.injective _ _, fun {x} ↦ ⟨?_, fun e ↦ e.choose_spec ▸ isIntegral_algebraMap⟩⟩
  intro hx
  obtain ⟨⟨y, y_mem⟩, hy⟩ := hx.exists_multiple_integral_of_isLocalization M _
  obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff _).mp IsDedekindRing.toIsIntegralClosure hy
  refine ⟨IsLocalization.mk' S z ⟨y, y_mem⟩, (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_⟩
  rw [RingHom.comp_id, hz, ← Algebra.smul_def, Submonoid.mk_smul]

-- Step 1. Localization preserves closure by clearing coefficients of an integral equation.
lemma localPowers (p : Point R) :
    ∀ J : Ideal (Localization.AtPrime p.val), J ≠ ⊥ →
      ∃! n : ℕ, J = maximalIdeal (Localization.AtPrime p.val) ^ n := by
  let S := Localization.AtPrime p.val
  have hn := IsLocalization.AtPrime.not_isField R p.property.1 S
  have noeth : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing p.val.primeCompl S inferInstance
  have closed : IsIntegrallyClosed S :=
    clearCoefficients S _ p.val.primeCompl_le_nonZeroDivisors
  have dim : Ring.DimensionLEOne S :=
    Ring.DimensionLEOne.localization S p.val.primeCompl_le_nonZeroDivisors
  have ded : IsDedekindDomain S := { closed with maximalOfPrime := dim.maximalOfPrime }
  have powers := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 3 7).mp ded
  intro J hJ
  obtain ⟨n, e⟩ := powers J hJ
  have nz := Ring.ne_bot_of_isMaximal_of_not_isField (maximalIdeal.isMaximal S) hn
  -- Distinctness locally uses Nakayama, so no cancellation of global ideals is needed.
  have strict : StrictAnti (fun i : ℕ => maximalIdeal S ^ i) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    refine lt_of_le_of_ne (Ideal.pow_le_pow_right i.le_succ) fun eq => ?_
    have van : maximalIdeal S ^ i = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal S) _
        (IsNoetherian.noetherian _)
      · rw [smul_eq_mul, ← pow_succ']; exact eq.ge
      · rw [ringJacobson_eq_maximalIdeal]
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    exact pow_ne_zero i hne (van.le (Ideal.pow_mem_pow hx i))
  exact ⟨n,e,fun m em => strict.injective (em.symm.trans e)⟩

-- Step 2. Maximal counterexample argument adapted from PrimeSpectrum.Basic
-- (Mathlib, copyright 2020 Johan Commelin, Apache 2.0), retaining nonzero factors.
lemma cover (I : Ideal R) (hne : I ≠ ⊥) :
    ∃ Z : Multiset (Point R), (Z.map Subtype.val).prod ≤ I := by
  induction I using IsNoetherian.induction with | hgt M ih =>
  change Ideal R at M
  by_cases pr : M.IsPrime
  · exact ⟨{⟨M, hne, pr⟩}, by simp⟩
  by_cases ht : M = ⊤
  · exact ⟨0, by rw [ht]; exact le_top⟩
  have grow : ∀ z ∉ M, M < M + Ideal.span {z} := by
    intro z hz
    refine lt_of_le_of_ne le_sup_left fun e => hz ?_
    rw [e]
    exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton z))
  obtain ⟨a, ha, b, hb, hab⟩ := (Ideal.not_isPrime_iff.mp pr).resolve_left ht
  obtain ⟨A,hA⟩ := ih _ (grow a ha) (ne_bot_of_gt (grow a ha))
  obtain ⟨B,hB⟩ := ih _ (grow b hb) (ne_bot_of_gt (grow b hb))
  refine ⟨A+B, ?_⟩
  rw [Multiset.map_add, Multiset.prod_add]
  apply le_trans (mul_le_mul' hA hB)
  rw [add_mul]
  refine sup_le Ideal.mul_le_left ?_
  rw [mul_add]
  refine sup_le Ideal.mul_le_right ?_
  rwa [Ideal.span_mul_span, Set.singleton_mul_singleton, Ideal.span_singleton_le_iff_mem]

lemma finiteSupport (I : Ideal R) (hne : I ≠ ⊥) :
    ∃ F : Finset (Point R), ∀ p : Point R, I ≤ p.val → p ∈ F := by
  classical
  obtain ⟨Z,hZ⟩ := cover I hne
  refine ⟨Z.toFinset, fun p hp => ?_⟩
  obtain ⟨q,hq,le⟩ := (p.property.2.multiset_prod_map_le Subtype.val).mp (hZ.trans hp)
  have e : q = p := Subtype.ext ((q.property.2.isMaximal q.property.1).eq_of_le
    p.property.2.ne_top le)
  exact Multiset.mem_toFinset.mpr (e ▸ hq)

open scoped Classical in
lemma countLocal (p : Point R) (Z : Multiset (Point R)) :
    Ideal.map (algebraMap R (Localization.AtPrime p.val)) (Z.map Subtype.val).prod =
      maximalIdeal (Localization.AtPrime p.val) ^ Z.count p := by
  induction Z using Multiset.induction with
  | empty => simp [Ideal.map_top]
  | cons q Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Ideal.map_mul, ih]
    by_cases h : q = p
    · subst q
      simp [Localization.AtPrime.map_eq_maximalIdeal, pow_succ']
    · have nle : ¬ q.val ≤ p.val := fun le => h (Subtype.ext
        ((q.property.2.isMaximal q.property.1).eq_of_le p.property.2.ne_top le))
      rw [IsLocalization.AtPrime.map_eq_top_of_not_le _ nle]
      simp [Ne.symm h]

/-- ring.comm.dedekind.proof. A multiset records factors up to permutation. -/
theorem factorization (I : Ideal R) (hne : I ≠ ⊥) :
    ∃! Z : Multiset (Point R), (Z.map Subtype.val).prod = I := by
  classical
  obtain ⟨F, hF⟩ := finiteSupport I hne
  have loc (p : Point R) := localPowers p (I.map (algebraMap R (Localization.AtPrime p.val)))
    ((Ideal.map_eq_bot_iff_of_injective (IsLocalization.injective
      (Localization.AtPrime p.val) p.val.primeCompl_le_nonZeroDivisors)).not.mpr hne)
  let v (p : Point R) := (loc p).choose
  have zero (p : Point R) (hp : p ∉ F) : v p = 0 := by
    apply (loc p).unique (loc p).choose_spec.1
    rw [IsLocalization.AtPrime.map_eq_top_of_not_le _ (mt (hF p) hp), pow_zero, Ideal.one_eq_top]
  let Z := ∑ p ∈ F, Multiset.replicate (v p) p
  have cnt (p : Point R) : Z.count p = v p := by
    simp only [Z, Multiset.count_sum', Multiset.count_replicate]
    by_cases h : p ∈ F
    · simp [h]
    · simp [h, zero p h]
  refine ⟨Z, ?_, ?_⟩
  · apply Ideal.eq_of_localization_maximal
    intro P hP
    by_cases h : P = ⊥
    · have top : I = ⊤ := by
        by_contra ht
        exact hne ((hP.eq_of_le ht (h.trans_le bot_le)).symm.trans h)
      have empty : F = ∅ := by
        ext p
        exact iff_of_false (fun _ => p.property.1
          ((hP.eq_of_le p.property.2.ne_top (h.trans_le bot_le)).symm.trans h)) (by simp)
      simp [Z, empty, top]
    let p : Point R := ⟨P, h, hP.isPrime⟩
    exact (countLocal p Z).trans (by rw [cnt]; exact (loc p).choose_spec.1.symm)
  · intro Y hY
    apply Multiset.ext.mpr
    intro p
    rw [cnt]
    exact (loc p).unique (by rw [← hY]; exact countLocal p Y) (loc p).choose_spec.1
end Arche.Lessons.CommutativeRings.Dedekind
