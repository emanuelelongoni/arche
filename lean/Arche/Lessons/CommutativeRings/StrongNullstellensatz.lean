import Mathlib

namespace Arche.Lessons.CommutativeRings.StrongNullstellensatz

open MvPolynomial
variable {K σ : Type*} [Field K] [Finite σ] [IsAlgClosed K]

lemma combination (J : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K)
    (hf : f ∈ vanishingIdeal K (zeroLocus K J)) :
    (1 : MvPolynomial (Option σ) K) ∈ Ideal.span
      (insert (1 - X none * rename some f) (rename some '' (J : Set _))) := by
  let I := Ideal.span (insert (1 - X none * rename some f) (rename some '' (J : Set _)))
  by_contra hn
  obtain ⟨M,hm,hl⟩ := Ideal.exists_le_maximal I (fun e => hn (by change _ ∈ I; rw [e]; trivial))
  obtain ⟨a,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hm
  have zero (p) (hp : p ∈ I) := (mem_vanishingIdeal_singleton_iff a p).mp (hl hp)
  have ha : a ∘ some ∈ zeroLocus K J := by
    apply mem_zeroLocus_iff.mpr
    intro p hp
    rw [← aeval_rename]
    exact zero _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨p,hp,rfl⟩))
  have h := zero _ (Ideal.subset_span (Set.mem_insert _ _))
  rw [map_sub,map_one,map_mul,aeval_rename,mem_vanishingIdeal_iff.mp hf _ ha,mul_zero,sub_zero] at h
  exact one_ne_zero h

omit [Finite σ] [IsAlgClosed K] in
lemma clear (J : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) (hn : f ≠ 0)
    (h : (1 : MvPolynomial (Option σ) K) ∈ Ideal.span
      (insert (1 - X none * rename some f) (rename some '' (J : Set _)))) :
    f ∈ J.radical := by
  let R := MvPolynomial σ K
  let S := Localization.Away f
  let ι := algebraMap R S
  let a : Option σ → S := fun i =>
    i.elim (IsLocalization.Away.invSelf f) (fun j => ι (X j))
  let φ : MvPolynomial (Option σ) K →ₐ[K] S := aeval a
  have res (p : R) : φ (rename some p) = ι p := by
    have e : φ.comp (rename some) = IsScalarTower.toAlgHom K R S := by
      ext i
      simp [φ,a,ι]
      rfl
    exact DFunLike.congr_fun e p
  have le : Ideal.span (insert (1 - X none * rename some f) (rename some '' (J : Set _))) ≤
      Ideal.comap φ (J.map ι) := by
    apply Ideal.span_le.mpr
    rintro p (rfl | ⟨q,hq,rfl⟩)
    · apply Ideal.mem_comap.mpr
      rw [AlgHom.coe_toRingHom, map_sub, map_one, map_mul, res, mul_comm]
      unfold φ
      rw [aeval_X]
      change 1 - algebraMap R S f * IsLocalization.Away.invSelf f ∈ J.map ι
      rw [IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
    · apply Ideal.mem_comap.mpr
      rw [AlgHom.coe_toRingHom, res]
      exact Ideal.mem_map_of_mem _ hq
  have one := le h
  rw [Ideal.mem_comap, map_one] at one
  obtain ⟨⟨p,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff
    (Submonoid.powers f) S).mp one
  rw [one_mul] at he
  have inj := IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  obtain ⟨n,hpow⟩ := s.property
  change f ^ n = s.val at hpow
  exact ⟨n, by rw [hpow, show s.val = p.val from inj he]; exact p.property⟩

/-- geo.vanish.strong.proof -/
theorem strong (J : Ideal (MvPolynomial σ K)) :
    vanishingIdeal K (zeroLocus K J) = J.radical := by
  symm
  apply le_antisymm
  · intro f hf
    obtain ⟨n,hn⟩ := hf
    apply mem_vanishingIdeal_iff.mpr
    intro a ha
    have h := mem_zeroLocus_iff.mp ha _ hn
    rw [map_pow] at h
    exact eq_zero_of_pow_eq_zero h
  · intro f hf
    by_cases h : f = 0
    · rw [h]; exact Ideal.zero_mem _
    exact clear J f h (combination J f hf)

end Arche.Lessons.CommutativeRings.StrongNullstellensatz
