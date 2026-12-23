/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanyi He, Jiedong Jiang, Christian Merten, Jingting Wang, Andrew Yang, Shouxin Zhang
-/
import Mathlib

namespace Arche.Lessons.CommutativeRings.PrincipalIdeal
open Ideal IsLocalRing
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

-- Step 1. First pass to the domain modulo the bottom prime of the chain.
lemma reduceDomain (I p : Ideal R) [I.IsPrincipal] (hp : p ∈ I.minimalPrimes)
    (localCase : ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] [IsDomain S]
      [IsLocalRing S] (J : Ideal S) [J.IsPrincipal], maximalIdeal S ∈ J.minimalPrimes →
      ∀ q : Ideal S, q.IsPrime → q < maximalIdeal S → q = ⊥) : p.height ≤ 1 := by
  have := hp.isPrime
  refine Ideal.height_le_iff.mpr fun q hq hqp => ?_
  rw [Nat.cast_one, Order.lt_one_iff]
  suffices q.height ≤ ↑(0 : ℕ) by simpa using this
  refine Ideal.height_le_iff.mpr fun r hr hrq => False.elim ?_
  let f := Ideal.Quotient.mk r
  have kq : RingHom.ker f ≤ q := r.mk_ker.trans_le hrq.le
  have kp := kq.trans hqp.le
  have pq := map_isPrime_of_surjective Ideal.Quotient.mk_surjective kq
  have pp := map_isPrime_of_surjective Ideal.Quotient.mk_surjective kp
  have mp : p.map f ∈ (I.map f).minimalPrimes :=
    ⟨⟨pp, map_mono hp.le⟩, fun _ ⟨hs, hi⟩ hl =>
      map_le_iff_le_comap.mpr (hp.2 ⟨hs.comap f, le_comap_of_map_le hi⟩
        ((comap_mono hl).trans ((p.comap_map_of_surjective _ Ideal.Quotient.mk_surjective).trans
          (sup_eq_left.mpr kp)).le))⟩
  have lt : q.map f < p.map f := by
    refine lt_of_le_of_ne (map_mono hqp.le) fun e => hqp.not_ge ?_
    have h := e.ge
    have e := le_comap_of_map_le h
    exact e.trans ((q.comap_map_of_surjective f Ideal.Quotient.mk_surjective).trans (sup_eq_left.mpr kq)).le
  let S := Localization.AtPrime (p.map f)
  let g := algebraMap (R ⧸ r) S
  have dis : Disjoint ((p.map f).primeCompl : Set (R ⧸ r)) ↑(q.map f) :=
    Set.disjoint_left.mpr fun _ hn hx => hn (lt.le hx)
  have pr := IsLocalization.isPrime_of_isPrime_disjoint _ S _ pq dis
  have back := IsLocalization.under_map_of_isPrime_disjoint _ S pq dis
  have strict : (q.map f).map g < maximalIdeal S := by
    refine lt_of_le_of_ne (le_maximalIdeal pr.ne_top) fun h => lt.ne ?_
    rw [← back, h, Localization.AtPrime.under_maximalIdeal]
  have minimal : maximalIdeal S ∈ ((I.map f).map g).minimalPrimes := by
    rwa [IsLocalization.minimalPrimes_map (p.map f).primeCompl S,
      Set.mem_preimage, Localization.AtPrime.under_maximalIdeal]
  have zero := localCase S _ minimal _ pr strict
  have z := (Ideal.map_eq_bot_iff_of_injective
    (IsLocalization.injective S (p.map f).primeCompl_le_nonZeroDivisors)).mp zero
  exact hrq.not_ge ((Ideal.map_eq_bot_iff_le_ker f).mp z |>.trans r.mk_ker.le)

-- Step 2. Use the radical filtration, whose layers are semisimple over the residue field.
lemma descending [IsLocalRing R] (I : Ideal R) (hp : maximalIdeal R ∈ I.minimalPrimes) :
    IsArtinianRing (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hp.le)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have nil : maximalIdeal (R ⧸ I) ≤ nilradical (R ⧸ I) := by
    rw [nilradical_eq_sInf]
    refine le_sInf fun J (pr : J.IsPrime) => ?_
    have pc := pr.comap (Ideal.Quotient.mk I)
    rw [Ideal.minimalPrimes, Set.mem_ofPred] at hp
    have h := hp.eq_of_le ⟨pc, I.mk_ker.symm.trans_le (Ideal.ker_le_comap _)⟩
      (le_maximalIdeal pc.ne_top)
    have mx : J.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under _ (by
      change (J.comap (Ideal.Quotient.mk I)).IsMaximal
      rw [h]; infer_instance)
    exact (eq_maximalIdeal mx).ge
  have np := (Ideal.FG.isNilpotent_iff_le_nilradical
    (IsNoetherian.noetherian _)).mpr nil
  have : IsSemiprimaryRing (R ⧸ I) := by
    have mx : (Ring.jacobson (R ⧸ I)).IsMaximal := by
      rw [ringJacobson_eq_maximalIdeal]; infer_instance
    let := Ideal.Quotient.field (Ring.jacobson (R ⧸ I))
    exact ⟨inferInstance, by rwa [ringJacobson_eq_maximalIdeal]⟩
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance

-- Steps 3 and 4 adapt the symbolic-power calculation in Mathlib's KrullsHeightTheorem.
set_option backward.isDefEq.respectTransparency.types false in
lemma localZero [IsDomain R] [IsLocalRing R] (I : Ideal R) [I.IsPrincipal]
    (hp : maximalIdeal R ∈ I.minimalPrimes) (q : Ideal R) (h₁ : q.IsPrime)
    (h₂ : q < maximalIdeal R) : q = ⊥ := by
  have := descending I hp
  let f := algebraMap R (Localization.AtPrime q)
  let qs : ℕ →o (Ideal (R ⧸ I))ᵒᵈ :=
    { toFun n := ((q.map f ^ n).comap f).map (Ideal.Quotient.mk I)
      monotone' i j e := Ideal.map_mono (Ideal.comap_mono (Ideal.pow_le_pow_right e)) }
  obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes qs
  let n := k+1
  have hn : qs n = qs (n+1) :=
    (hk n k.le_succ).symm.trans (hk (n+1) (by unfold n; omega))
  have stable : (q.map f ^ n).comap f = (q.map f ^ (n+1)).comap f := by
    refine le_antisymm ?_ (Ideal.comap_mono (Ideal.pow_le_pow_right n.le_succ))
    refine Submodule.le_of_le_smul_of_le_jacobson (I := I) (IsNoetherian.noetherian _) ?_ ?_
    · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact hp.le
    · replace hn := congr(Ideal.comap (Ideal.Quotient.mk I) $hn)
      simp only [qs, OrderHom.coe_mk, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hn
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hn.le (Ideal.mem_sup_left hx))
      refine Submodule.add_mem_sup hy ?_
      obtain ⟨z, rfl⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hz
      rw [smul_eq_mul, smul_eq_mul, mul_comm]
      refine Ideal.mul_mem_mul ?_ (Submodule.IsPrincipal.generator_mem _)
      rwa [Ideal.mem_comap, f.map_add, smul_eq_mul, f.map_mul, Ideal.add_mem_iff_right _
        (Ideal.pow_le_pow_right n.le_succ hy), mul_comm, Ideal.unit_mul_mem_iff_mem] at hx
      refine IsLocalization.map_units (M := q.primeCompl) _ ⟨_, ?_⟩
      change Submodule.IsPrincipal.generator I ∉ (↑q : Set R)
      rw [← Set.singleton_subset_iff, ← Ideal.span_le, Ideal.span_singleton_generator]
      exact fun e ↦ h₂.not_ge (hp.2 ⟨h₁, e⟩ h₂.le)
  have vanish : q.map f ^ n = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson (q.map f) _ (IsNoetherian.noetherian _)
    rotate_left
    · rw [ringJacobson_eq_maximalIdeal, Localization.AtPrime.map_eq_maximalIdeal]
    · rw [smul_eq_mul, ← pow_succ',
        ← (IsLocalization.orderEmbedding q.primeCompl (Localization.AtPrime q)).map_rel_iff]
      exact stable.le
  apply (Ideal.map_eq_bot_iff_of_injective
    (IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors)).mp
  refine eq_bot_iff.mpr fun x hx => ?_
  exact isNilpotent_iff_eq_zero.mp ⟨n, vanish.le (Ideal.pow_mem_pow hx n)⟩

/-- ring.comm.principal-ideal.proof for a prime minimal over (a). -/
theorem heightBound (a : R) (p : Ideal R) (hp : p ∈ (Ideal.span {a}).minimalPrimes) :
    p.height ≤ 1 :=
  reduceDomain _ p hp fun _ _ _ _ _ J _ => localZero J
end Arche.Lessons.CommutativeRings.PrincipalIdeal
